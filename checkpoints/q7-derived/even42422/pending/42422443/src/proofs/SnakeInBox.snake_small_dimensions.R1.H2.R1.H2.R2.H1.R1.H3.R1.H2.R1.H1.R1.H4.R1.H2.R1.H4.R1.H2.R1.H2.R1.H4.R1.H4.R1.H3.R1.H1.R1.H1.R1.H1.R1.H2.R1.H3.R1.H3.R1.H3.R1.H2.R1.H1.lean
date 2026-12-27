import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s31648 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3457381) (lf 1138823) (lf 1138823)) (node (lf 7315234829) (lf 1117015865977405536) (lf 7315234829) (lf 7315234829)) (node (lf 14698602707) (lf 891811142442729492) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 9445471634152094990350) (lf 2007219) (lf 2007219))) (node (node (lf 114358739894408) (lf 711654512359882780) (lf 114358739894408) (lf 114358739894408)) (node (lf 93696104730989123072213014) (lf 6862999529118679597084) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1135030266232520916) (lf 8559919828922833928200) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846119099) (lf 1153002877057794068) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946378261) (lf 1008913530189774888) (lf 1946378261) (lf 1946378261)) (node (lf 68723839311917) (lf 1035920280788975656) (lf 68723839311917) (lf 68723839311917)) (node (lf 107598678076773038304034852) (lf 1152996279988027400) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 70927023611969) (lf 1062939679261229092) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1297089471254331416) (lf 1026927929907249210) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 178127595274309) (lf 123158725001312) (lf 178127595274309) (lf 178127595274309)) (node (lf 15906726115) (lf 8781388846397831544844) (lf 15906726115) (lf 15906726115)) (node (lf 3391797) (lf 1071978764487606340) (lf 3391797) (lf 3391797)))) (node (node (node (lf 303117) (lf 3424627) (lf 303117) (lf 303117)) (node (lf 3154436111) (lf 1117019164512288870) (lf 3154436111) (lf 3154436111)) (node (lf 1098999269653364884) (lf 11006271524) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389566549) (lf 8191291195521168441358) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136348821) (lf 954870333855924252) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515577) (lf 1008916278163537948) (lf 1515577) (lf 1515577)) (node (lf 140202699612319) (lf 8781289765007005958152) (lf 140202699612319) (lf 140202699612319)) (node (lf 114852675792889672121417788) (lf 8781713109969049321492) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537050976269) (lf 954870334929666092) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 9298023798844391161900) (lf 139100906021021) (lf 139100906021021)) (node (lf 61029942616135) (lf 8781641045777941495816) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002305) (lf 8707863092075386617892) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 99517413531813) (lf 1026927930309902400) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044949476249747592) (lf 9150621013826612281444) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127590573) (lf 1152998479011282956) (lf 139104127590573) (lf 139104127590573)) (node (lf 3408193) (lf 122059750096976) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10268778631) (lf 3539325) (lf 10268778631) (lf 10268778631)) (node (lf 1417385) (lf 6420169582758764707864) (lf 1417385) (lf 1417385)) (node (lf 6241869907) (lf 135804584968260) (lf 6241869907) (lf 6241869907)) (node (lf 1040503) (lf 6936669407425293664276) (lf 1040503) (lf 1040503))) (node (node (lf 14429708439) (lf 774706006654812190) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 9298185919634883772444) (lf 16711688377) (lf 16711688377)) (node (lf 6510321745) (lf 6936669400828223897608) (lf 6510321745) (lf 6510321745)) (node (lf 139104664395965) (lf 10335322138) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 990895282651873428) (lf 878304193596047406) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9298023808193998979228) (lf 900825490670485556) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1908841) (lf 8559928838321111941132) (lf 1908841) (lf 1908841)) (node (lf 3227913) (lf 122058407919676) (lf 3227913) (lf 3227913))) (node (node (lf 15503515811) (lf 126457260564582) (lf 15503515811) (lf 15503515811)) (node (lf 1925259) (lf 806225706555179020) (lf 1925259) (lf 1925259)) (node (lf 110621361578709332567638062) (lf 129751768203276) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3342667) (lf 130857722298476) (lf 3342667) (lf 3342667)))) (node (node (node (lf 148437157003279) (lf 837753102903230488) (lf 148437157003279) (lf 148437157003279)) (node (lf 103916265447589) (lf 900812294920142876) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725718605909) (lf 16577822828) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445854497302812360888) (lf 8191093040436098662420) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 50031738724379) (lf 107212987826206) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998078618) (lf 109961766895646) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15772459235) (lf 8781388844198808289288) (lf 15772459235) (lf 15772459235)) (node (lf 140204578824415) (lf 140747824168986) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 855771350710796430) (lf 1008913530995081268) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325179) (lf 9298185936127558189114) (lf 17114325179) (lf 17114325179)) (node (lf 128108608430249) (lf 6936669403027247153164) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195163) (lf 1062963868517138500) (lf 3195163) (lf 3195163))) (node (node (lf 101716168319113) (lf 1144030866671910996) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893165199) (lf 999897532962947084) (lf 13893165199) (lf 13893165199)) (node (lf 70926084186193) (lf 7674512145478718750734) (lf 70926084186193) (lf 70926084186193)) (lf 3490139)))) (node (node (node (node (lf 1204363) (lf 3457383) (lf 1204363) (lf 1204363)) (node (lf 12684992677) (lf 1144037463741677664) (lf 12684992677) (lf 12684992677)) (node (lf 51132995625029) (lf 1062947928283119636) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056419) (lf 8560136005003482988558) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 774704907143184412) (lf 10403111059) (lf 10403111059)) (node (lf 1515671) (lf 810733702350274588) (lf 1515671) (lf 1515671)) (node (lf 1135030266232471708) (lf 5460875831733246869512) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 68727732019293) (lf 8781587009179482718228) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15944730714125) (lf 107213658914856) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810909) (lf 7084360466799689891884) (lf 68723570810909) (lf 68723570810909)) (node (lf 134706081112293) (lf 8781541966586139164680) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889525345) (lf 8191246171619522560036) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 11208532131) (lf 1116994971498381370) (lf 11208532131) (lf 11208532131)) (node (lf 179227241070663) (lf 126457259884646) (lf 179227241070663) (lf 179227241070663)) (node (lf 1941613) (lf 103363488743436) (lf 1941613) (lf 1941613)) (node (lf 3522869) (lf 1153052355081388100) (lf 3522869) (lf 3522869)))) (node (node (node (lf 565285) (lf 3408249) (lf 565285) (lf 565285)) (node (lf 16040452263) (lf 136352529055856) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 12617932860) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852433461) (lf 127552879132686) (lf 7852433461) (lf 7852433461))) (node (node (lf 954862087519248530) (lf 1026906486276390940) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120639541) (lf 8265096193911231774748) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161194654) (lf 6936642379230459625480) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224768189) (lf 7674584209669826576410) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 86322065875085) (lf 1026927928967725100) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557073053) (lf 8265096202707324796972) (lf 106115557073053) (lf 106115557073053)) (node (lf 131407277777123) (lf 9445732839631948070920) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224751841) (lf 9445795905419894161444) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 810742502202319010) (lf 1116998270033264704) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 745551) (lf 806222407751811080) (lf 745551) (lf 745551)) (node (lf 1135037413930598572) (lf 8560181039900245147660) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3547567) (lf 8781650092559614853200) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13490135177) (lf 3473791) (lf 13490135177) (lf 13490135177)) (node (lf 434227) (lf 8412417942723020161048) (lf 434227) (lf 434227)) (node (lf 104576584825608357357961242) (lf 135805524607044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089207) (lf 8117261028144852451348) (lf 2089207) (lf 2089207))) (node (node (lf 1677910025) (lf 837756401438113822) (lf 1677910025) (lf 1677910025)) (node (lf 9150449853405299277976) (lf 9298275991627431346204) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025212113) (lf 84671522357256) (lf 123710025212113) (lf 123710025212113)) (node (lf 9445872513900345000124) (lf 1062934181703090202) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2080595983) (lf 1026916381881040942) (lf 2080595983) (lf 2080595983)) (node (lf 8523358271) (lf 9371810779537410097204) (lf 8523358271) (lf 8523358271)) (node (lf 66528037642343) (lf 5682263784414951669772) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293453) (lf 8707854098070271393852) (lf 3293453) (lf 3293453))) (node (node (lf 1384489) (lf 136352865214584) (lf 1384489) (lf 1384489)) (node (lf 7449747535) (lf 846753699786547212) (lf 7449747535) (lf 7449747535)) (node (lf 1076488969238724782) (lf 8560280119092047478796) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3260753) (lf 9445732885811436437596) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11745353871) (lf 109964250251288) (lf 11745353871) (lf 11745353871)) (node (lf 134702859460757) (lf 9150341751067296202780) (lf 134702859460757) (lf 134702859460757)) (node (lf 68725987057693) (lf 1062977062656868403) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056315) (lf 846758098370002964) (lf 2056315) (lf 2056315))) (node (node (lf 10404369013426501156891) (lf 1144001176099864606) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738222026781) (lf 900825489865179176) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 8117414143935113560072) (lf 1876069) (lf 1876069)) (node (lf 9445881518900173848766) (lf 8560289133987883630618) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 999903581552427150) (lf 107214464221236) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1581121) (lf 1026930679088971840) (lf 1581121) (lf 1581121)) (node (lf 136904835670185) (lf 8117261023746805940236) (lf 136904835670185) (lf 136904835670185)) (node (lf 3211553) (lf 14898937924) (lf 3211553) (lf 3211553))) (node (node (lf 15637749897) (lf 1035945575126450262) (lf 15637749897) (lf 15637749897)) (node (lf 1712209) (lf 806229005224329230) (lf 1712209) (lf 1712209)) (node (lf 13577380161132323209296) (lf 8707529813608332689422) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3293533)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 15906349229) (lf 125357412712548) (lf 15906349229) (lf 15906349229)) (node (lf 12544308438262509879316) (lf 135800021352474) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1728691) (lf 990869989521653774) (lf 1728691) (lf 1728691))) (node (node (lf 29139004497941) (lf 878300893853155356) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466519) (lf 8264979100320919928860) (lf 1466519) (lf 1466519)) (node (lf 69825498701855) (lf 639585918440816648) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889492541) (lf 129752305074196) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 51129237069837) (lf 878297596391964716) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557187757) (lf 9297969755648862617644) (lf 106115557187757) (lf 106115557187757)) (node (lf 1099008067021611234) (lf 8191291192222633558024) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926621089857) (lf 9445669804630327558180) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 29140078370853) (lf 1144016569262653498) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489772093634) (lf 9298185950421209350228) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930605) (lf 891789696731480076) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473719) (lf 120959567364166) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10134610055) (lf 3506553) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664227982) (lf 139651063988336) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609976533143) (lf 135803645329476) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114357) (lf 8707854072781503954958) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838675991) (lf 107212853608476) (lf 5838675991) (lf 5838675991)) (node (lf 3825541145) (lf 9371909845535072895004) (lf 3825541145) (lf 3825541145)) (node (lf 1843297) (lf 81372987424776) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 8781388854094412939290) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506572230797) (lf 1116987274916986924) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905971885) (lf 9150593961442522431532) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108608413863) (lf 6051171644292049518604) (lf 128108608413863) (lf 128108608413863)) (node (lf 1157564759124410592) (lf 990895278289092668) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1026919682631073957) (lf 1144019867797536832) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1695939) (lf 12013600776) (lf 1695939) (lf 1695939)) (node (lf 62129856929839) (lf 8191291194421656813580) (lf 62129856929839) (lf 62129856929839)) (node (lf 3260741) (lf 129757136912476) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1155211) (lf 3309953) (lf 1155211) (lf 1155211)) (node (lf 1466531) (lf 9150395792063801491480) (lf 1466531) (lf 1466531)) (node (lf 14832853147) (lf 936857586157355078) (lf 14832853147) (lf 14832853147)) (node (lf 13872528070710259515496) (lf 8781343814799604269076) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 101715094446217) (lf 109964250300446) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550665754) (lf 7895981169550786134046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564942032) (lf 8707556831907562078216) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2089087) (lf 9445624763136495632410) (lf 2089087) (lf 2089087))) (node (node (lf 52228882915343) (lf 1116999921649516590) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341871) (lf 9150593965840568942644) (lf 8523341871) (lf 8523341871)) (node (lf 62129454227497) (lf 7674512144379207122956) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244303) (lf 13288128580) (lf 3244303) (lf 3244303))) (node (node (lf 10920940896786378440712) (lf 1008922877850550356) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5302181903) (lf 135799081828364) (lf 5302181903) (lf 5302181903)) (node (lf 62129856946281) (lf 9445732841830971326476) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490133) (lf 8781695136252470034526) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1171597) (lf 1026904287253135384) (lf 1171597) (lf 1171597)) (node (lf 9002857885867424759956) (lf 7084324429206577840156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12839492374438441861148) (lf 5460866824533992112136) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8523833403) (lf 8781496937186935144468) (lf 8523833403) (lf 8523833403))) (node (node (lf 102815008776339) (lf 878300894658461736) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570860085) (lf 109962437984296) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930430971941) (lf 891787497708224520) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023841393) (lf 846766894463025188) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 6509813789) (lf 864793392365174842) (lf 6509813789) (lf 6509813789)) (node (lf 17248559295) (lf 9150593972437638709312) (lf 17248559295) (lf 17248559295)) (node (lf 1117020816129196200) (lf 6936714439023520940044) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3408169) (lf 17180917828) (lf 3408169) (lf 3408169))) (node (node (lf 163834346455084) (lf 1135024766928781398) (lf 163834346455084) (lf 163834346455084)) (node (lf 1513271053890756686) (lf 891811142040076302) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1007699) (lf 84671925010446) (lf 1007699) (lf 1007699)) (lf 3318163)))) (node (node (node (node (lf 172041) (lf 3457393) (lf 172041) (lf 172041)) (node (lf 130303739076749) (lf 1135032463510175844) (lf 130303739076749) (lf 130303739076749)) (node (lf 134705007206549) (lf 1112492473059868708) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131109) (lf 1071934784022282254) (lf 8121131109) (lf 8121131109))) (node (node (lf 99516071190675) (lf 878307490923020316) (lf 99516071190675) (lf 99516071190675)) (node (lf 1368215) (lf 8265006121918684200988) (lf 1368215) (lf 1368215)) (node (lf 123710025162911) (lf 8117206978352254140424) (lf 123710025162911) (lf 123710025162911)) (node (lf 68726792364093) (lf 9445723839029763080212) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6241361941) (lf 878304193461829676) (lf 6241361941) (lf 6241361941)) (node (lf 103916399665309) (lf 837764096207568940) (lf 103916399665309) (lf 103916399665309)) (node (lf 1099008066820260004) (lf 130851011411976) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 116061638510497148659564608) (lf 129753378816036) (lf 116061638510497148659564608) (lf 116061638510497148659564608))) (node (node (lf 55528894341157) (lf 963877535526600768) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595147913) (lf 1135030259722092640) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788193594314407980) (lf 999876089398984716) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3195197) (lf 8560289158177139441734) (lf 3195197) (lf 3195197)))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (node (lf 12953444521) (lf 1144050657881211000) (lf 12953444521) (lf 12953444521)) (node (lf 1108007568553853078) (lf 2023492) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443547861) (lf 8781650056275731136526) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429659287) (lf 1135014318951071772) (lf 14429659287) (lf 14429659287)) (node (lf 12416622761) (lf 9298167905236374257692) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329681) (lf 8707529810309797806088) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224653501) (lf 8117414153830718210074) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121508719730837) (lf 1144008872681259052) (lf 121508719730837) (lf 121508719730837)) (node (lf 9298023808194401697964) (lf 8264979113515059462196) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9076870068535266394278) (lf 7674485122781442850828) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 1157563659344150720) (lf 1153024867290349628) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 6912598055) (lf 123158725681248) (lf 6912598055) (lf 6912598055)) (node (lf 1794243) (lf 1062947927477813256) (lf 1794243) (lf 1794243)) (node (lf 61030076833839) (lf 9445669791436188024844) (lf 61030076833839) (lf 61030076833839)) (node (lf 3342663) (lf 130856782774366) (lf 3342663) (lf 3342663)))) (node (node (node (lf 147337511141389) (lf 878294296514854936) (lf 147337511141389) (lf 147337511141389)) (node (lf 33538661720085) (lf 6862900449926877265948) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569883) (lf 14899634270) (lf 14698569883) (lf 14698569883)) (node (lf 13872528070710259417144) (lf 7305649324896429572116) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 101165338640520) (lf 1008913529518686238) (lf 101165338640520) (lf 101165338640520)) (node (lf 855787295844221082) (lf 900822190659158046) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140752589668560) (lf 7305649318299359805448) (lf 140752589668560) (lf 140752589668560)) (node (lf 141304358985951) (lf 122056126218266) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 122606218076303) (lf 878304193998700596) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575583) (lf 864793390553235514) (lf 12953575583) (lf 12953575583)) (node (lf 128108608659657) (lf 8559955859918876213260) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375385) (lf 13959299140) (lf 3375385) (lf 3375385))) (node (node (lf 128104447402149) (lf 116561319690324) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027448519) (lf 9396215820) (lf 14027448519) (lf 14027448519)) (node (lf 62129856913489) (lf 8781713105571002810380) (lf 62129856913489) (lf 62129856913489)) (lf 3473751))) (node (node (node (lf 1155209) (lf 107212585173016) (lf 1155209) (lf 1155209)) (node (lf 466983) (lf 8412490002516081475612) (lf 466983) (lf 466983)) (node (lf 139103322218709) (lf 7674476113383164837896) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980598971) (lf 999880487445495828) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618172539944263818) (lf 109962438205480) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738221977645) (lf 9298167911833444024360) (lf 35738221977645) (lf 35738221977645)) (node (lf 107598678076773038304280644) (lf 999873890375729160) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023808609) (lf 936838887815807012) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 4362313753) (lf 963877535123947578) (lf 4362313753) (lf 4362313753)) (node (lf 1153027620231151800) (lf 1008922878186094676) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 893035) (lf 90169349013516) (lf 893035) (lf 893035)) (node (lf 3162411) (lf 1071977664975962180) (lf 3162411) (lf 3162411))) (node (node (lf 3020201997) (lf 1035951072684589152) (lf 3020201997) (lf 3020201997)) (node (lf 5839167571) (lf 806234503185203220) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 7305649321597894688782) (lf 2023669) (lf 2023669)) (lf 3514795))))) (node (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (node (lf 33538124849165) (lf 1135030260728823904) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569875) (lf 12013699092) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 846754799835119630) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 878288799225069596) (lf 10134659219) (lf 10134659219)) (node (lf 1515699) (lf 7084360458003596869660) (lf 1515699) (lf 1515699)) (node (lf 1008927827197329564) (lf 8707493781512778776584) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9372081034554964132026) (lf 108861583835156) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1946378253) (lf 1026913083346157608) (lf 1946378253) (lf 1946378253)) (node (lf 68723839311901) (lf 9150620980841263448104) (lf 68723839311901) (lf 68723839311901)) (node (lf 130307766132963) (lf 108860778528776) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889590897) (lf 1071946878650187812) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1297089473536049180) (lf 1035935129162006586) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1630279) (lf 1117015866312949856) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 9445471633052583362572) (lf 16846266603) (lf 16846266603)) (node (lf 3424565) (lf 1062977062656868420) (lf 3424565) (lf 3424565)))) (node (node (node (lf 565261) (lf 3506547) (lf 565261) (lf 565261)) (node (lf 7449468943) (lf 1135033563021803622) (lf 7449468943) (lf 7449468943)) (node (lf 134155184283796) (lf 12013830180) (lf 134155184283796) (lf 134155184283796)) (node (lf 8389566517) (lf 9445669792535699652622) (lf 8389566517) (lf 8389566517))) (node (node (lf 810733705035423890) (lf 963877533110681628) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4362543157) (lf 1026930676673052700) (lf 4362543157) (lf 4362543157)) (node (lf 140202699579551) (lf 9445372551661757775880) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852675792886373586534460) (lf 9445795896623801139220) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51129237020685) (lf 1008900883859898412) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557138605) (lf 954873083708735532) (lf 106115557138605) (lf 106115557138605)) (node (lf 61029808365639) (lf 9445723832432693313544) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304358969569) (lf 8781650068370359042084) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 125905692598437) (lf 1035935129564659776) (lf 125905692598437) (lf 125905692598437)) (node (lf 127556839325832) (lf 1117018059967430756) (lf 127556839325832) (lf 127556839325832)) (node (lf 138554371817700) (lf 7674737324360576057356) (lf 138554371817700) (lf 138554371817700)) (node (lf 3440961) (lf 129756331606096) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13490004103) (lf 3359103) (lf 13490004103) (lf 13490004103)) (node (lf 1581229) (lf 6641530511643681980440) (lf 1581229) (lf 1581229)) (node (lf 8255152219) (lf 127555362160708) (lf 8255152219) (lf 8255152219)) (node (lf 974951) (lf 693635711039127572) (lf 974951) (lf 974951))) (node (node (lf 14429642887) (lf 878296495940796446) (lf 14429642887) (lf 14429642887)) (node (lf 12416524441) (lf 1116978477548830748) (lf 12416524441) (lf 12416524441)) (node (lf 8657838173) (lf 693629113969360904) (lf 8657838173) (lf 8657838173)) (node (lf 139104127525053) (lf 990876586591420442) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 990895282651873420) (lf 878307492130979886) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592315) (lf 7822284277342989189172) (lf 4362592315) (lf 4362592315)) (node (lf 62129454243941) (lf 8707502790911056789516) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178765) (lf 129754989428796) (lf 3178765) (lf 3178765))) (node (node (lf 15503581351) (lf 13422911600) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173398139018) (lf 1112470481216372748) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 140203773452463) (lf 130851279847436) (lf 140203773452463) (lf 140203773452463)) (node (lf 3178833) (lf 140753327095916) (lf 3178833) (lf 3178833)))) (node (node (node (lf 148439304486927) (lf 878304192119652376) (lf 148439304486927) (lf 148439304486927)) (node (lf 101716973625493) (lf 7822176177757792567324) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718605853) (lf 15972810803) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315284664) (lf 8707601874500905631764) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 50031738740763) (lf 1116999920575774750) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548349) (lf 900814494748737576) (lf 1548349) (lf 1548349)) (node (lf 15369789603) (lf 846751501300236296) (lf 15369789603) (lf 15369789603)) (node (lf 140203773386943) (lf 8560280126788628873242) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 999886538786652302) (lf 1026919680415924276) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819226783) (lf 1144016568390123578) (lf 12819226783) (lf 12819226783)) (node (lf 136904835899593) (lf 693631312992616460) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277083) (lf 1071971067906097220) (lf 3277083) (lf 3277083))) (node (node (lf 128105521160357) (lf 1008923977362178134) (lf 128105521160357) (lf 128105521160357)) (node (lf 16040845519) (lf 1112511163147206668) (lf 16040845519) (lf 16040845519)) (node (lf 70926084153425) (lf 81373390077966) (lf 70926084153425) (lf 70926084153425)) (lf 3178845)))) (node (node (node (node (lf 1335435) (lf 3178861) (lf 1335435) (lf 1335435)) (node (lf 11611185293) (lf 1035953267949748324) (lf 11611185293) (lf 11611185293)) (node (lf 64327672045637) (lf 1112518860265586708) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056403) (lf 9445579720543152078862) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 878296495806578716) (lf 14161207443) (lf 14161207443)) (node (lf 2023609) (lf 9150395794262824747036) (lf 2023609) (lf 2023609)) (node (lf 1826911) (lf 5682236760618164142088) (lf 1826911) (lf 1826911)) (node (lf 68727732019261) (lf 9445669795834234535956) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 33537051025429) (lf 1116999921246863400) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570745373) (lf 900818893063749676) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307766132901) (lf 9445624753240890982408) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889525313) (lf 9445624768634053771300) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 15235063971) (lf 1116999922454822970) (lf 15235063971) (lf 15235063971)) (node (lf 1468229559387799623) (lf 1117019164847833190) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 68727060930667) (lf 8117414146134136815628) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359031) (lf 114362497499206) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (node (lf 16040583343) (lf 138547794247792) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672278) (lf 1112519962461585468) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980582645) (lf 129751902421006) (lf 16980582645) (lf 16980582645))) (node (node (lf 954862087519273109) (lf 1026927927893983260) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4362543145) (lf 8412670146501176623132) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161129118) (lf 666607516205088776) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139105067180253) (lf 90170288537626) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 103914386186389) (lf 1035935128222482476) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472877) (lf 9298113870836938735660) (lf 139101174472877) (lf 139101174472877)) (node (lf 128108608643271) (lf 8781713103371979554824) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224751809) (lf 9445804912619148918820) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1026915284316102818) (lf 1116999922857476160) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 876623) (lf 806225706286743560) (lf 876623) (lf 876623)) (node (lf 138554371768492) (lf 8707754992490189996044) (lf 138554371768492) (lf 138554371768492)) (node (lf 3178821) (lf 8707908152260916215888) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13490266249) (lf 3506559) (lf 13490266249) (lf 13490266249)) (node (lf 483379) (lf 9150287705672744402968) (lf 483379) (lf 483379)) (node (lf 14967087323) (lf 130849266237491) (lf 14967087323) (lf 14967087323)) (node (lf 2023655) (lf 8191048004439824875540) (lf 2023655) (lf 2023655))) (node (node (lf 1677893641) (lf 878304192522305566) (lf 1677893641) (lf 1677893641)) (node (lf 1531963) (lf 9372062967922403770396) (lf 1531963) (lf 1531963)) (node (lf 141302345490653) (lf 8117261021547782684680) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513899808129212) (lf 1071941381092048922) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6375596059) (lf 1026927929101942830) (lf 6375596059) (lf 6375596059)) (node (lf 4228341807) (lf 954873084245606452) (lf 4228341807) (lf 4228341807)) (node (lf 62129454243881) (lf 6051198665889813790732) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326221) (lf 8781641074365243818044) (lf 3326221) (lf 3326221))) (node (node (lf 10920940896786378440740) (lf 138551888470140) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 5436465167) (lf 846753703746043916) (lf 5436465167) (lf 5436465167)) (node (lf 1144045712696787118) (lf 8707854071681992327180) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3293521) (lf 8707908158857985982556) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13892837519) (lf 954870333587488792) (lf 13892837519) (lf 13892837519)) (node (lf 134702322458773) (lf 9297915703657241051164) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725718556701) (lf 1062977063395098728) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523849851) (lf 103364025614356) (lf 8523849851) (lf 8523849851))) (node (node (lf 1270064576834273307) (lf 1144021518340046878) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 68723839311931) (lf 1008916278968844328) (lf 68723839311931) (lf 68723839311931)) (node (lf 59930162520133) (lf 8560136001704948105224) (lf 59930162520133) (lf 59930162520133)) (node (lf 9408965512754617893054) (lf 8707863086577828479002) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191210140077751713934) (lf 1116999922052169780) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8657575997) (lf 109964048597056) (lf 8657575997) (lf 8657575997)) (node (lf 1117020816129425608) (lf 8191048000041778364428) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3277089) (lf 15570108484) (lf 3277089) (lf 3277089))) (node (node (lf 128105521160329) (lf 117660831318102) (lf 128105521160329) (lf 128105521160329)) (node (lf 1513271053890756686) (lf 806234502782550030) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1007733) (lf 9445399576558056931342) (lf 1007733) (lf 1007733)) (lf 3342685)))) (node (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (node (lf 15906218125) (lf 1117018061242564708) (lf 15906218125) (lf 15906218125)) (node (lf 12544308434414017740820) (lf 12013748250) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9224480056518695862450) (lf 999877188910612494) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46731190542357) (lf 837755301926486044) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564839) (lf 9150422815860589019164) (lf 1564839) (lf 1564839)) (node (lf 69825364418591) (lf 7305550239107557474312) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889361469) (lf 140747421515796) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 51131384569883) (lf 810742500255236140) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187741) (lf 7084387488397454164012) (lf 106115557187741) (lf 106115557187741)) (node (lf 9003074085041039229092) (lf 9445669789237164769288) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926620958785) (lf 120957285662756) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 3020234789) (lf 1144021520219095098) (lf 3020234789) (lf 3020234789)) (node (lf 7896134315035445444742) (lf 9150621006130030886998) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68726792429613) (lf 936825693676273676) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522871) (lf 122059079008326) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (node (lf 11745468585) (lf 1135043454868357240) (lf 11745468585) (lf 11745468585)) (node (lf 1108007568553951430) (lf 557107) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549861) (lf 9445723835731228196878) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838725143) (lf 1116978478823964700) (lf 5838725143) (lf 5838725143)) (node (lf 8120639529) (lf 8412724189696705167388) (lf 8120639529) (lf 8120639529)) (node (lf 53332690051153) (lf 8117233999950018412552) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224719069) (lf 9445471640749164757018) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121508719730843) (lf 1116999921515298860) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905971869) (lf 9298167914032467279916) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407143526599) (lf 6936615359831718608908) (lf 131407143526599) (lf 131407143526599)) (node (lf 1157564759124410560) (lf 1044938474622844988) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1368103) (lf 1144021520621748288) (lf 1368103) (lf 1368103)) (node (lf 1794255) (lf 990866690986631176) (lf 1794255) (lf 1794255)) (node (lf 69826572574823) (lf 8560226075896518934540) (lf 69826572574823) (lf 69826572574823)) (node (lf 3162439) (lf 130856648556636) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1171595) (lf 702645114081869848) (lf 1171595) (lf 1171595)) (node (lf 1466515) (lf 9371756720948718764056) (lf 1466515) (lf 1466515)) (node (lf 14967070931) (lf 13960110160) (lf 14967070931) (lf 14967070931)) (node (lf 113643749955258445950943288) (lf 9445426601454356086804) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 828746454143238280) (lf 954870333990141982) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105016045559963) (lf 8264916051025648255006) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709958095056) (lf 8781343808202534502408) (lf 123709958095056) (lf 123709958095056)) (node (lf 115457138711704186634747966) (lf 8117504225823265783834) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 87421577519247) (lf 1135002772938129454) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341855) (lf 1116991671688364084) (lf 8523341855) (lf 8523341855)) (node (lf 66527500738601) (lf 81373255860236) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260687) (lf 1044943972181000260) (lf 3260687) (lf 3260687))) (node (node (lf 10920940896786378424328) (lf 1026937272601968724) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 7449862223) (lf 1112497969007476748) (lf 7449862223) (lf 7449862223)) (node (lf 70926084202605) (lf 8707908114877520871436) (lf 70926084202605) (lf 70926084202605)) (node (lf 3539285) (lf 8781713150650979549278) (lf 3539285) (lf 3539285)))) (node (node (node (lf 14026924173) (lf 1026927927625547800) (lf 14026924173) (lf 14026924173)) (node (lf 9002839869819446395028) (lf 900814493943431196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12839492372788973043740) (lf 5682227753418909384712) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114833147) (lf 936830091722784788) (lf 17114833147) (lf 17114833147))) (node (node (lf 120409073901723) (lf 837761898996252712) (lf 120409073901723) (lf 120409073901723)) (node (lf 33539064438813) (lf 1117002670025932840) (lf 33539064438813) (lf 33539064438813)) (node (lf 57731139018789) (lf 936823494653018120) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023841377) (lf 103365099356196) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 4362330137) (lf 878307492936286266) (lf 4362330137) (lf 4362330137)) (node (lf 12953559225) (lf 9371954901322555981888) (lf 12953559225) (lf 12953559225)) (node (lf 1117020815994978472) (lf 738667309266403340) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3424553) (lf 999920069864292420) (lf 3424553) (lf 3424553))) (node (node (lf 163834346553388) (lf 1144031966183538774) (lf 163834346553388) (lf 163834346553388)) (node (lf 184725470445649) (lf 12013649934) (lf 184725470445649) (lf 184725470445649)) (node (lf 1007667) (lf 8559982882616152113166) (lf 1007667) (lf 1007667)) (lf 3342687)))) (node (node (node (node (lf 303113) (lf 3482023) (lf 303113) (lf 303113)) (node (lf 130304812884109) (lf 1144039659006836836) (lf 130304812884109) (lf 130304812884109)) (node (lf 134155184283858) (lf 98417297096740) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121131093) (lf 1152999578522910734) (lf 8121131093) (lf 8121131093))) (node (node (lf 99516339658901) (lf 109961632899100) (lf 99516339658901) (lf 99516339658901)) (node (lf 2023591) (lf 8412580074508629049372) (lf 2023591) (lf 2023591)) (node (lf 123710025097375) (lf 8190993954647226564616) (lf 123710025097375) (lf 123710025097375)) (node (lf 114852675792889672658419804) (lf 8707863083279293595668) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 4093878285) (lf 864785695783780396) (lf 4093878285) (lf 4093878285)) (node (lf 139100906021045) (lf 9150422824656682041388) (lf 139100906021045) (lf 139100906021045)) (node (lf 1099008067021611172) (lf 8191345235418162102280) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 116061638510497148122693696) (lf 130852890460196) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 125905424130211) (lf 1008911878976176192) (lf 125905424130211) (lf 125905424130211)) (node (lf 128107132035209) (lf 1144037459111051360) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429788191944845590572) (lf 1044912086343778316) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3309885) (lf 8781650087062056714310) (lf 3309885) (lf 3309885)))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433769) (lf 1144052853146370172) (lf 1433769) (lf 1433769)) (node (lf 9076798001593970114710) (lf 120958292295748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547829) (lf 8707908115977032499214) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546515) (lf 1144000076588236828) (lf 10671546515) (lf 10671546515)) (node (lf 12416622745) (lf 9371954881531346681884) (lf 12416622745) (lf 12416622745)) (node (lf 6510338129) (lf 8781316786604770230280) (lf 6510338129) (lf 6510338129)) (node (lf 141304224522429) (lf 8560136011600552755226) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121508719730829) (lf 1144021519279570988) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808194401697948) (lf 837768494254080052) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9076843046387410583718) (lf 78074720927756) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3514795) (lf 108864268189756) (lf 3514795) (lf 3514795))) (node (node (lf 11342766243) (lf 125357748478052) (lf 11342766243) (lf 11342766243)) (node (lf 1925315) (lf 806222408020246540) (lf 1925315) (lf 1925315)) (node (lf 69826438324271) (lf 120955675049996) (lf 69826438324271) (lf 69826438324271)) (node (lf 3162443) (lf 140752387571806) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11611119757) (lf 774702708119928856) (lf 11611119757) (lf 11611119757)) (node (lf 93091568025198314593337380) (lf 7895918118056491204636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846119067) (lf 16577708126) (lf 16846119067) (lf 16846119067)) (node (lf 141303956283625) (lf 7674584206371291693076) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101165338624136) (lf 1026907585788018718) (lf 101165338624136) (lf 101165338624136)) (node (lf 1126004373065261234) (lf 900825489194090526) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140752589652176) (lf 90169080578056) (lf 140752589652176) (lf 140752589652176)) (node (lf 141304358887647) (lf 127553684439066) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122608365592731) (lf 878307492533633076) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114341567) (lf 9150449853951027707962) (lf 17114341567) (lf 17114341567)) (node (lf 128108608659625) (lf 8707529812508821061644) (lf 128108608659625) (lf 128108608659625)) (node (lf 3408153) (lf 990906273405468740) (lf 3408153) (lf 3408153))) (node (node (lf 12416524453) (lf 1117009268907638868) (lf 12416524453) (lf 12416524453)) (node (lf 16040730831) (lf 16577036300) (lf 16040730831) (lf 16040730831)) (node (lf 70926084202577) (lf 9445795892225754628108) (lf 70926084202577) (lf 70926084202577)) (lf 3490135))) (node (node (node (lf 14026907785) (lf 1116999920173121560) (lf 14026907785) (lf 14026907785)) (node (lf 417831) (lf 9150359765465805717532) (lf 417831) (lf 417831)) (node (lf 123709890928797) (lf 76974940848136) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816731) (lf 1044916484390289428) (lf 17114816731) (lf 17114816731))) (node (node (lf 8043618171440365453450) (lf 109964250382376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977629) (lf 8486529186987256873000) (lf 35738221977629) (lf 35738221977629)) (node (lf 107598678076773038304280612) (lf 1044909887320522760) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023808577) (lf 11006410788) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6510092317) (lf 1008908580441292858) (lf 6510092317) (lf 6510092317)) (node (lf 1630403) (lf 116561655234644) (lf 1630403) (lf 1630403)) (node (lf 909419) (lf 8117306059743079727116) (lf 909419) (lf 909419)) (node (lf 3195179) (lf 1153042459476590660) (lf 3195179) (lf 3195179))) (node (node (lf 7315234853) (lf 123154631360608) (lf 7315234853) (lf 7315234853)) (node (lf 6107603027) (lf 846775146168942612) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 7674584203072756809742) (lf 2056437) (lf 2056437)) (lf 3375461))))) (node (node (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (node (lf 59927477723173) (lf 1135030264486920288) (lf 59927477723173) (lf 59927477723173)) (node (lf 8043744303020015894674) (lf 16577101844) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 103363622961166) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 756690508633669660) (lf 10403094675) (lf 10403094675)) (node (lf 1564857) (lf 8264952078723155656732) (lf 1564857) (lf 1564857)) (node (lf 1135030266232520860) (lf 8781280757807751200776) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2072701) (lf 114359142055956) (lf 2072701) (lf 2072701))) (node (node (lf 4093878299) (lf 1026927928699289640) (lf 4093878299) (lf 4093878299)) (node (lf 33538661785629) (lf 1116985074618597416) (lf 33538661785629) (lf 33538661785629)) (node (lf 128108474425509) (lf 8191246156226359771144) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926889590881) (lf 1153011673150816292) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1297089473536049176) (lf 102263910432826) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1468229559387799623) (lf 125357748256868) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16040943843) (lf 846753700323491852) (lf 16040943843) (lf 16040943843)) (node (lf 3473717) (lf 1071984262045827140) (lf 3473717) (lf 3473717)))) (node (node (node (lf 303125) (lf 3252619) (lf 303125) (lf 303125)) (node (lf 11142328850567594819598) (lf 1144040762276560998) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 103366106054716) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 120955809267726) (lf 7852564565) (lf 7852564565))) (node (node (lf 954848893111279762) (lf 1008892087766876188) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3825639465) (lf 109961632677916) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918371161194702) (lf 5682263782215928414216) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224768237) (lf 9445804903823055896596) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 51131384569877) (lf 1008913530458210348) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557138589) (lf 1026930677746794540) (lf 106115557138589) (lf 106115557138589)) (node (lf 61029808136231) (lf 8707863076682223829000) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304358969537) (lf 8707908128071660404772) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 125906229469349) (lf 105562445316160) (lf 125906229469349) (lf 125906229469349)) (node (lf 1044949476249747592) (lf 1117019159479058534) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307833233580) (lf 108861046964236) (lf 130307833233580) (lf 130307833233580)) (node (lf 3473729) (lf 140751448047696) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110511187370119) (lf 3383707) (lf 110511187370119) (lf 110511187370119)) (node (lf 1581225) (lf 7084252369413516525592) (lf 1581225) (lf 1581225)) (node (lf 6241869851) (lf 135805256138820) (lf 6241869851) (lf 6241869851)) (node (lf 974935) (lf 7674539170375017906196) (lf 974935) (lf 974935))) (node (node (lf 7895918115861830975622) (lf 783713205909569566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622825) (lf 1134992876326748188) (lf 16711622825) (lf 16711622825)) (node (lf 8657838161) (lf 7305604282303086018568) (lf 8657838161) (lf 8657838161)) (node (lf 9445872513900345131228) (lf 999883785980379162) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990895282651824268) (lf 109964250431534) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4362592303) (lf 8265006135112823734324) (lf 4362592303) (lf 4362592303)) (node (lf 66527500755045) (lf 8781289767206029213708) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195149) (lf 140750105870396) (lf 3195149) (lf 3195149))) (node (node (lf 15503515783) (lf 13423370352) (lf 15503515783) (lf 15503515783)) (node (lf 5436465223) (lf 693631311851765772) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712696983758) (lf 140746884644876) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 3211601) (lf 8560289170271767347292) (lf 3211601) (lf 3211601)))) (node (node (node (lf 148439304617999) (lf 864774700667502616) (lf 148439304617999) (lf 148439304617999)) (node (lf 103915996881045) (lf 8264898035527627112476) (lf 103915996881045) (lf 103915996881045)) (node (lf 68725987057749) (lf 1112516666208354398) (lf 68725987057749) (lf 68725987057749)) (node (lf 1121531563521933496) (lf 8781388850795878055956) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1270046982769180699) (lf 1134993976845107230) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 35738222026805) (lf 7084360464600666636328) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504007331) (lf 7305757404690416893960) (lf 15504007331) (lf 15504007331)) (node (lf 9445881521099734106302) (lf 8707854079378573721626) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 999903581552459926) (lf 1026927929504596020) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325167) (lf 954873085050912832) (lf 17114325167) (lf 17114325167)) (node (lf 136904835899561) (lf 7674539165976971395084) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326235) (lf 1153035862406725700) (lf 3326235) (lf 3326235))) (node (node (lf 128104447385737) (lf 1026938372113596502) (lf 128104447385737) (lf 128104447385737)) (node (lf 14966972559) (lf 1112516660705427468) (lf 14966972559) (lf 14966972559)) (node (lf 13577380161132323242088) (lf 8117234003248553295886) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3195229)))) (node (node (node (node (lf 1597579) (lf 3195245) (lf 1597579) (lf 1597579)) (node (lf 15906218149) (lf 1035953271707844708) (lf 15906218149) (lf 15906218149)) (node (lf 51132995510293) (lf 1071955127537877012) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056371) (lf 936826793187901454) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 783712106397941788) (lf 14161240211) (lf 14161240211)) (node (lf 1564851) (lf 7084387479601361141788) (lf 1564851) (lf 1564851)) (node (lf 69825498701911) (lf 6051171642093026263048) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889558125) (lf 120956211920916) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 51129237069845) (lf 1135014319756378152) (lf 51129237069845) (lf 51129237069845)) (node (lf 95509714830349899516968988) (lf 8264952087519248678956) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 134705812644005) (lf 114358336749576) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926889394241) (lf 8117504231320823922724) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1017911383462019235) (lf 1135009370007896122) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 127008023060679) (lf 136352864600176) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930661) (lf 8560136003903971360780) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408183) (lf 8191291226307494019142) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 16040452239) (lf 138551552344176) (lf 16040452239) (lf 16040452239)) (node (lf 122609976631495) (lf 135802974158916) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114405) (lf 140747018862606) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 1035935127148740636) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 8265105201110486532124) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918370892693662) (lf 7305577260705321746440) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139105067180221) (lf 8191093043734633545754) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506572230805) (lf 94567329038380) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472861) (lf 8265105209906579554348) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407277777095) (lf 9445795890026731372552) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224555201) (lf 891816085010546748) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1026919682362613922) (lf 1135012668542779456) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 876635) (lf 806229004821676040) (lf 876635) (lf 876635)) (node (lf 1957999) (lf 8781541968785162420236) (lf 1957999) (lf 1957999)) (node (lf 3195205) (lf 122060555403356) (lf 3195205) (lf 3195205)))) (node (node (node (lf 110512261243017) (lf 3539327) (lf 110512261243017) (lf 110512261243017)) (node (lf 1482931) (lf 9297933715856727310360) (lf 1482931) (lf 1482931)) (node (lf 14832853203) (lf 130853897093188) (lf 14832853203) (lf 14832853203)) (node (lf 2023639) (lf 8559982885914686996500) (lf 2023639) (lf 2023639))) (node (node (lf 10330428896601853558792) (lf 864777999202385950) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228358203) (lf 6641602572536254922782) (lf 4228358203) (lf 4228358203)) (node (lf 141302345490641) (lf 8191047997842755108872) (lf 141302345490641) (lf 141302345490641)) (node (lf 9335178535360133824700) (lf 1153006175592677402) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2080563215) (lf 1035935128356700206) (lf 2080563215) (lf 2080563215)) (node (lf 4228341791) (lf 1035937877538422836) (lf 4228341791) (lf 4228341791)) (node (lf 66527500754985) (lf 6936642381429482881036) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162383) (lf 8707863105269526151228) (lf 3162383) (lf 3162383))) (node (node (lf 10920940888539839889416) (lf 139651400097918) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 6375989319) (lf 1112492471449255948) (lf 6375989319) (lf 6375989319)) (node (lf 1144045712428351662) (lf 9445723834631716569100) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3342673) (lf 9445777921807710224476) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7600842271574514024582) (lf 1008889888743620632) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 6936804533563976614036) (lf 6641602571436743295004) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12839492374438441861204) (lf 1112519965414375528) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615707) (lf 8117414150532183326740) (lf 8389615707) (lf 8389615707))) (node (node (lf 102815008792731) (lf 878296496611885096) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064504365) (lf 1026930677478359080) (lf 33539064504365) (lf 33539064504365)) (node (lf 64328745951333) (lf 8707709954294892953608) (lf 64328745951333) (lf 64328745951333)) (node (lf 2105473) (lf 8707908122574102265882) (lf 2105473) (lf 2105473))) (node (node (lf 2080612377) (lf 1135014320561684532) (lf 2080612377) (lf 2080612377)) (node (lf 11806492703664705601592) (lf 1117002671636545600) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1117020816129425576) (lf 8559982881516640485388) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326241) (lf 15838576708) (lf 3326241) (lf 3326241))) (node (node (lf 3959808045) (lf 1117010368419266646) (lf 3959808045) (lf 3959808045)) (node (lf 184724396580942) (lf 98415820701710) (lf 184724396580942) (lf 184724396580942)) (node (lf 958563) (lf 693632412504244238) (lf 958563) (lf 958563)) (lf 3162463)))) (node (node (node (node (lf 873787397950750854) (lf 3375473) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 103915460010125) (lf 1117018065000661092) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544308438262509764628) (lf 990890334647713818) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2007157) (lf 1044913185855406094) (lf 2007157) (lf 2007157))) (node (node (lf 46732801155093) (lf 878304192388087836) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564823) (lf 900825489059872796) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424664121374) (lf 7674485120582419595272) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 68727329366109) (lf 8560280123490093989908) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1946329101) (lf 878300894926897196) (lf 1946329101) (lf 1946329101)) (node (lf 139101174472891) (lf 900822191598682156) (lf 139101174472891) (lf 139101174472891)) (node (lf 1062977070778040484) (lf 120955406614536) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926084087873) (lf 122056797306916) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 55528357437477) (lf 109964250579008) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486430125394151096454) (lf 9298185957018279116896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788193594314408036) (lf 9395798028) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 129755660517446) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 12953444525) (lf 1135043458626453624) (lf 12953444525) (lf 12953444525)) (node (lf 1108007568553951382) (lf 1466436) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549845) (lf 8560289127390813863950) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268893331) (lf 1116999920441557020) (lf 10268893331) (lf 10268893331)) (node (lf 8120639513) (lf 1008892085954936860) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329693) (lf 8191020976244990836744) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719037) (lf 846761396904886298) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914386137229) (lf 1135001673426501676) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100905906333) (lf 9371954890327439704108) (lf 139100905906333) (lf 139100905906333)) (node (lf 131407143297191) (lf 639588117464072204) (lf 131407143297191) (lf 131407143297191)) (node (lf 1157564759124213952) (lf 1062952873400762428) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 3154452519) (lf 116561655914580) (lf 3154452519) (lf 3154452519)) (node (lf 1925327) (lf 990890333439754248) (lf 1925327) (lf 1925327)) (node (lf 62129856897071) (lf 8707800028486463782924) (lf 62129856897071) (lf 62129856897071)) (node (lf 3211591) (lf 140752253354076) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1269899) (lf 878287699444989976) (lf 1269899) (lf 1269899)) (node (lf 1482805) (lf 7822284261949826400280) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 1062963873282097232) (lf 16846151899) (lf 16846151899)) (node (lf 13872528070710259515448) (lf 6936714443421567451156) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 84122707067016) (lf 963877533244899358) (lf 84122707067016) (lf 84122707067016)) (node (lf 138001528627387) (lf 9371720695450234617886) (lf 138001528627387) (lf 138001528627387)) (node (lf 140752589668572) (lf 9445426594857286320136) (lf 140752589668572) (lf 140752589668572)) (node (lf 115457138711704186634616894) (lf 8191291202118238208026) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122606218076311) (lf 1135014320159031342) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575611) (lf 1144013269855240244) (lf 12953575611) (lf 12953575611)) (node (lf 66528037642281) (lf 8117234002149041668108) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293455) (lf 1062958370958917700) (lf 3293455) (lf 3293455))) (node (node (lf 11342766245) (lf 1026937276360065108) (lf 11342766245) (lf 11342766245)) (node (lf 6375989263) (lf 9395658764) (lf 6375989263) (lf 6375989263)) (node (lf 62129856946257) (lf 8781695091172493295628) (lf 62129856946257) (lf 62129856946257)) (node (lf 3359063) (lf 8781713156148537688168) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1171593) (lf 1035935126880305176) (lf 1171593) (lf 1171593)) (node (lf 9002857884217955877012) (lf 7822194192156302082076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12839492374438441811996) (lf 6936606350433440595976) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980599019) (lf 9932668948) (lf 16980599019) (lf 16980599019))) (node (node (lf 6862900449933387776138) (lf 878304193193394216) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570860077) (lf 8265096200508301541416) (lf 68723570860077) (lf 68723570860077)) (node (lf 64328745918533) (lf 9127362568) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023841345) (lf 8707709969688055742500) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6509813785) (lf 109964250529850) (lf 6509813785) (lf 6509813785)) (node (lf 17248559293) (lf 1144019866925006912) (lf 17248559293) (lf 17248559293)) (node (lf 1925227) (lf 7305649320498383061004) (lf 1925227) (lf 1925227)) (node (lf 3457321) (lf 1044956066809086020) (lf 3457321) (lf 3457321))) (node (node (lf 1417261) (lf 1026943869671735392) (lf 1417261) (lf 1417261)) (node (lf 15101206729) (lf 990890333842407438) (lf 15101206729) (lf 15101206729)) (node (lf 811091) (lf 9445426598155821203470) (lf 811091) (lf 811091)) (lf 3440993)))) (node (node (node (node (lf 565257) (lf 3359091) (lf 565257) (lf 565257)) (node (lf 1062952877763625100) (lf 1144039662764933220) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 120960574963860) (lf 135800692441124) (lf 120960574963860) (lf 120960574963860)) (node (lf 8121131061) (lf 8560181040999756775438) (lf 8121131061) (lf 8121131061))) (node (node (lf 117108525703317) (lf 109964250284060) (lf 117108525703317) (lf 117108525703317)) (node (lf 2023575) (lf 864776897878818844) (lf 2023575) (lf 2023575)) (node (lf 140202833862815) (lf 8559928836122088685576) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658419772) (lf 9445732846229017837588) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6241361933) (lf 878307491996762156) (lf 6241361933) (lf 6241361933)) (node (lf 103916399599773) (lf 9297996777246626889772) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892455) (lf 8560280116893024223240) (lf 1892455) (lf 1892455)) (node (lf 141304359002361) (lf 140748495257636) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 99517413499043) (lf 1008913531800387648) (lf 99517413499043) (lf 99517413499043)) (node (lf 127557309112518) (lf 9372063005305799114848) (lf 127557309112518) (lf 127557309112518)) (node (lf 139104127639781) (lf 1062926485121695756) (lf 139104127639781) (lf 139104127639781)) (node (lf 3350935) (lf 9445777909713082318918) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 1581231) (lf 1144052856904466556) (lf 1581231) (lf 1581231)) (node (lf 1794139) (lf 135804450734148) (lf 1794139) (lf 1794139)) (node (lf 16443416757) (lf 8781713106670514438158) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429642899) (lf 1144021518205829148) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 1026906484464451612) (lf 16711622837) (lf 16711622837)) (node (lf 8657838175) (lf 9445399573259522048008) (lf 8657838175) (lf 8657838175)) (node (lf 139104664527069) (lf 8707709964190497603610) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 846763051944411276) (lf 878300895061114926) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9298023808194401632412) (lf 9150422829054728552500) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076870068535266164902) (lf 8117206980551277395980) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 114361826410556) (lf 3547567) (lf 3547567))) (node (node (lf 11342766215) (lf 125357748936804) (lf 11342766215) (lf 11342766215)) (node (lf 1925339) (lf 1112467182681440268) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 122055186694156) (lf 69826438291503) (lf 69826438291503)) (node (lf 3195211) (lf 129757942218856) (lf 3195211) (lf 3195211)))) (node (node (node (lf 94568470126730) (lf 878296495538143256) (lf 94568470126730) (lf 94568470126730)) (node (lf 93091568025198314593337364) (lf 8264852999531353325596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029675162) (lf 16577790056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956185273) (lf 90169885884436) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1269787) (lf 1026927928028200990) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 9150449838557864919070) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6913040483) (lf 8117306057544056471560) (lf 6913040483) (lf 6913040483)) (node (lf 141304358887615) (lf 129752707727386) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 122606218043535) (lf 109964250480692) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325103) (lf 1026930678686318650) (lf 12819325103) (lf 12819325103)) (node (lf 136904835915977) (lf 9445399575458545303564) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490073) (lf 999913472794427460) (lf 3490073) (lf 3490073))) (node (node (lf 11342749833) (lf 1135023663659057236) (lf 11342749833) (lf 11342749833)) (node (lf 14966972615) (lf 990890333708189708) (lf 14966972615) (lf 14966972615)) (node (lf 70926084186217) (lf 6051198666989325418510) (lf 70926084186217) (lf 70926084186217)) (lf 3391835))) (node (node (node (lf 1712269) (lf 1134990678310223896) (lf 1712269) (lf 1712269)) (node (lf 516135) (lf 9297933718055750565916) (lf 516135) (lf 516135)) (node (lf 139103322218653) (lf 8117197971152999383048) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816699) (lf 1062930883168206868) (lf 17114816699) (lf 17114816699))) (node (node (lf 8043618172539877081226) (lf 954870334661230632) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723839311925) (lf 1026913081534218280) (lf 68723839311925) (lf 68723839311925)) (node (lf 107598382910851810972958756) (lf 1062924286098440200) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70927023743073) (lf 990882084149559332) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 6510092313) (lf 1008913531397734458) (lf 6510092313) (lf 6510092313)) (node (lf 1728707) (lf 1117009269243183188) (lf 1728707) (lf 1728707)) (node (lf 1007723) (lf 8560027917512914272268) (lf 1007723) (lf 1007723)) (node (lf 3440943) (lf 1044957166320730180) (lf 3440943) (lf 3440943))) (node (node (lf 4094009357) (lf 123158389456992) (lf 4094009357) (lf 4094009357)) (node (lf 6107619411) (lf 98416223354900) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 90169483231246) (lf 2007267) (lf 2007267)) (lf 3391845))))) (node (node (node (node (node (lf 1597575) (lf 3424615) (lf 1597575) (lf 1597575)) (node (lf 59927477723149) (lf 1144037459983581280) (lf 59927477723149) (lf 59927477723149)) (node (lf 1744981) (lf 990890334245060628) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 8117414147233648443406) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 878294296783290396) (lf 14161191059) (lf 14161191059)) (node (lf 1515687) (lf 8412526031313100505116) (lf 1515687) (lf 1515687)) (node (lf 1135028616763703452) (lf 9445363544462503018504) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889607277) (lf 8191291198819703324692) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 6241361947) (lf 1035935127954047016) (lf 6241361947) (lf 6241361947)) (node (lf 68723570810925) (lf 6862999537914772619308) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307497681061) (lf 8560181037701221892104) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889590849) (lf 108862657576996) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1297089473536032792) (lf 107214866874426) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 179226167328839) (lf 1117018065336205412) (lf 179226167328839) (lf 179226167328839)) (node (lf 16846282987) (lf 7305757406889440149516) (lf 16846282987) (lf 16846282987)) (node (lf 3506485) (lf 1071986461069115460) (lf 3506485) (lf 3506485)))) (node (node (node (lf 565269) (lf 3375481) (lf 565269) (lf 565269)) (node (lf 11745419407) (lf 136348770959472) (lf 11745419407) (lf 11745419407)) (node (lf 52232641470535) (lf 135802303053884) (lf 52232641470535) (lf 52232641470535)) (node (lf 7852564533) (lf 122055320911886) (lf 7852564533) (lf 7852564533))) (node (node (lf 954862087250813074) (lf 1008913529384468508) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825639449) (lf 1117002669220626460) (lf 3825639449) (lf 3825639449)) (node (lf 8265145767599913156766) (lf 6051198663690790535176) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224768221) (lf 738675005847797786) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 51131384569869) (lf 1026915282369413164) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472885) (lf 1135017068803883052) (lf 139101174472885) (lf 139101174472885)) (node (lf 108203214782563847118798886) (lf 8781650052977196253192) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358772929) (lf 8781713118765142343716) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 125906229502117) (lf 107215269527616) (lf 125906229502117) (lf 125906229502117)) (node (lf 127557309112456) (lf 1112466082901360648) (lf 127557309112456) (lf 127557309112456)) (node (lf 138554371817644) (lf 8117459182130410602508) (lf 138554371817644) (lf 138554371817644)) (node (lf 3522881) (lf 8191345275000580702288) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11342651529) (lf 3441023) (lf 11342651529) (lf 11342651529)) (node (lf 105564794618024) (lf 8264843990133075312664) (lf 105564794618024) (lf 105564794618024)) (node (lf 6376087579) (lf 129754385449028) (lf 6376087579) (lf 6376087579)) (node (lf 2040055) (lf 84672327663636) (lf 2040055) (lf 2040055))) (node (node (lf 1253401) (lf 878300893987373086) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 1144000075715706908) (lf 16711622809) (lf 16711622809)) (node (lf 12987084341976450695248) (lf 7674539163777948139528) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 9445872513900345131196) (lf 1044919782925172762) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1302559) (lf 1008913530592428078) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 9150449850652492824628) (lf 4362592287) (lf 4362592287)) (node (lf 57731273498665) (lf 9445372553860781031436) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260685) (lf 8560280145480326545468) (lf 3260685) (lf 3260685))) (node (node (lf 8486285992611741450374) (lf 136352864755832) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6376005711) (lf 806229005090111500) (lf 6376005711) (lf 6376005711)) (node (lf 1144045712696983726) (lf 8191345237617185357836) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3244369) (lf 8707863122861712195676) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1216014783430770703) (lf 878307490654584856) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 134702859460773) (lf 756690506821730332) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332555767837) (lf 1062971569863491678) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410315186360) (lf 9445471637450629873684) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1270064574955225115) (lf 1135014319085289502) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 35738222026797) (lf 900818892795314216) (lf 35738222026797) (lf 35738222026797)) (node (lf 8634112179769926238370) (lf 103363220307976) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445881521099733975230) (lf 9445723842328297963546) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 999903581552459918) (lf 1035935128759353396) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325151) (lf 1008916280579457088) (lf 17114325151) (lf 17114325151)) (node (lf 128108474212521) (lf 84671790792716) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178785) (lf 14764703812) (lf 3178785) (lf 3178785))) (node (node (lf 15637881001) (lf 1026938375871692886) (lf 15637881001) (lf 15637881001)) (node (lf 16040714383) (lf 806225706689396750) (lf 16040714383) (lf 16040714383)) (node (lf 13577312605488510992464) (lf 8559955861018387841038) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3277149)))) (node (node (node (node (lf 1335443) (lf 3309933) (lf 1335443) (lf 1335443)) (node (lf 12684992653) (lf 125353654616164) (lf 12684992653) (lf 12684992653)) (node (lf 12544308438262509879364) (lf 98416626008090) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1859795) (lf 9530015758) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 878297595318222876) (lf 1220629) (lf 1220629)) (node (lf 1466535) (lf 900822190524940316) (lf 1466535) (lf 1466535)) (node (lf 53332690001951) (lf 6936615357632695353352) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889492573) (lf 127553281785876) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 33537051025421) (lf 1144021519011135528) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187765) (lf 9150395803058917769260) (lf 106115557187765) (lf 106115557187765)) (node (lf 134706081079461) (lf 8117504215927661133832) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926621089889) (lf 8191291207615796346916) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 1351717) (lf 1135014320964337722) (lf 1351717) (lf 1351717)) (node (lf 127007083520135) (lf 8412724220483030745172) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129722662957) (lf 8707709956493916209164) (lf 62129722662957) (lf 62129722662957)) (node (lf 3424567) (lf 8781587036667273412678) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 3473785) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 139647305891952) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211661586583) (lf 114361222430788) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114389) (lf 8560280120191559106574) (lf 16712114389) (lf 16712114389))) (node (node (lf 2080579607) (lf 85771236016156) (lf 2080579607) (lf 2080579607)) (node (lf 8120705081) (lf 963856089681149980) (lf 8120705081) (lf 8120705081)) (node (lf 9371950412022486253726) (lf 7674512142180183867400) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139105067049149) (lf 8707601877799440515098) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 103914386186381) (lf 107213927350316) (lf 103914386186381) (lf 103914386186381)) (node (lf 103915996946589) (lf 9371909854331165917228) (lf 103915996946589) (lf 103915996946589)) (node (lf 131407277777063) (lf 5460875833932270125068) (lf 131407277777063) (lf 131407277777063)) (node (lf 141303956119745) (lf 12617023548) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1026919682631049378) (lf 1135014321366990912) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 181426532859982) (lf 98415418048520) (lf 181426532859982) (lf 181426532859982)) (node (lf 69826572574827) (lf 114358605185036) (lf 69826572574827) (lf 69826572574827)) (node (lf 3227973) (lf 127558113624156) (lf 3227973) (lf 3227973)))) (node (node (node (lf 900812294652502150) (lf 3178881) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1532083) (lf 7084360455804573614104) (lf 1532083) (lf 1532083)) (node (lf 16846135515) (lf 135805658841156) (lf 16846135515) (lf 16846135515)) (node (lf 2039929) (lf 8707556838504631844884) (lf 2039929) (lf 2039929))) (node (node (lf 84122774184073) (lf 878307491057238046) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094124059) (lf 6862963501421172195358) (lf 4094124059) (lf 4094124059)) (node (lf 141302345474257) (lf 8559982879317617229832) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445872510601273245884) (lf 8560181047596826542106) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6375596047) (lf 107214061568046) (lf 6375596047) (lf 6375596047)) (node (lf 8523341883) (lf 1008905280094470196) (lf 8523341883) (lf 8523341883)) (node (lf 66528037642341) (lf 666609715228344332) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211535) (lf 8707908141265799938108) (lf 3211535) (lf 3211535))) (node (node (lf 89464347826474012186542088) (lf 963886881576763476) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7449731143) (lf 98415686483980) (lf 7449731143) (lf 7449731143)) (node (lf 9372022478413690945710) (lf 8707863078881247084556) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3391829) (lf 8707908159957497610334) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9597722761) (lf 1008913529116033048) (lf 9597722761) (lf 9597722761)) (node (lf 9002857885867424759972) (lf 6862963500321660567580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12839366271999406669852) (lf 5239505895649074839560) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389615675) (lf 8707709960891962720276) (lf 8389615675) (lf 8389615675))) (node (node (lf 120407194837147) (lf 878297596123529256) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064504349) (lf 1035937876733116456) (lf 33539064504349) (lf 33539064504349)) (node (lf 59930430971973) (lf 8781496930589865377800) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023841401) (lf 8781713113267584204826) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 4362330141) (lf 1144021519816441908) (lf 4362330141) (lf 4362330141)) (node (lf 12953575613) (lf 1008911877164236864) (lf 12953575613) (lf 12953575613)) (node (lf 1049465172316979368) (lf 8707556834106585333772) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375401) (lf 15972810820) (lf 3375401) (lf 3375401))) (node (node (lf 7181131821) (lf 1135024763170685014) (lf 7181131821) (lf 7181131821)) (node (lf 184725470322766) (lf 135799216046094) (lf 184725470322766) (lf 184725470322766)) (node (lf 1007715) (lf 7674539167076483022862) (lf 1007715) (lf 1007715)) (lf 3211615)))) (node (node (node (node (lf 106505) (lf 3441009) (lf 106505) (lf 106505)) (node (lf 130304812884133) (lf 1135032459752079460) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510330785941) (lf 846775147242684452) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389599349) (lf 1062927584633323534) (lf 8389599349) (lf 8389599349))) (node (node (lf 46732801187861) (lf 864776899690758172) (lf 46732801187861) (lf 46732801187861)) (node (lf 2023615) (lf 7822284264148849655836) (lf 2023615) (lf 2023615)) (node (lf 140202833862871) (lf 78074452492296) (lf 140202833862871) (lf 140202833862871)) (node (lf 68727329366077) (lf 8707854076080038838292) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 4093878293) (lf 837764098019508268) (lf 4093878293) (lf 4093878293)) (node (lf 103916399665325) (lf 8264979109117012951084) (lf 103916399665325) (lf 103916399665325)) (node (lf 1099005867797004452) (lf 129751499767816) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 116061638510497148659695712) (lf 127554355527716) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 55528894308389) (lf 954870336271843392) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 1117015860944175200) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429734148749317144620) (lf 990868890010025996) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3440955) (lf 140750776959046) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 1433773) (lf 1144050654123114616) (lf 1433773) (lf 1433773)) (node (lf 1108003719927611542) (lf 974916) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549813) (lf 8707863079980758712334) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671562903) (lf 1134992877333479452) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 9150593952646429409308) (lf 12953526453) (lf 12953526453)) (node (lf 6510338141) (lf 8559955857719852957704) (lf 6510338141) (lf 6510338141)) (node (lf 141304224653533) (lf 103364428267546) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572181645) (lf 1135014320024813612) (lf 121506572181645) (lf 121506572181645)) (node (lf 7084401006900703232156) (lf 7084387492795500675124) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9076870068535266394310) (lf 7305550241306580729868) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 1157564758855778496) (lf 1071960072789721148) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 6912548903) (lf 117661167542358) (lf 6912548903) (lf 6912548903)) (node (lf 1695883) (lf 990866692798906376) (lf 1695883) (lf 1695883)) (node (lf 69826572574767) (lf 8781587004781436207116) (lf 69826572574767) (lf 69826572574767)) (node (lf 3227975) (lf 129757271130206) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1155085) (lf 711652313336627224) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 8265006119719660945432) (lf 33538930286629) (lf 33538930286629)) (node (lf 14967070875) (lf 14765416540) (lf 14967070875) (lf 14967070875)) (node (lf 13872496543863466164280) (lf 738671707312914452) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 101165338640532) (lf 1008893187278503966) (lf 101165338640532) (lf 101165338640532)) (node (lf 138001394393243) (lf 7084360459103108497438) (lf 138001394393243) (lf 138001394393243)) (node (lf 1153045214564942032) (lf 738665110243147784) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304358985967) (lf 120956614574106) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 105014032031887) (lf 1144021519413788718) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575599) (lf 8265006138411358617658) (lf 12953575599) (lf 12953575599)) (node (lf 136904835916005) (lf 8191020978444014092300) (lf 136904835916005) (lf 136904835916005)) (node (lf 3326223) (lf 1153030364848504900) (lf 3326223) (lf 3326223))) (node (node (lf 92919941079177) (lf 1035944475614822484) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731087) (lf 12013633548) (lf 7449731087) (lf 7449731087)) (node (lf 70926084202601) (lf 9445777877827245113356) (lf 70926084202601) (lf 70926084202601)) (node (lf 3408215) (lf 9445804952201567518828) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1712271) (lf 83572212760600) (lf 1712271) (lf 1712271)) (node (lf 516153) (lf 8264916049926136627228) (lf 516153) (lf 516153)) (node (lf 139103322218715) (lf 630578719186059272) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599003) (lf 990873288056537108) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043492070650799079562) (lf 878307491728326696) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570860061) (lf 9298113868637915480104) (lf 68723570860061) (lf 68723570860061)) (node (lf 59930162274341) (lf 990866690986770440) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023808625) (lf 891802890871013412) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 6510092319) (lf 954870335869190202) (lf 6510092319) (lf 6510092319)) (node (lf 17248559289) (lf 9372062987713613070400) (lf 17248559289) (lf 17248559289)) (node (lf 7449976939) (lf 7674584201973245181964) (lf 7449976939) (lf 7449976939)) (node (lf 3522857) (lf 1062970465587003460) (lf 3522857) (lf 3522857))) (node (node (lf 4094009381) (lf 1026943873429831776) (lf 4094009381) (lf 4094009381)) (node (lf 123159329751240) (lf 806229005626982420) (lf 123159329751240) (lf 123159329751240)) (node (lf 111830139851395718072385586) (lf 738668408778031118) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3490145)))) (node (node (node (node (lf 172045) (lf 3391859) (lf 172045) (lf 172045)) (node (lf 1433647) (lf 126456924340326) (lf 1433647) (lf 1433647)) (node (lf 134154714497172) (lf 936847139790258212) (lf 134154714497172) (lf 134154714497172)) (node (lf 8389566565) (lf 9445624756539425865742) (lf 8389566565) (lf 8389566565))) (node (node (lf 117110136316053) (lf 954848892238331932) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361316282518) (lf 9150449837458353291292) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699612375) (lf 8707502788712033533960) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792889672658288700) (lf 8707908119275567382548) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6241624093) (lf 109964250415148) (lf 6241624093) (lf 6241624093)) (node (lf 139100906021037) (lf 900825490133614636) (lf 139100906021037) (lf 139100906021037)) (node (lf 57731273482311) (lf 8707854069482969071624) (lf 57731273482311) (lf 57731273482311)) (node (lf 141304359002337) (lf 8707854084876131860516) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 125906229436579) (lf 1026926277485690944) (lf 125906229436579) (lf 125906229436579)) (node (lf 114362699792520) (lf 1035953266137808996) (lf 114362699792520) (lf 114362699792520)) (node (lf 139104127639725) (lf 1071933684510654476) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375425) (lf 120960238452816) (lf 3375425) (lf 3375425)))) (node (node (node (lf 145138219417609) (lf 3441021) (lf 145138219417609) (lf 145138219417609)) (node (lf 12953428137) (lf 6198808653873847435288) (lf 12953428137) (lf 12953428137)) (node (lf 6376104027) (lf 122057803939908) (lf 6376104027) (lf 6376104027)) (node (lf 991351) (lf 9445795893325266255886) (lf 991351) (lf 991351))) (node (node (lf 10671546503) (lf 878294296917508126) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 9150611967044938924060) (lf 12953526425) (lf 12953526425)) (node (lf 70925010313297) (lf 6051225685288554807304) (lf 70925010313297) (lf 70925010313297)) (node (lf 139104664527037) (lf 936833390257668122) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 990878240020267148) (lf 837765197531136046) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9298010295745849426076) (lf 9297996781644673400884) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076870067985174806694) (lf 8190993956846249820172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3383707) (lf 120958896275516) (lf 3383707) (lf 3383707))) (node (node (lf 15503532199) (lf 126457260105830) (lf 15503532199) (lf 15503532199)) (node (lf 1794187) (lf 666609714087493644) (lf 1794187) (lf 1794187)) (node (lf 110620845065368920025317422) (lf 127552744914956) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3260747) (lf 140753058660456) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1171471) (lf 878300893584719896) (lf 1171471) (lf 1171471)) (node (lf 93091568007182266614972436) (lf 9371657643955939688476) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1810525) (lf 15839158380) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284712) (lf 8117306064141126238228) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 32437673631771) (lf 86870747643934) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126003273486450842) (lf 1008916278297755678) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15504023779) (lf 8191093033839028895752) (lf 15504023779) (lf 15504023779)) (node (lf 141304358756543) (lf 130852219371546) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122608365592719) (lf 954870335466537012) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325087) (lf 1035937877941076026) (lf 12819325087) (lf 12819325087)) (node (lf 136904835915945) (lf 6051225687487578062860) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162395) (lf 1044949469739221060) (lf 3162395) (lf 3162395))) (node (node (lf 15637749925) (lf 1135023667417153620) (lf 15637749925) (lf 15637749925)) (node (lf 16040714439) (lf 999876089398845452) (lf 16040714439) (lf 16040714439)) (node (lf 62129722695761) (lf 666610814739972110) (lf 62129722695761) (lf 62129722695761)) (lf 3440987))) (node (node (node (lf 1712265) (lf 1135014318682636312) (lf 1712265) (lf 1712265)) (node (lf 516119) (lf 900815593455075356) (lf 516119) (lf 516119)) (node (lf 139103053717661) (lf 8190984947447971807240) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846250171) (lf 1071938082557165588) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286173) (lf 963877533915988008) (lf 1286173) (lf 1286173)) (node (lf 35738221912093) (lf 9150611973642008690728) (lf 35738221912093) (lf 35738221912093)) (node (lf 107598678058756990325784612) (lf 1071931485487398920) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70927023743041) (lf 999889283538518052) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1297071879068287000) (lf 1026922978950807610) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1859779) (lf 1035951073020133472) (lf 1859779) (lf 1859779)) (node (lf 16040960235) (lf 8707601870102859120652) (lf 16040960235) (lf 16040960235)) (node (lf 3375413) (lf 1062971565098647620) (lf 3375413) (lf 3375413))) (node (node (lf 7315365933) (lf 1117015862219309152) (lf 7315365933) (lf 7315365933)) (node (lf 14698586323) (lf 135799618699284) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 8707601871202370748430) (lf 2007251) (lf 2007251)) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p31648 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43a605b8fe48feb20ac3fa42db849e0b6a0bfc17f0ebf1d7c41a87668edb1e743b650e7a0421a0a7c7c5870b0a184a7c6cf9b1f1e0f4c7c64f9b87920f1c7cd50e580220f0a871c6db0b95438633c82daa1bf0dfc3094799906e1e623bcc77910154376068829e87530ea407350db8dae172a3b5c8110ed51f9641b87e4886f193421b50d788961b6c86b50d98896435e26584aaa1ab047c23850d380aa021481c50d1810a115c07b50cf8c9a192425750cd8c9a192425250cb8a5a1722864c0a5064a029a3b1c8110ec5431e2608dbaa18b1aa435a8612a18713c477d480f8fe2203c2cc50c189823eb285fc7cd0fd60fb41d4846ea17b002402e41eb83d6034402750b3836e3f62256c2c301b112a625683b3095142a61da83bd094d4156324836120a91b9e32486e6a107021400a50458cd6190437885b70da5410e126809b057609c2513c05505b3093c16c49ff931a1c1c4c449b1a08a27fc4d686ef136127fe37d8707147526a684189a914661c2c5134167a166059c82189fe8f831f041d7474b8e961e743e642d986be0b62331c6470cc5108e32384228e8320943a046678c8e199a842d08511260bd4444508585ee0c2c48b5077877e0edc255886d0949210e8428842a0af20dc40650098c8e40224cdd05704b9235e163900890db0154029835901820582432c8651336235c4364865a0ee42a4432507782fa41da85dc6ef0e0628ba51bca370de2289a168c24b05a142e602a8053216f0a24142816091d30d0c1a488c90f1223a285ac79f108b211442150b382ce26a2858c44702a2039a3d6c8370f5942be7ff8742884715a421150ad8f6e20943a848418fda20d43e147a78f4e1ea44204783905a1e0a855c09504b91e564228794a15305dc42b48d782e605f446b50a3a14624e2853c1111c85429602a831b206d428e48d86fb126142860df853aa13f22cc37b88baa13b0a54069509b8a06184a84cca0304b9414e32382c520a5425e32385650cc142563239052a127289c51b86fd13fd41ae31f82a920d541261b285c893f741244fd8a270e262692824d04921261c3c4cd50938e221c4c4fd4a07940e1c3c37c8a2ea12318fc30d8ff50cae1f5684287d4824b04946b4507d84e60c8c0d5492d8e0624b23c4c36120f91cf639e878884bb092412e47cf907a1f3a847c8970e2222ba846c05500a2423283ad0750199414623e9050a11b0454845c101023235a2844c24d064e0adc31b8270a0a301540289050a10f15544e15085908a209a841d0830e0e1c0c4d2508394561c444d65071856618fc8385081a0de07423bac81b0ee941fe02a8053093a058a3aec49d0eb941f602a824f0cfa0b824f7c8b70e0622ba0b5c0b1015e27bc0b588e4a0f71e8c415c82d105541e631986c8940f27ec37b8a06a0ef05d446650758e7620c213ac24d04e9202602a824f101141ce33986c6a0e3074432b906f8eea206c417506d849a0adc138506b8cae096c501c7811051059e0b38a030e0e266a0b3c7050e2626b20b1c163052a059a834c6090d8905ae1b3816aa0cf39040888e6ca0cb18dc36450638c6e19cc36450618e7a1e9a82fcee30206372282ec4df0a2120261aa82d882d7015402980c102d51f663ec881b1011416e323862d20b20a1c330481d8c8e18c415e86608e7f1cfc40e85f68eb71e043ad505989be14ea82bc7a10f0320f43c050558cfa1b9a3c5c73f0f160a023b9c82d0ee5200e4228802a0a718ac330481990362062828c32d0285413e306829ea09b19cc309504b8c7609ca80ac673202a1b12824c9a90e2a27fa3aec0c5053d1cee39d875c82d7128c0b54fed849e3fb2823c24f0c9219f43094913922606540c889629227249c0cb891284df09341374273849a09ca822ca33146e1bd44d44fed8cfa3fb2821c70d1465410640188450edd40fe42287d4a07b19cc372503b8312071a81cc45101ed1b3e12782db0c060a7a136c24d04d91b2e36785fb0d9540de127867905bd2b9615782a915c940d6323862d204d408612782d8a0070a04801879e8a37191c81045158c960704272853881b714542fe851a81ab036c14480d497372dcc5cd8711173940ce31c8510a0631c9c1ad86e6a05f0ddc1b8829e8f5f20943d7477d8582199a112c22505021df4416878e872b0dec1ca502d8c8e108e1628666883b10742ff8422a05717ec305841aa0530b0c05c80d88a7b06fc29e5027858a1992812c09f083d408e1638666a0430b1c332501f8c5a197a3bcc8350ef140762778596a0370adc1bc50198e8e405e40887e6a02b0844364501384460192808c57f0785403e2298612a01b3fec0f8477b906e1dea7fdcffb0ef5402e22b83c2a01318ac331442b885617dc3eb9007907a207a3d9c8350f654016140877f200721143c550018ef220d43a14ff386ce19cc7f9474d906a1d327ffc8350ebd3ff63b08ffb906e1d3a7fcc4f10b2d3fde23286210d3d1fde3fc87f69feb0fe42154ff38c92127438f86e69fe30f8c2e64fef8c9606fc14f4fed86c20b827f5c3610cfa0b727f4c3e700d93f9e0cd80149fcb0afc06c4ba58c92170c582c1c30a7d2c0e5828ba50aa22c0a582c5430a8e2c127f1c54309ba13ea7f0c05b02893f7e05c84349727190c3228b929fbb00dc1cb4fdb85460b941b64fd989ba149a328c63f0ca1294615182ad14a1) (ReplayFast.packedGroup 6 0xef424151dd8ca6476e83d836ca3b3132c89051d7826e01728eac45723a704a485950a98db6136c854512187c644828d0c77b0af208043dd843d234203ea070c77b0e8a15e410087bb00b203840f951d18c8e15b28e7c4c102920f2c8e583eca39b1d5c3e651cba2361f0a8e4c4c107d9471e35b8480a38b1ffc07e445988b210128e1c7b70f8d470622287baa37f132c24251bd8576035a8ddc45702d146e62bf85ca9fd705647f5406b876601ac85951a78c76469a8dbc083053d46d61d780eaa3670b6c33f83c2a36319e487c4225869608928a4c3cf229146be26f8612a35b1e4c41951ab8af21e428d4c3d100c5469e0d3826ea34b15e43dd51a38af207c28d0c2cb03e5459607d916501ed467e1548652a33b088c88a519b86be03ea8ccc7f10d391d4e0a784b70ea5465e8b687570fd546568708ffb2229464e0a48062831b0704272818ca32310f43c8518f818210e21e9c3d30f211e3615d8270885310a43c6415f882e45520aec15d02be0a7a8c6c147095d462e0969189810a03ea8c3c3c301f619fc16d5185889612028c1c42d0809067e0cf8014a303052c22380e6806300c4019829ea1770f3c85d4fa982ae3ea28bfc7d10bed41060db9041104945f67c680fca2f711140a480e70ebf1d7c0c05179888a052488c80e6a2ef00140d651758f161dbc0e851739f1e402a800c579040207cc8008058a2bb12bc25386db09b51dae1bd915c8ea745b40c0876b0ea53f660968fd8a2e3033c14f516f80720a7a8b6c3d522d90ea61d48062a2db053c031516b86be0b6a8b4c6bd0832121a8b3c57f20170154805516586be1ffa8b1c0a5015202dc8b0c2bb01b128de1ef8a36a2bf086402e515d8afe113a8adc631228945661ea815100cd455e051863d014945562c185810c25454e05180a522a318f4137514f835206ac2878270a29b0e2410f851d0b91452e0fc90e18af643828a4c57b0f75451e2bf906aa26f0f5489b5145857a198a8a1c0870809450600781aaa27f0e2485691148b3b16741e1513d88b2184a868c6bd0d5611348688612a2770d743ff51398afe08342d2513782a2018a89ac6b10c2544ce35b85a2a2631d3c897c74500b144b61b0867d0dd5426e284909aa2571c74364501387ae404a3b1c3b50b490ebe3b183aea25315fc2d2512788620312892c50b0b49448e31a86c8a2431b6c252511f8d020b7288ec0bb017e005288dc74d00c544663b1875300c5402e1f1900a900b00bc00a4529831614a23fec7fd1009438611181f0871710941c550db8312005286bc44501d1432e1d68470a17714841c450b3810a03da835c3df219540961ef83928a53141429484e69feb1e9c34f4fdb87c200d40364fd9810a02927cdc04907253e3633e836105b528de296839490a302dc06c483d878a0fba41dc61d20d520de2c390da906b0f8c871482da17628da412c6432165208e31e90249043190c7ec45278c86149a40fc6451fe9195631f86548cb318fc32c46538c7e194a32bc63f0cad1b5632086d48da71904369425b8492096a12fc24904bd206e1a18fda8fff093c87047f99f1a0f147cd47a987c6435a3bbc7a90eed1f7641687dc8f1f20b43c7479d905a1ffa3b2c79d0ec91d5e3ce87568f7720dc3dd44498ff211223edc7f90fb51f463fc87d09003206c40047fd907a207a3dec83d0f791fc641e883a8fdb20f43fe47e18fe221423cdc7f10f351ede41287b68f2320d43c847df906a1fb22fbc8230bed1f7641085f688931f8422447bf8fbe11223dec7dd08910ebe3df83ae8f771ef41d747918f760eba140c79105011e3e3c78280a22f01540298162a22b0f4403248d78c8e235a822c3512089428632590a0a07b192481e5097858a425a82dc55720b541663259058a0631924818503980aa40e2572c2b315c9408e3239022a03f191c80f477d8c8e1df2813c647204d14f6325853c81f3015407c40f580aa03d207dc05501f503f602a80fc872f0dec1cb439186f60e427f4c0531fd101b6029806c9fbb0dec7ee4a51855e2942170c24f05c10b7e12782de8dd7192437546e58c921b9207bc05501ed10161be840480bb014402e46658c8e1992330c6470cc1197e323865e8dd319243744271849a09c229dc64b0a752c163258b048a7f192c29f45378c9614da29cc64b0a710e4e1bd839289cf0dfc273418d84a206327efc64d1fbd10ce32684328877193421d44358c9a10d221cc64d087123a61a388e8a06b159481a4b938c7e2e4a889c535038d113e1ef83c2889b113c2264227844e40ea409c7f1102544461f3822d0b91443e015802d053d410682081caa21b18cc36350078d3211c23c6c2810bee401c3c6510b83c60a7a884c6330d993ea60a9829e889b11343094f8d9f1a0f341e78fa88f270a043d487928ec320dc3b04ed3823e04147695107801e029a882c39f0add440e8808d61020e362a880c103023a3ae23a2c8370e8943461be83c29e733cc43478f389fd701548684811849e3faa3f3c99d13661be44d547b18fce20443d8467b8cf61b9a87fc6990b310b76127835f05b943f608d8105023e35a287dc4c308e143e612782dc9c671a4434c8e32a1ef184c7c7837f0785201e4168806903f207c2fb50f5825243ce04280a8a1e302dc1b18160a1df00140d550ed89d2165a875c7e50f89203640688370f89)) (q (ReplayFast.packedGroup 6 0xf4454a4add87920fba56bc50b043244a255fc74d0f6645340324abd835606c40c582670c252abe2bc82cf23692a7e222810701cd2a7608f84b7152f10fc8034a958f661d341c38063084a486a549d1e710412a2e34285949513142c2d54a8788ae10b4046840494f71ae42d54a798896132c8e34a6da0320162534c0b3103d105623286210829299e1548654949f00dc8b740b5816a1af452780191a2e01e400f8d9c949f009c05a4a4b8092035239ec079073d02d635e80b50e7a3a4409b8dc08e7b1af42ffc0231ed911de1678edc84af072c101d06f0cad061603c8cb8816b02d491a86370d7a18d435986c108be11dc241844b08a2080c0c282571e9a3af425e873d0206363c03c801d19d9095e31b862b0bf6095c2ff8a4b149e299c5a28243240e2c341798b3894cf1c445a74a4f8bf60bec1778305149e2d5c87c8b67052a0a1452ac04901b1293e1219207162d292e5a882fb060a2dc41218b308bff18dc31585fb0bfe292c5278b470e2a2d4a527c243240e2c3c1798b3c94970bec17783051496090c9038b1a94972d6c88f817115b917fe31b85fb0e261be438785ff05de292c5ba905516b1292e7a7920706b62d8a2ffc5ff1e9e0d6c5aa45ff969247dc1b3817115ad095e31b862b0e7a095c545870f1511095e31a86330c56095c2ff87150e262b0a2ffc62b0c6617fc2fd861514962a7c121920714f60bb45494a4b85521c3c12f8fdd0aa62a741228a6684af095c2ffcabf0e1e2af212bc2570c2a17fc0cb84f30332293c7ef8a4a949f29ec1208a6894971c4c387865710521f3c55787d3152e090c53a47d387f2104239ec6370c6a18cc31586150bfe2adc5598aa9150a0aa47ef8aad07f210443e987cf0e7a20a412f84f32411061679a8f7f1d9206141b584bd02962a6452e8a4986b23d3a521c1911e01290616d80fa947f1f241f642039cde0dac22584511d36393c25e810502962a6452e835902ca0a241bc40b5a46a18dc35e86350c661b0423e80b5147e080c23bc0ab1d21080e0138202871b48e423b80931481080e0558f35071a0dac91c8243048a01e40d88d9d1e0209641018a6c947f18d431b80b5246a1af431986c10c5628fa520c091168511de23b8a44889f0dec2274a3f88fa02ac5278e9114aa292c7a18a43055229241b58259148a08f41228a41147e154c0da920920de072a52ac0cb1a2d293e055838d004e3a4223bca4f012e29521c6cf35022e39f20c2c11b020a367487a8ec8816b18ac36086b30c661af431b923508fa11dc342863514f2031c25880b507ea13641cf83a707ba2a545438185071a15b20c2cfa307ba1a140c285db0ada14b47e0418587e61f2c3e687e10eda1c6c0c286d123192a1e1b58f4287c300d41f08392816b02d431586c10c661af491a8b4106d62a1a5a0c6c10d661854342862b0c6618d435e8637246a11f453c84ad1e9e02d406a808f16d22db47678b4115d20acc0cb825f1fbb1e0441492089e9f0afc1bc4a9b817210da256c295050a036205ac6850d8218cc31a86bd0c6e48d423e8a7901aa12b405a80a8952b158425690291fb92a1e2b98aed1e9d29e653c8a870236041408b80791ab643cc6b74a87950e01e46c74a87822a040c73790f31d7929e60248047018e12c47a1836b030e1da43cc8a61152a2a1c54d824314f206449224a95a48649141218a94a48b01740d88d7f00463c02921c195032e0c32872d0e501f5427615f909d06f14906501825ea2d703ec8b580f6a47f029c91ec00f035946b61a191aca4770f441c35239948a2a0c04a8a96a46f0f2c1f652358d7a1acc7e14b8b8d861b042884b378c361952590c4790c6a1b12374c49d06ce1ba258ec13b00b92c260c483b9077e00b400a4a7185fe0c141798b3694df29bc5798a6d05ca29c2579ca6f05d20bbc5844aef97162bcc2a48aee962708348fc4b07840207f47a74ad982a20b3c56c4a6f94de2c1c17d8b12962348d45908b1105ca2c7291ad23516260bc4584523585d60bf45834ecf96da2da42a98ae89afb027c6be4e1d9c3a0544767523387960192918c7c307dd48be27b84f11b3542c67ff90b0a45b1d143e283eea45702f400a52298a660e5a6bec63d04e517ce6be84f71ba50d46422864106a248342f9878aa44f0f2c033522587960fba8cfc61d233d488e3ca8838971715542a58b8aa443192c32485c4a43f15743325159a2b246de7fe90b0970f156482c4b858156029412691b695db2bb45c38b850aa62e325c3c5510aaa2e1a576caf115e6153c576521d8aee0f243c8511ba2361d0a90dc147094d406680c846ea433111423847b1887e0f1c3dd44738f6211ca90bc7c307d907ce2bc81f28eb7097c3ad80cca42b17ec33152138ad2409a908c673092e40c233bc45701f119d633a86770785483e16380d8a41b0d443694a37873200bc51b520b8ce61c7c36252098c3a195a903c35521f148161928378a40719ac36952018bf2181c20f51ff8666410a8edc61b0df6476c32a42dd81da0b728fec3cb07de47ee8e68064a3f315fc2d351f78ce61b9a8fac44b07c60f0a8f9c3c90bb20fba7f8c6db1fe147c685d85d923df470c41e51ed841601728f5c4bf0bb60faa8f4c5750d0a169a8f3c1b903e147963ba8784a337466c85947ed83961fb427d51e3877a16928f0c21f22291fb63f68770a3bf) (ReplayFast.packedGroup 6 0xc9c44988971e6a11de02a805302c6122c156834306da05f43cf88a5108a41fc51588ba867b04f487c8f35075204f413483bf00aa0edc0048053028e058c430888908ee099405284071fba1114432833d05961e241af80e902c23ffc3f1846f018212c4252486584ca20b40fc83751e3911de09e814710c22224416801f08ed21861d481f5003e21847468a9f215e2dd2430c1f504d204f44298323112e00841d4800904ca0294789840702fa111453643a9827a20b487c805500a60ea40a4888102c61e6c0118f708f370efc35d91be88ef08047498eab1d210ea601192431e5d04f6416805508ee008c0108ec1075209a4197805500a2050c8e3821d1de63c7435b8243059e04f4399878920fe21821d4c05508ee0cbc0118ec11e5e0b3c10690011ed901861e0805500c601841d483d507ae087c7708ed9106a3b7a3a4c149122e289c4604477905a09a412a805500a2014c23b88650666050c46f885b12461d247a289ef02ea1c84460907702c51d2602a80510286237c34280590e921e6c0be830c9d6f01541678ee091bf07f47a286b704023d0a432c477027a0c9446f89ef04d20f042d38865217220b402a805303f2080478c8fc304ce1ce439a86650db61b7c0ef8161048e28ce14c823093df09a442d892302fa246a09ec3bf00aa014409e81430142120246fc269064a48e223bd0f904d20f0402a89ef0b4e11dc17183250632237c519911704023b747db886103da4562519c201105a01540288fc303f2132c78c8265027d28ae33886d491bf20b4134805500a6216c49a891b122e0ab41a1866f11be23040b1907f091624e436a8a07909a41841b648df923609a40b9885a88ef0f044f785a7105a43e402a80510286281c15b901911be11dc46081491dc2132c472c14f1db111de519814908ed237e02a805302c60d64265837888ef237c47288c90b2211da503c05500a2050c1e089ef0b4e09a40298a070996445c5158a331c4e233446f88e5060216447a14a3380aa07f475b4a2b90b623040b9891a940f20b402a8f451dc23f0c167900093df015402889ee905b015402886ed22b620b492489a9211e27be199924e905b1bb48ad82b7105a0c9419389ef116520b6376837906b620b4503909320a228cc51586f71475424e84f88ae940f281c849525184861bb48ad805500a249244d48331211e493e23e8142a49b0ae431d81a504e5492e44b88af0e22456c45952498dda456c4fd52478c62481a922c35906f1490e1678893144e3cd291cd11710c921864b8886102e6232291ac2bd04e1481e15e866488ef015423b8f42a3cf04fc22f869ea38f0af4318826ea31b0f4455f516f88f202928a6c32f0632245a87cc05321e543d610685a6a1e7008c707508fa11e22ca872c63d014241b2814c103023a3b5a80cc30f1011391e08181151c8d3aae1e08e2d8d72169a4eec773039509a602a805100a638b41348d3b020637c2134ce2d13ba0154134810302363adc13280211d5509a6716826913ba026c04f83bf00aa01446d78d67079604140838d891b76099424184871af212c434286c30d7637046e285e103f615e41f69007901a1662716c26913ba026c02880530102012444d489f908a1dba446c88d078201541db80531be2088c2e58ede84d30aec13480b700fe0362134c9dd0136027c1df805100a6401c1348d3b0292220408281071b1236ec13284871af21b0c1988dc103f62302134d007113e277404d82bb00a6040c79a88811c4e13242668e251c5a406445b86931c0a09a413286631bfa22cc0fc8707205140664ee809b00a6429444982cf1c0a099419890191bf940a64448323112d227e4ee809b013e227a80cc1f91111227e1df848300a2014c44f8d3b1b7605240838880913f0efc24183b700a6040c79a88a5110238940bb84c3113e389c44b90191c59401e4ee809b013e0efc02a8051076e359c80384831dae04744528881096e05dc261889f1db2225c77090198e4212aa803c05300aa37c40288d6713ba026c8038eb703fa046c4408889029e3b642668ee104860dac44b500780aa01446b389dd0136401c76b811d07ea226a803c05500a2359c4ee82651d5607e40298df10136027c1df84c9090e3b64198814f11813f760fc8f129e9b0d748104f3582063b3e0a488809c4f05240a58e269c9f01fc06a49dd80a201547278d671aa6277415d83c101ae02dc0808149110204f4199832f11ca230446f85a70b22370275ec2111cdf1b0c2d34e4f803e363e0118e7493bb01440298de3003e34ea44fc89f08ce11a44ee489f913e119445b4ced86f60df454d47f38e3a40223abc7570fe52dd608e805896db09840f081a896d304ec10a4b63826201725adc6c10c252d66242848307861b04357841721bd2d5e3098f8f06fe47d25aac4c107e1055e0ab8085230d085610a805c8b830aec13640658b8201925a9d0eb08e12d461dd8014969f05340314b498c62410a5a3cd9d03fa3cd23dcd157083602923aac7b90eae46722e0c755102617021cac02f07292d160cb8f009687137c29b47678292060c3b3874d00c12d0613281a8967b04ac7f54b3983ae06240d44b318106033c05340e78222039a58dc50f0a0e184a58bc4b30f270f1c1f843d9874e0f641d1434d84960d343c94b0f879217541f84b0d80aa116c16b90e4952b))) (q (q (ReplayFast.packedGroup 6 0x236c438866785460b9c1a1805500a6445c85c848b10fa214405b8949007a011c06b81611206023c1b3881b036a199c50d433da0fe445c19e8a1a90b7283c48b80511176246c3d1877310b608740c78365048208dc4818949055606d449a81cb14261504923485b922e216c45d891b0f461e0c41587731272285c33787a10fe21bb412082371206252415581b5127e284c39189f51fee274c31789710a82481c4b1862312a525c63b981cb003607424a9c05500a21a7c22f846911520cbc4b1825d011e04fa49fc6170aaa194a49cc6ed0e3a284c15789350662258c8cf85550482240a49ac051043a063c1208237120625242aa8923836a072a48dc3430dda24b242dc3430dda286c42d884d20c2246c45482e91259246e1a186ed124627d448d8a1705d624b2498c62304b924b6120836d0556240a48dc33508fa246a491c369122e01442588735066a0874030836490b7216c11b8948922f01541e085a30d7240dc4bf86b7122e267c48dc05500a2050c45482e92205245e1e082430b4923ce3d3869c91bf015481082df050a17ec33248cd8c3a096a464c2b7118b18dc13748c18e560b0480448bb85ca01844b14851a172214245bc47d09b5224e0f68926911b25fc171896300aa014450b833b0c4619bc8f346678f461e7c3c18773108a09740e88a2b0c3a150437686671425222669881491abd21f602a805321e121de30e8a6690db002c432c1dd0355218623e86ca90b716dc37f86712419215e02a8f4c905b19ac36a479b86ba0b823c7c35d0b951d260058477a2b640b40d643a98c5640521b2c00b035e09040d6431980463dba134c055063e40da0b5c8450da504f60fd8d7880cb15742e2406180a2018402a8d6702d60b3c09e806504d237148ad831906ca1e2485289b086cb245c4b8898913fe1bec3898637132225ec23e90148633014403080551ace05ac167806520320d92134c05100c201546b3816b059e0b8c03280531a761d240b582e300a2018402a8d67059e014c69d814904d208dc49f8a27118909a6028806100aa359c0b582cf00a634ec1e083b7043e088c6e185cb0f121b6c88b88c882d709a4032813d00a201846c4832f10b60c9448d82ad229a0d0c02a8d6700a634ec0a4817d1182248c0b1907f091624e418c83a8827b0194028805500c2359c0298d3b04d204f4444885302d636241918317112e224c1568343029205f444088a502c641fc928848b11760ea65038a2a82d70b8c1678893144e3b3a09ec06500a201540308d67027a42940b583271b120b3c1b2c243122d05ae0b5813d00a201540308d67020a019402880611b120cc4491817b12350cf62458a2a82d704f4032806104d201440b5833d1b120cc442d817912350cf609e805100aa01846b382690012042c0898d5322de36ea18cc6ed22b6428a0b5c13d00a201540308d6704d2002419390891b12029408984791b7504f609e805100aa01846b3816b1b8a04146c4831900a201540308d6700a634ec1348107029236ec3cd9117119a05e442b431980a2018402a8d671b8a04146c4806504d240643978323126a216c4988917056a185c33781070caa1a7c3f8882882d70194028805500c2359c376915b135240640b583231b120b3c4c289890e0626320b5c935125a24c209ec05100aa01846b383bf090a041c6dd406580c2014419e813d1aa601546b380651b8a456c0b5908906660404847416b80ca456c03080511b8a0ea46e0833d027a354c02a8d6713520c94080882c80cb0184028813d1aa601546b3810108ee0cf40288061075237041ba86ed0af20b8c02a8d6700a634ec134882d063205ac43b89a5130a0ab41a181ed06da1e7c42291591b7a28ac51786db1b860f5c032416b867a014403083a91b8211dc416831906ea1bb417180551ace014c69d8bd517b209a42c889ad10fa2634156834303da0db44a987a30f3e21148ac8dbd145628ec36d836502d608c40d9878e905b22bc2c888b688ef0cf4028806106ea1bb417180551ace04f46a980531a7609a485283330d7636ec0868893112e214c1a181ed055a0db43cf884522b228ac45d871f02fa22921d4c33d03ea3aac8ad806100a2371419e813d1aa607d402a8d670782169c84483330d86423c0868dba867b04f40fa805100aa01846b383c11b1207dc0ff82cf1af237048928dbf0b4e169431b90a5249a481c1d48984827b0144030833d1b8204f40fa83c10b4e11dc6c48eab06660c9c9258dc488ef0f040fa805100c20cf46e085a7214a18dc2d280551ace07dc1678d79130a44940d28dbf240e0ea6479855513110cf60ff81fb1af209946c4413d83ea014402a80611ace0f0408381051b7636241328d7903f639bc6e0406180c2040c02a80231d81039e0fc82011e3101861348055105a04f442980e71dc201840b98175112e2294393823d1119018602a882d01ce3b8409e888100c207d423b82011d563b72030c82d21f201643a1874d1ffe0182073c13d07520cf44308865028e289c44980e7059e3cfa073c44501ce42bc02c4865827a3cd487c4861867a04f487c8f3508ef07d409e83c1144e11dc45b90850402169c7a14477905a04f4513889310c209a44298865112e0b9c23b486580aa014c0b183bf076e21b439687210949218675b8f44867b09a409e8853105a43e4171833d214a) (ReplayFast.packedGroup 6 0x3f76325839687cb0f94116857f21c53f5e6578cc7124e34427a6c4470f210f4e21f857b07a503a6223814b01d13cd6126824f067d3c9e129824f01f53c7605d80b701453bce25d84c51f913b7e31c841e9db30214095826501513b3e22d913c8f2712ec3c94eb7877a16a20abc053131a04b40ab4eab802606a2752c26103613a4e04280fc876b0ed42d44e0b8c7609ba6ffc64d01820a7a6c1c6b923ed35f632591d0962f0adc9224af38a5a44423dcc6330a2d16ee13281b087570eac2dd40bd817a1ee23adc2a70eb52a5e15791da94e3041c8bc4a6d820e45ea3d2c61f0f49299e5388af2947f0f148e44a3b879247aa4ddc20d1375233615488cc8e93407c3a4493f8e0624fa517c2b7240928ae01b9126944f0834892483b849220ea428c54310a1286e1e88388942f0d3c5154a1387be48a2507c62f243d282e1549208940f02e490748258a8e2092501c32521c9232619388c893ff1ca446b49f5857635f22c2c63723fd14a62c2852893df18b484b49e5876a169a4e9c37b078526ee0f4850b036244e40d58189031616ac35b89bb000a26b24ddc3990a7e456c2b649ad935a013a4d8c0b702d126b646b8572935311842ca49a58b6e12522ddc43f096616c42dd8b171083210424a47b9817210bc3dc499f8c7614424c8d0490b89263609690d29313133c1fb4985878a0e224bfc4510266121a4bdc2c70cc51d2e5aa874b16e925c61ee83c292c7026400a4953878e12cc1f648e9878e23a24a4d15b0ae524e621f8470926b0f0c496c37d21bd249e080918092370f242ea83ee922f10fc1e68790922717242e383670b0e1274373446f88de0f1c80b8a3e92070f2c8e591c881e703cc88f48e989760fb246fc3cb2391236e2ef883c8b9b0c7c89d45c78b9a0ed42e348cd919a280c8cf48bb859e15ec8da48a9896648743f18a96913f021407a403986f600e486d48938c3e19bc2c6869c911b01540288889a1fa440a438c63d013e1e32428c1b90b6a20823d2c3010b261a723c4c6190aa6199e159865286cb0ad459b433d8566155432c42698782014400583b7067a09a4493836514261e9448182450476267c50785a512921c440f6885112fe199c3c481af1436172c85285b7142e16447eb485183f207ec6ed47a584d21e9403089128f4b1e94134800b039206ac493833d0782169433347a584d20f042d28a0f06ca284c159833d0e221c0c2aa870f0dee267c50b89f5143648447f9835b0ce647dc4f288db1642122c059909113a50d961348927067a0f04005915b035e283c2d28365142e23043159009133e0b1448189130cce1bfc38a8a1b13ea1e24339920b0d8e11f419b466780a23ca41008d8286cb0f0413485a5141e249c19e83b70b220d943338903048a08ec2af899f1292282c2e4870b0b6a3f5a333c3650a8209a44938a0f0b220cf48ad89630c460c1c1e085a5001606bc152891304b63ca43c2870b0eea267c0e5823d036a25221b2c269124e283c2c883c10b4a002c19e915b035e40b43be8903133e244c3858f2884d3090c4cf8365142e09a44bf88bb0486267c11b8949068a090448182ab141e0cf4428866714261554388836d0f4a1e8c2c487731269199e4288365142e090c4cf824112060aac507823712920cf4028800b0c56456c32f81ad0a8208742c487a50dfe199c50d47a5868a014c1b68e0b0f4a088c42bc8190bc921461b28a170486267c11b8949068a283c1208903067a0f041db800906620cd44b188a9109a284c46b866710e2028c50d85cb01221bfc2db8ea4909b0aac2aa861d0e224772333c33d07820edc31590090cbe0a1481e85c90aba26ea1b2c243133e08dc4a483450482240c1558a0f067a0f0402886850e16168c333836d0f461e7c3d08783105621143f8893f208a284c50d915b0f12258c1b28623043a0974047888c8ccf0f0434285a30486267c12089030556283c11b8949067a0b8c17582fd12fe258c3c4915b1436284c822889f12690cf602886ed122e0cf44bf87891436199c1348a170482090c11b8903133e25245078733055606d41a49045108e21343b99061125a0b8c10e88df031e15040e54667867a25fc3338809133e249c42b894900aa40dc50b8301144e23a43c48a1b0dda21444b182a306da283c3cf88452089214619e897f00aa199c16f85fb20420a144048927001621440d5826e8ccf249c19e897f0f12286c376805305c60dd44cf83490cce429450b885112060aac1b6879f108a480c2d6888906ba283c11885b30386282a444c66706ea249c428824690b7117c2694851867a25fc8528a170f12286c48b83c100a20edc11d8a0f0b961ccc4a485910c62481c2db8dd903be07e47934667867a25fc3c48a1b06ea267c1a482e30dda258c151836d0f461e7c3c188450cce08ec5078949208a16dc50b920d06421aec2f588a9211a0972333c99f0f12286c1a486ed12c60a8c1b687a30f060154481891304b6188c50b867905c20d74123433d867a267c121833d133e224c11e8948867b216c03088510cce21c44b182a3124e0b9c1a186ed02e6236c503833c8ccf002c42d8061035e258c49389170dda199c46d891b1112244c481823b03da2522444c05500a2014c444491b80aa014c0fc82011d5e05246ff485190a227d243ec62f24252146030896310b6249c376817702fa)) (q (ReplayFast.packedGroup 6 0xa34148824f04a603d48dd8f2696eb2ec45d58b75003e2f5a5d4c20d25912dd61278b75175242346094ba9849e094c5e08be717ee0f2c02a92bf08a203fc09980fd17f6051c0fe80590e861d348d480671802088c3b58c0c96eb2ebc5e38bdd17522fa45fa8bbb00aa09445f883c523921f143a28b7503ea07e49648bea97bb315c1e588df0f861d3461f8062978f093c96283cb00462f1c5e08bdd11be1f0c3a6916d00c62f840a38e92a58b008c5dd4baf87d22eb601e808097572ec41098079175e00745d492c5176a009c46f8bab0f8a1d8402e8a9f02522eb2962d1d7004e2eaa5f6c2cf159d2ebe03c821317da2ebc61f89031876475c00c8bfc987f093c12981470292053c60792c5187d4b260ee9266976301c403a92c917613cd63618f34a597008c5eb52c9802e2f5a963c22d07ce15fc2e4480582624afa128c37b04a2094c402499b85460b944cd881aa58b115c07e52c381b2028a960c21b00b94afe2288f26a57b029415d80a8a57708243618a88a573077c106850b151206c42b986bd24694ade143829306f14ac63a292b0a56b00746ca50fd810a0b5c87e5287823e4a1a959c7390e6a197436f829ea563080402c52af898212ec6e352ad8c76184a955c1191b2d4aa66d792a380463d62882c07122094a56349836b0e35438e27490e2a20b4a8c88280232529441695192909687142c2c081ab031214fc882453d8a7a2d0c28a81aaa54701c495152a7810a050a952c01b1af14a8e00e928ea543040c761529d8412077c132929ca53f10948a1529d8152003c5a0527383be49ca914c1ff0baa130434c922907d54a6e0148cdaa53342241235297a3e236fa94ac07519e94a4e0118d78a09f052c4938447209d4a4603a8c7aa51f005c6ca528d810a43f2945c445020e43ea944c2b303954a1e34c8474a50b0f4c3f1893887e313141f8521383f608046b95153922a065c4944439817210e2833c1fd03f23bc2605cc0b1a9e00946b94c0b8042007c72b480d901a484a604cc0b18120a7a3dcc37f0776169c3dc85a4a09f1d843f784949deb01e46bc4ef3820a363275cc1091d7124d605b91528b3f1aac35e859f12693926833810f024e39225adc1971e2d1abe3578b5a9c0f13047794b8d8c06413a5c4c2011de92bc608e811b1c0d2bbe5778b8d171215345785283a37603ea77ac1fd1de94a062068fb0a4ff076c0ea829e953f052454f4f49823604747a4527d878a0fb24e9c28724f90f661ec89d3074549f61428230a4f7084453d5279877a121a71cc3c91c7149de0fc8f1ea4eb0e641c952738a16490a938c6a50c253bd60fc8ef49e4b07e479246078c0e106a56ec5db15b949be0a791a8a4cb1d3493242c7858e035a5abc51d16ad49b61ad85ca957f0f441f18abea4c308a493051dd84a64772935c12b216549a632586470ae1499e1268251035149964c681472351498e23d841ca4c308ac14f525fa22a16d450d47d987a2286c91d919d169e45b43ec43db87b6172a8e5d0090cc618bc2434227849a472a01ac03503aa14d4113525d84ca490c5a0800f031640cc054525b841204cc8a09038a4b308240d8824724af0dd48ad452f8cba0572019c0330a5d4956394915a90270dd412342578566095a2dfc5bf10261f2c48d525387aa1e42928c209048d493e31d878ca49b293c2188396a49719242e3446d887e11b2924c4f709de3c5a8c0c265230132c60138cb0a30346045a0430d86d20c32921c2090b7548a63e290570aed487e27b8f16a43b191c324873688c7118c2ca4e859f3e103474245778aee17542cc52138aee17542cb52119d9e03f2907c7ff1f1a1cd2904d1ff0c6615ca903c50d0c6e06c2902c22b0dba171a8ffc5730ae2137c28c50fb8d1e43ea849c265212546162649184927312dc49c51eb859642327f4c4571fd13fae0968fea9f7b3ef42798f18a3cf0d5418a87fe9e9b0f347a651dd849a029a8edc6330a31474642186d28b7f0f242df45c38b8612928e5c2b7053d038607087c487e713141f951bf8b8615b22dfc5770b7d02ae13180aaa36b10dc257518ba34a462a254c64d0c9212a28c5c7c512a505fe0a5817f124d462631c841aa303003c051517f8aee0f3c3c8440b8816102421545f783fe07ca224c4490bed45ee21f91a4a2f315e40ff90da96af087c2e34a938d4e1acc5ab47d9903e1f64549516f8cfe0b7a074c105059e03a23fec3fd0ff91f4e1fc917f0fa545663708682a29b02bc3ad50f182524622068c0d121e1449e19781ac915310fc45451258db6132c39b511f85fa233288bd06f0ca5442e1268251035907860f081d7053d440e20c8612a20300a46bc50fd825603ea87cc0b7053d43c613180a2a1cb033c04180c483e315e40fd81f0a18312ec86050e3880e0e0284fc1e1213d437e00781a8a1b71a442cc50d3816e022481c50b98fc62a72857c44516aa48743e150a583b2442a851c08901f914be297903aa13f098c0d443af888e0ebc4934aaf820a2aba84bc08502520292849c0850256028a749c4571d25423e13280d683e70b3c0f94af38afe2bca0abc45102ad4236228918aa10b0454081811d1c9141fe1268251035d41de0ed82630361414602b90fd220141260a28e93028540f6222811108e13fa60ac8fe9000603f280cc3bd0b4d3ffe222843f19993fde62b840d1805) (ReplayFast.packedGroup 6 0x180c078910f21d103c611e880905760d5416d8b8d155a116c81080f10bf609c401c81b3049a180c93f867f0c123e343ff80f30d9e21c44b181c70762121c2e58bb1057647b41d8824d24fe21c42e58537227e090c06c803d15622f2c7a586171e7e41c447e4f3f88d636ec08d8f3e9e97276c51c89331452254423585b706163d2a89fd27f0aae449e12181aa9797277c4868a350c3641c2558c887114222e445a862120e12ab65e4904294fb081c34c8a7c88b72f2c1aa845b2166408222dc3b30772116a52fc35505b5296e52d8a5f155a124c55d4a5f8922123c5584a5b94ba296c2468a5ea17b39b46734bcb85760d541388bc98bf60b6a5d8c5410a6d29d653b8a7d08ca29d2367c1890d9d2cbe0cf8e0a837b008c79741bb837a06ea4d2c83d124f470c91d47ef829e10fc1e584c10e9e1f143f78067134a2d52406c80d12351e463a6879100c610f490d48e5a1761764597444987a2249a1fdc65f203e18ac2d142b98afe04c42288213217a45942d340e19e7a0ae42ef83fb1b0a005c67180751c0648943e280e11762007c0428e6887f73cf415c80231b0e007463a80750af22f2c5e484ef078a177c69983ef11ca3cd43e287c301ba415c3d691a50f6616541c0846107f6286c310866d0a3e11226c3cf2d0046361a15ccf33004636320d0c1a1057106ee0dd8014a23f11e420e50118c32153c3294e2780a60f9c80848e59a6635846c383cb02920fbc8e691a881c3008c7018eb50796038491246df8dbe0d8c255467b9c4e23946f840bba0aa0d9c0b181690cf602ec07d511b8582472a885c47d065a1b2a87ec61d233e43968cc8828a197432c8aa86b10a1216aa865c5a50b4e14242819270a18713dc2788f7483e71dec0f950b986f60e8a834c2cf1d8d3ff677882cf1d4d3ef68618f6a893312648c74a838fca415c5414b9f8bf6182428c460f8c1e17f420d4b01816e12740b24aff8a962bfa57ec14f02923ba257dcafb173e2bf42a28b00973f154c2a68b9e95f715542a4854f15f53eee2af90a08bd316cc36985e9103320644244fa58b6a17a440b88071056149c2f686528fd704d4960445ba0420b6c042845b187d03ae07587ea9f43115c8e990f102b62b1c8d94f9989822d4e5a988de9ae346a48e6927c966b10fc8bf90b8965f470c9124b2d901a2c3a56cc3bd2319224e56c8f448f4f1c2c175836d0f4e224a56ac66f0d3a488c16849e58aa6065c4f242b985722312350c6a10bd61a8a569c61d2132467a568cad1165a2b4c2498b3495a32cbc568848d15a92cbe2478491165d2cfe173830105f22cfa5c4cf43171207ec6b84f3591d247348b64e6d803a3cba3c9d16d239a1e4a70ed21f1e651d7e08e81151cd907660a5875e806707640194d598bbe47f2273c50709cd315e042919a8c0f18a4303402b80564392544c20d151124fe159893e98ab201462a4b5982722d6261fc055230d2af68858abc8ea7032c3a94c3b810a466c0f04c2f8dae1712614c6db07c6249e2e585c5043e147489f475f924e12ec08080cb0ebd0f5e1eb8a70953f2a7c3e244e7831614cc2734c1584321692609c5c5132219ea606d02b224530268ad80a2980f42b491d4c01a24e06aa5fcce1d1f312fde31990690a312fd69248fbc97e736541008f6c952f0d2454b45f38be613bc2798d7e8ea704643a94bf188b643f25f5c21300b925c622b805506f625c25f4c21b16392a7e3b08a9e8f6b1d3c3da87c524be48925f3cffd01c92e762298455077a0f8c36d91f90b4a171435891ae96ef086c5b9c6b923f12b1e097821489cb0704272853a951b05248d44a83a196166a540c555233d2906160862d0e5e198a4f2c707223d073e12d91e5039d181e153809504bd17e64f285ca83c3107404280d100aa17e4308902b221e181c04f80cf053e07840c481ad002a18e44964607883a021481591572126106c1ff8a408bf317e430346118c22180420d4a6f958e2b0c37c8ab494cf29bc5338a8d15020b9c5414a8d85f20bb45464305860a2a125b8cb7316ee2dc437f8b9c96ef1bf438a8b7696e71c4438786f716e512e66c58d4d021a358225ac4b51f6a12cc7d244b5896a12e47cf45819f763e8425f8fac860b0bb41828a9089cf16042734be197c2372408a8e9497c3046408e8d5897bb1adc8fc47658c5e198a075c76501d52f1e4028c2e977347bc4c24bb586b60d543414bb18e8a0f2c100805901fe46825d7c20d03be142c0d84b75a39a467252cc57f23e9295e3a69232948b29140ba816d1531291652b8171148920165d88b7517e620140118c34900b20141e58a590e9a093c129806322da051c07e843d08ae46ac6334a5994b2304a402c80517ae29643e18bb9175e237c60a8bb5025200646034bb980f22f5a402cbd714b220146094a5994b2473c62b4a59851a0a4406e8161051e0a0c5eb8a59178e302400c807917712f1e1418291049a094c09b80a3177701e406c4a5994b22eae09d8acf841e017252cc07907962f740a482830522093c1268253159e018c3a787611756296408092c317f52eae07f80e4959f04140ff8a5900b62b3a5bacbb117562dd45eb8bf31776040c1e5814917822f1c0fa911b00b12f761678c28978f4b240a483cb0206446c00f8059004207f45fc8c1702723cd25e0c3e901012eee5f983cb004629c461d4baf9826)))) (q (q (q (ReplayFast.packedGroup 6 0x2ace0208325057622341938323031a18ec551809f04ca2acc36780d8956749e47378ab1a3fe036a555c11d020e357c0fd8d6e94eb169c28c4a63a0324a345598949a4f239ba446c375008117ce9508d968b030d6c373453994e64aac6a74535a10a2aaa086cd631b2e04346a7418d813e06321dfc1070232390a0c6c18d05762eea0c6ca750bfa46f40208099031a0efc55c8325061e0c9c15d8a6f0a7216041ba915b111a14d45768dd28a6b29bc1b78aed0a6a375c559868f158114e615d91bd008209945378a750bfa063455c8323064a0c9c2f98d731b3a48bc44685388be72ae402091bd04ca063455885f2911b22344a4453994c6065429c4ab1857629bc2fe8aa30ae529d61df8ab91f622ac402091bd04ca17f41df8ab906460c945928a7503f62c92558d1bd008209941df8ab91ece3ec427b8f12831b0aec0c680d694e7047408a8e76831b0aec53785fd008202640c68aa300ae0efc1918325061e0aec126836f158a2bb429a8ab314e514d629a8ab0831b2a8c2fe8ab900820aec57a91bd04ca09141008325031a09341b78ac51e492bd608e820115e913fe417882910021f3c27f85f5081d2bd61df8ab90082045474b826524ed2a8e92b804094eb3c7c100805d1af529ae00e8efc8b0316045514a6394ea298c57a8b3294c711ac2348b288a7329ac29c846908ca298a535caf715f2119c5354afba51a2fc489e45398a72299257ac46716550f061e08b50958b15cc7f7856a827b0d6403a816081cf039c09e8dc0877f01041938ac5013e0c948b0807f090e112c1ba84d883af0efc243412183ae0482562c041064a0c9c244809f8576027c06b4ab980820c8c19385aa9567417c0838eda9557422c6a94aa395822aac2328ab290e3225445088bd114e22d430d887084d322ac13480149137226c44e8014951f2aa430d8ab694ff16dc90648198b1a20642f248718df221c2537c04701b129a61598b36942f1554333489f836a4a22446c72f0ae514565488515157121c63288843142d06360c68aa290132adc559855314c916062c0846708d22e422c0cb8f08d62e5229ec53d023e0414761453d9e62041c75a453995ea11ac57c44b5896a160228ac2f514ed12e644781b5110d10e63828ac487af1c0c29e420380ea35040118e14824306240d540418bfa0102089c121022639240918eb88227048425c404180c20102078c1b504ad034e0da92890566186c101404181a603c415d80410c6218ec08985c10136145484685390872090c122857307ae3c5a21cc4390ae607a406c4583892629a229cc24323ad1456020863b0226170404d80990c6218dc06980f1048a090c2b985ab1e2e0f5c28a889f14fa01c429c8583160e3d245938e1d0d32430a2c1c5f31b3514e65928afb17110f5e5308aa3032a29ca089c04104d646f2020c2bb01b2090c06982bb04e203c4089908d208609bc03c8871013201d453e804108720f5a020c2bb0a72077404c824d24d215cc282844d008201fc0cf83b1125a33b424184870e5a19cc25784d88a73198c460872f091110e621c8ef31ad910e6081811b1d750f5e11e8a8f14fe07b45394113857609c404c904304de034c078843914923d3c44f835b06ae14e48b0807500f2456c4048113041a010403f84db0bf2227459785ab23c61d8c36484ab0c16160c7ef85cb14b63f4471a8ee907ae3f122fcc50b0ae5044e36580f120863d3c15d827104de01e4404915b0a720d6c524889f01a6044c2fc86cf80fe136a089c6cb22b601e47a28113034e15cc7df467f8cfe3ce47a1467f8d261a447bb45f994de14f438486f1157514f6564870f1571145628a8ebb020e3d1a29cc2bb0d9e09ba21cc2bb04de10e40ee80d88873034c21c926918b914d603a80d8887310e415d826f049a40bc0c48271208603c48b08041048608f44b1888b112a07b4447443985760dc41388099208603c406c807500f210e228ac11f020a3b8a069c541248e034a079c88d1135034e15d824501e609c4069863b00922bb221ccab1111103ce12280f3087209ac28a854115da417457745158576295221cc245057610e452a8aee887303cc1228243057617e429e85150a0e026c1358099047a1504438824d0c96113424386b71e9e0a4c21c85350a7114562a0867f035644a428a45f984e2422431d85aa8a7b091415d809b14aa2bb429e85f915dd14f6446853c8bf303cc283826b013208f42a08871049a10e429a80390a7114f64599087110914d629a857f07be2bfc2e544398c96141c11e82430a7a41642bf82931e9e20d47f284391612101430986a50dae17e253ec3591559044e7e18fb51b8a3b840898a7c95ff19241ad8226955b2ac40b0480986b2227c44446cf83ba45822fec0491fc906ee27488090d9d04960ff8d84824304840928d4902263552092c10b024904860908e48831b29842a98aa681e7018415d826f0bfa17048e38e0b0a8203cc122867f0a760dec576838f031a258a079c2bb0b82026c04c88c9238e382c0788aad037603cc33f4afb86160bcc5b04ab1a50603d2079c1c101e52ab612283bb0b46090c02e86cf101226044948a1905ea2e22404c5530a9e2422367c90b1452154450a40f185760d540788bc904dd19fe57d8b0317462bfc5d0445b88d611a44e840f3838a258a078c35505760934556845b05b6) (ReplayFast.packedGroup 6 0x232c2e0805b01f621844618899020a3b340148eb291870ba417582e51172224446290b70576220c0b9885490c300441dc80fb06f625cc44a810502f605bc7688d711be9170602e85c1123225cc18082f9131e43fc4ac45c180ba44f42e0909d10c2230c8848ab995720b9c17589369573247417a89ae90c32ae40b9891d05ea21844d7513da27a2474176895aa27b0b9c17289149187230c17388cea13b219c173885c957305d40b9899c91973d1403c8243047a091402e8ab9227a445c365910b026e427446582ed118624940ba885c9197232c4be817510c544f602e8f45227e44f448c898f130e16440fb8f28a27b3d14057913ca27f1b2c88588c9026e2584463909d02ea217a89ec93703da2552057c2f5122224bc4768915118606d48e385c1126602bc42e4ab980ba2ae43ee8b630d9644de88b891512da0bd44ac5117a22e2464183898ea22f0bb41788936815f18fc159893f015e20ca884c6cb118a04c485b50ff8d9618dc09b82749adb0eec1088d6ca1f30acc7e850f786f60e72861c9af12da0b944c750a78c661442515c0cf1455427e7b880231b8906760ce8014a0eb02c415a90750ca942660179274a11f1f0c3a6908d8446489a845c05508a21daa842c01101ee0c7407e43db8afe0f6a83dc25322d5059e0b3899d0785417e24080a1090935562858dbe84a7094c0468b1a8247048c8538e769787009c5e141198232046c08f81171aa9410e0e190590b89404e325864715dd401639586609ff7115458d4ff5853a05a27f7c2930a7626427f2c5df1771201e28b820d0a211f7685b924484f7137440387dd04f620827f1c2ab1fea0d7a2f7c6730c561c74363441190521fc43e7882f10021bb42c6854f0e721a8c34d82b705c617bc20884fb011e063c1364e47812a391a537c70914dd1e960ca85930c3e154c3c4882f105220043f884fb0bde1e927efd07b1e491d7e33c86cc81a3427c00780d082331d7c08c8d8a9fa3445c0e94fc3856a41d432b4f4b9c5601d468b46578c36195a7a4c6230322096c8f289229e8f03741684f3f8e5e25ea551c25b15463f8a537c4650d410d7e385836c85870b0c53743218b424422076c0ed06be0c820d0c33103413c961a2836c9e3f1554779c191119929be05b8a6e9dd306dc0e84ee1a45a01621cbca4f072d00c6018806c9c8f0a9c4984dab812e024c42f4aeb910e22440cb88aa839f189c0cb81ce869b391c6ca40af815e0d323f7c61d0122426450547579ae236aa0e1c5c50386172a2d8cb8115d6152c5bf41198232047c6a6449589ca14ec1bf801480cf10fc1e584c10fde1ec42d885af00ce1d5c24a4edb868a06d415591749d7715fc2e24eb9882e106487b45019eee430c77e44fd89fa17b42804e6d804e398a4a4c57f07ce4884496844d1c4d057e3618e6f02be2522724c36105c1048e08481231dad38d603c8d529c3b0a2414281689baf04c403981629ba7025c12e4d7b826a08526b6cbc90b4d35162bc81fb0b2d319617e896898bb459481b4ad385522b4a629c3bb06fe0df41d8850d0ab230bc3094bcf8c6a106a5e5c6a50d6224b25e4c6ad0d7e24b25ddc63704e12ec60948bea974704bc56741b9837216f441045c18136170234fc7cf0fe21a7c2074ba186b205a25cac7e50f7647a42384b91887e494a594c45701ed11be259843f08dd2b6611181fb232906f67368ce7037a01e46c447ab87c61eac56c8b28971f0804111818d23452e2603a8ce696c3125410f86d10b95013e0178399009d2d468d491cd11b52cde155836c96671c943724b2f86520de2595d1b7226d2ca63d587af152a1f1c258927c964b021c5924b27885a0e5a592c13904ca105c0544acb964a2b2c3808ab6964b1bec3898aba82bf0ef48b4815e962f15e40ff90fe961315fc75e43e1874e0f82583c6ad0c252c0e1248347200a2b0a57cc3550e5a0c541bc4af78e3a47da3eac61b0b061f5432a46618582198257ac2c10e5e1d92564c379248a0d5407c4ac586c643e2561c62305fa096a560c1ab238d17ae317897a882317ac2f8841095730c9458b484b865e3f823edc49306a6160c41687db10952ace3189234956303b4034816285b303b416c4aa78c620af41394aa5818648aa551c8010f0929f605880cc86430c848d8469f8be21a7a531c0a5014e09940a14a6187960f246a249f58c0a30d24b1c47b0835223623c841a8c0b0f5c03e92ca8a27090c39c44e383be06c2270c07f07ad12a62a489be887308045e743d7900a314a1e0d14b1ff6404a113c22323f9075e3bb88330ccd06367fd9232805b00b47f2409f954e29842aa8aa4808339f408a8d9c805b010415d908f005902661be84850841011e0238ab707ae2ad2023c04715921c2456140478e1e10e2022c683125900b615d818d209602640238aa30c7601041918327049a0dbc01680490ae249a4113910f03820f042d38ab0805b010418783250576063482580991546011402389f500ea29f4024836f209618ec04f802d047a145c26f84e3038d027e31d8323064a0c3c1938aff044e193432584a90a26296c5778c64808b0aec53782bb01ae223404f818d0c7601041918325064e0aec1328ab301b20114270860509b6075c28c837f09c6258a302c39b01b5138680c85a7090e136c1cd84e10a2d144e325860524d22bbc02e8a630a25)) (q (ReplayFast.packedGroup 6 0x27d463285e307620eec9108df51f1228ec8214f898776169489c82131df200846c94df58b820eec6cbd0850b4d31961bd839d138928ee1dd837f001a0ec4868867320f1175e08885c107760ec451d8c450bae31769108c4e8baf0dec616864b075314842eb8a1e822317041dd8a2702220ea451dc9f51ad90ea61dd82110b4e191c3248c1d14920ea446bc3db146228a437d89a687530844196805d03f22f42088c5c107760ec408883a905160a5c32386491862488462785db146228a437d8379134d0ea608889f50776289c2e088d707523be479e8d930426169481e85a68753235c08883bb144e170451d82131b0a0ea42d18c5d048628b478289a7238e319262ec3bb0762176c6cf82431e0a155c6fa43a991ae17040888a3b042636141dd8a271ae627d41bf800d076243442d08d97097e419c2ed8d9f048636146b981f507760ec487f8c5d04b2353c7c485cb0b9a08cc1d488f7032e26827c4c3b9002219cc7c69123075202a47c4899ca1ff170483291c7213f19cc1ed4c5d8b8231744ad506783ea17045089067134e427c51486fb146219cc7c69065075225a284fd1c70c5625a449686790751419e11f88c91e0724240cb8968947727d41dd8a2706fa16942d3909b0cf219cc51d8f03125e261c17382ed134e23244b44f038776169c1be85a5213619cc1d885db1e06172c75d8557047a0f6a781c3bb0b4e16945138f03207b07dc84f8563123d28ee1dd83b106f636147968079073e01c44e28e030bb6112479b48d794760eec51388d6947704444fa83bb144e17040108ef91476169c2d185c104863c148e3856312ba272c17e899494770eec513837f001a0ec434290d11dfa049c8338a3b1bee01d400b8cd6947712fc1dd8a2706f63bdc1dc83b1002201643a187470e8a1d3480b87c5222a46a481e8a3b043e051c7538f0322fa172a84fc3bb06fa169452486732135427626184c51eb52ed61dd83b905822ed41bc508584863c167828a2d14521c1c4d350159e562804502870313f93ff645c88b10e0622d2795cf2b145a1c3c51a4f2b8e121c145144f0b9372272c38489c49d670b3c76043a98b820b9448c89870dfe1c444c983a91315317637f871112de0ea44b54bef8ce60f6c51886fb14510f064b0870112dd044603e83c113ea04421e0c07d0776289c1d88bd1183a488462783c100ee2fba524c93b125e1bdc4994111822236521edcf0b0dfe1c4451c41118776289c2e0837f06f63acc0888f8d149216842e686790ffe0f6c49682930c5614fc606c2410ad929260b38c5d02ce29243788243136529260b38243135d059e0b386ff0e1628f20b3ca310dea28b2088c3bb144e3acc2e081670222168c5168243134e1c1c514859f8ac62712088c1670776289c75985c1077200341d880110b3e04444588f2b209205144d388c9149230340534f2b86d6235e0108ef082cf0eec5138eb30b820ee400683b102ce167c08888d71e561c5437f8711116a280451c8f899fe64122795c5a10776289c2e08f2b202a18dc7c48ff3048626ac387899c9f130ee400880fd2092225444c8ffd047e2baa795c5c106fe0dec7858235047e0f6c2b692b70a7d3c2e4d986f71355235e08885a10776289c2e0837d0022471c31590151e16230420d88d71132029c0a24f0b8dfe0dac4b78a1d1de2065c120890e82cf17040b38243132a1c2c4e54f059e0a26bc38189aa9e0b1c443858a3482cf0eec2d185c10ac60fd412181670e2a3b463888a0082cf0eec1dc83b102ce1c244d741118772004407f8ed122ca3cc40888eb49da30ee400880ff024e043c8b28ec29d6717041dd837d0b4a169c84d867320ce24bc49d86ff0dfa1bdc48e8925148224ca733c54b125517de3bd85f69c7f0b3c0724e33914e0fd444e4e1f877242126f5c3b9076233b42574d018a820dfc6f589070aa215545068d011441380603f90b89beb08dc2e44deb86fe15242a58543121634044824d138a92152c4854d0b87760ec42e48a21046615544834d018c5a201a65ec01d190d328e0df853e98bb090c4d345c18b82427a465c637035917067b8807d0b8201e400e8d1291870ee40088899061231744d7488f92b60bc44b94861942224142aa8a148b8317045f58079042601c44308d011c36232c8eb8129111d21860388079194601e41bd8861003a342a430c5c100f2084c5f5801d004e32f48eb81291a46335454f8a3e8b8301c42e091ed00f2218468088c3026e232a461cd01118604a4465c0191d0121864308f450b8247b403c807106f6380446580271bd637d4094801d197937d646f8a9f003a33526f5c4c101fe38fc70f8deb1c6628fc09487c51bea1f9490c4e018b8201e48f681371c01328e00e8ca29c0300740138cbc9197007469148618b8201e40388d7b16d22b1c46188611a46006474c4861804e394c8e78dea8b8301c42e0820f163a017409a812f118621840138ea303f6399a430c0790b82083c43048c39c36223e7bd91cf1d9921861f4837b10c117067a285c103ee07fc79445c186f60fa403c85c110c30e7c48f45c18b820eec1d8823700b63e342e588c31162223c43088bc918708dc12185c11f1a230c03c807106f605ec0b788cb1a02006c78248cb80523c2c6b88e0091870ec41dd85cb134e250c4d988618b6e3e240148f2a8b833d1403883b90022) (ReplayFast.packedGroup 6 0x17047b685d31edd07a6160835b242a1b9209ec2c10b82427426d813c830f061c2f085d31ec5061e7b085db1f0d04f62e08a050de228241ad8379165e0c4c492897d03da08f44a340e3858208fc07f85c101c604f4727909d09b628143788a0906b63d3c59783130bd6031c1b481110b820dec84e84db140a27444be89250b223d547b08f77078a07bc2308186827b038c160823f024604442e0801312f60b1c31680d5052a01fc0f48f4f165e06a409d88610bc2484c77c915311d9038e2f582c1047e0ee4071848102720de492284ad06b601fc6f584d881c70ee411f82c1057e038c05b813d01b1038e1dc823f05820afc20c836f065204d418982c1047e03fc0918369022217041dd83b900260ec4071807f140e1b3c1fb84a7047a09142b1855d0352218433185c90ba6484c2fd86e515a23e02367c12300fe044479f862d09c61b3c4b689371432484c564c1991e011b3e36792130f83163449446cf9b3a005c67e40e3818e04442e084db213a0dec502897d11b224942c88f551ec23b241e281ef01c6061e0c3876d0f8110661dc82bf0b820de40a1835b00fa427426d8a050de2282215fc129025604b41bc924506aa412211fc011223608fc15f8b470bd602a215fc3bb076208fc88d82bf07722b24586801101f60c4407b8f27024604442e0837f0026405402080a921d201fc0f484db0352106428c8d7d125908fe88d81230a8204442e0837f06fa0044367808f015217ac8b4841922ea1c0c378896b14720d6c8238f4f067e08fc104890b0a3228542c68b44a2eb17041bf837d12da28d415486f70c3a28f41ad90471e9e0cfc171823f046a082412e890d051e14643c28a190eea065c44f5169a0aa170488d80110d9e02a42f58ffd111240ac1b782e104860cfa367d0550b820ee4020834d0bd622e42438709114e1b3c06a511ba0aa04442e083b90022028c0208b47069a22e444888550e12229c57a84871142025473b868f1cf92d1e160864720aa04441dd83b90026001c1d880111e4e03ec5648b0d062224b4316911b0a7222e44458b4704d1010682a81110b820ee41bf837d00223ff41a68539008203ec24382431fde163c2c88a19146a18e437b904714794156121805c9fdf24dc733c9330e0624ba632c49d20a92d1e00981af0b2636740fc8f008247090c1228123022217041bf837b047a2d1c8ba807700fa049447689111fde14dc7338c649fdf0eec1bf83b106f63fbc2e4916906f145d68ba85dd0bc23d7a8bacf830bc63d825a3c37b125e049403e807907422712092cb4704020492091c1110b823dac0918329065a0c4c1928245047a22ac75590951e02454c47688f503da23ba84ac5dd125e41765088593145921867558d9d1e02454c0fc88ec82473dac08883b90022090c02e812306e6091445581bb103a198484a862f0152121c29c41bb83762182455c37f0026036c28882670351048e7b58111048a22c4443854b0aa2155445688ab116a18b482e410d824604328b5c0a3083d45a6143853aa2c318d42105157807a0e7a13ccf3d059e3afa0e9c0df1d6907360e982790399454e8a98191032a25928aac9950ac63c122cfc59f1e0943fe87f8a350e2628128a5c3bb06fe169c2d18217046544fe009850b0359223631a888ca24728e437a8a34a2130b1480447058e0a267287fc7070e1a2802842c37f06f6268c85088f6a0d3125c21950679442153c5064fef87760dfc1d8837b1fdd344e0f689869a17344c6858a28a07b150c2a389089a031924561c673125928ee1518ac2900f07b44c545d788ca229a290c37b00960e821fdc37b185a148462743a9946a0c044d542f386f63cb42908f36846718b428b4111822208cc4fa837b06fe14dc1dd82f30b4a168c106821307520fec2eb8a110a8a151c51490531211175e2a18d010a92414c50a43a98776044411989f505e61694109820d0b460dfc1bd8537143e28341fd8d010a9e414c51042f3877617040888233100e169c3dc83a90bae0df458d8a3b05e50ea61bd837f0a6e30b462283a9189d0bce08885c1100e1ee41798f89802620746cbc9ef03510bce1dd85c1022208cc40385a70cf20dec1bf85370bae0ee40088a491b2e0f6c81e8f891472264c2a48f331f0a0bcc17690690b6a22f44b780fd12ae0d8c5174f898dee3e244c5823903da254281eca210dee28927c4c6f70b66242c2a58f849b2f1704088880714920eec2d38679145228c44c386fb134e07b411e894e900f0dfc40385a10c5a4212685c54d121131967c282231c290a3e4a789510e062552119c5d7022217041dd83b106f648841478233188631948218a3b1b2d3196088828f04660eec2d2913904260fee78b80211b350a3e1dd83fa84670ec41dd92210bae0a3c28e85c90b8a3e34685854b0a92150c50a890b131608cc11c91f9126631944d54d0b87620a3c28e85d7077617147c685c9244228a44c385450a9a28444848233047247e449789a718cb28ec1738c24851f0ec41dd92210bae04442e0837f06f631946858a1f214214ec0dd828f0386284451d89c507ea4052685cc650bae04444fa83b1077648842e0837f06f6342c850853b0376070c7c48a15147640541fa8df49a170ec41dd92210b8a342c8fc8a3b22513e262e087030aaa241451d890c9beb27242aa88fa98cb0dec2e081110bae))) (q (q (ReplayFast.packedGroup 6 0xcbc0998041022217041bf846109aa099c8aa851089ab26bc2e08013067206a44f789ab0dde3fb44d9446186fe2e2c1998460865f132402081110b82004c26a832f135e1b2c19983350a0206a40d7863313de1b1484f89a68a03010419789af02221b2c19a891d0666256c5fb8bf3134204bc0cc8ad0865f010408885c115920cbc06d89a10a021a3c7b6432f8b8204445648aab0cfe010437a876713422d1447b8197032a0cba5a2c56913290cbe48e832f12b52b262e0868500823c142e081110cfe1a148ad80410026164c1048f89035d164e2e0801322aa26542b481ac89ab132408885c109aa19fc2c9832f0dea08242e0811115561c2c3b38a1112d2065c455c8ab12112aae780868f1df922ae21189c4901f0df41bd90688b2717043858111101e22ac3b3892f1422164c7b648ab8b821c1c08889331eda1a3c0fd8efc901f1704088867f0e161a140208013101e30042cf88aa901f004c37a89ef101e06ba37ac5c10d0a1bd226ac4c9008204442e0801309aa2aac3658333066a2b240d7863317de1b12564c1110d960cd42e08b4517e62b225a2c1110d960cd42e08135025e2b2456881fb004a39f2568cefd1d4e01f40388ef9239e37da564c9330e2224ba555c4d514931bd42e04a0786fe06440ca896d1432232e31d85188deb010478244d58992135437a84ad1196251e19791c6919712b446584231395232e4b681110ece286448681971df5218640185d310491fa6317841a8ecf0dfc3f444ad82220dfc256862d0a22158c4e544ad802600448ad896d035a0b143b289df0ece21fc05384ac8ecf077c81146f580261bd43b381af0356203e0ef881c8ecf004c4f7915b03511bd626a8937099204441bf87670dea1fa631685188ecf471c553813517e51bd626a8a19126e132408885c112da0be40cc8f010dea3bc226ac4c902221704365862b06660cd42af84d50dfe284437f833312d21bfc1998335002618ac2af81af1eda24bc37ac37b17e606640978ef71d4e3bf422290fb0fc601c43a68a8d1bed135626481110d960ccc19a80130c56157c0d786c50ce624ec4b784d5143a1b3e2c78ac88abf0dfc28885190aca3aaa26ac62b02221b143398a308993010408885c11132132426a88b50abe1c3438088b9117a18ac33986c48abf135445a855f22b622422afc8a709aa22d42648041113204442e083bb06fa0ec400882550abe215405186cf11721b2c31584210d8a482c4508b0d0cf222f404a83370dfe39f473b8e4303ea111423887e90af2203a367c25509aa22d42648041113204442e0837f06fa1a1437a867f117a0cec7b690470d1e18bc73b80951141157e26a88b5008222642e089ff11721c2c45844d58082226426a85c08993010444c85c1099222d426ac7111161132602088990b8213244538715116113260208899065627fc42a847911420044052915b112212b604a8e74865717041dc837d002222e42438707116a17ac8ad862f22d508fe5148a310dde28b20f3c6f91451061e31a841e82472ff4357404182460444020818704860914497890903ce11844b48bf30322017409a807919ae07be00c8e5683cf24bc192905517e5061e02081230222090c497823d129e09144848187056e0de41aa8d12830f24bc230896903223c040ff8ef0808301040c381e703de090c11f4327802618cc465423f82221b2c256823e862b44342b6423f8b82292411a835b099247da0f7c1e7030e010408885c10772004403e832b062a0cb419380fb17e6292411a888b0ce60d3459080a883cf23040204187808204442e083bb07622f1c0c3922103ce18ac49686730279079e02085c10222061c20c80e307620eec9108bc702460ee41bf837d0022079c1958315065a1abc230905501f6427426d8235114e2aac2f941e78486048c2e08111030e10641bc81e71e9e0104071837b08c248240f7910b046a1cf40924235924a1c3c49941ef8772004482a9165014604941a6888a81c70c9c80d4041822217041dc801101c60adc0f7818708320de4191830f064a017407d82351fde3ff4020826524263b240818d9c846b456c07141ef81c6456c0718123022217041bf9015048609141fa8fef0ae612b431d83250a32099402040e38222170411f80e303de08d41218fef095b01f4092423586523fbc03e8bf283df038c11f81230b8207bc2f0823506523fbc0fd8ef908c3077c75542358b8207bc2f080e31e7a1a444b68a350dee28f41218f8d222d07be12185c10222038c0918fef046a07ba20cc3bb07620afe1ab926c846b004c0f3837303523d0c0fb8f0083df04442e0818701c63fbc1d883bb047e08f414785cb03da0d6c1bc831313161c0c4c740e3847e03fc1b481110b820b0407181ef030e08d415f8f61098a106410f822b045a0de470b81330ece3b2220cc2c1024604441dd83b106f617242e5855f20b60d6c4308b1d06f10afe2e08111030e178415f423587760ec4597823524d90afe1dd801307620dec11e82450b9206a482d8ef922a607ec47641ef81c60b0433187650bf618b48c2858102221704009807d048609140d48861242624dc378893a827b08f42e540e381c608fc091813d03de0b041dd83b100221d9405382bf0aba0b1e11e85c8857f0eec1dc83b100220fdc03e84d5047a051409f85cb0626127407e41ef8222) (ReplayFast.packedGroup 6 0xf6c10a89f51a0218cc31b89a10246154c2a2908484cf0f6c09d80ff0022099c0548635186a34021edc0410b820f6c4d385c100820f6c26485c100820f6c51443bf86fa2f3c1df4109827603fc1bf837d0022042423c86af12d602a44ed809717fd1bd609d80ff02220044365810908f225ac05489db012e39a2230c13b01fe010408885c100221bd41ed84610df20bbc33c87d1164202a40c38a288df3170402086f507b6269a230c4610fcd1bd602085c106fe0df482386f50df243fc4d58705135d1be609d80ff02220ee400887d10c6a02a424188ab0d951bd609d80ff09fe3fb210ac5c10082085478244ff8772004407d8c6501ed0bbe89187070df628f210ac5410082170410a8123049a18dc68083db04ce0bbc264c6fb14610bbe12686371a0204ec07f8041022217044d986f9133a0bbc02e81a1066223dc36582750566117c23c818f034e265c4d086570c3613fa177c011027603fc1dc81110fa203ec1a6426782221f4409d80ff0082170417786cb0662099c02e8bf30df62472177c24d0c6e340400880ff077203ec17789b30df2267423c80a509920cc448e805d17e5132615d80ff04de47b4264811b020a358a264c6f51d690bbe12686371a02004407f83b901f61bec230899308f20ba405282bb0e26099e12686371a020cc402e8bf31275048e09d80ff008217040088123015218d4177847904ce267437c8c3518722b0c4d942ef827603fc00880a904e718d41be841a824704ec020811106fa061c4ad82a90c3a048c36582e3141620a43c08dd322c2265a091c5c1008204ec4fa80ff04e626cc37c899d08f2265c04b81231cd20bbc461897284e719cc32480ff07720dfc1be80110d5e24b431a89970906025c7f98e6901ee0bbc4088972830f17041be86fb0e22061c13981110d9604ec07f84c902221b2c09d80ff0772004407d88ab863e017429c478d81fe1326567810c84e704ec07f85c10772120c264827306d639a2139c0ff077200441398ff301ee20442c981d312b2025c4bb41d385d2074a2c9c8c7012e234a264c3b901fe120c1bf837d00221b0409182730c923fcc82386af01ee303c47080df130d09ce4f0809712dd048e1bf837d17fe048a10ac13b01fe01042e0837f06fa00444d585d30b2611e44ed810912d602a417d809717fe2ff410a41098b8204ec02089ab0ba611e44ed80ff02220ee41bf837d002209343e880fb13160ba4264810910f6024c5ff82158d5e39a2084c637049a03fc1bf837d05761e3413986af042a30445ff810917a1132607f8011099202923e8c6370cf20c6c36344c9857618dc07f83b9002203ec4c582e909921c4e1378eb523da1bd60818d848b270df45e781110d96170409d80411356174c07f83b9002228a41ed920b1fe618dc07b80a9077e043418f805c89930cc402e86f4877f276c07f801112d602a404b8e7701fe0ee400880fb077d0cbe04b8e7684cf1c4c38889fc8277099c09d832f099201042e085931e0a1c44389847d13f9164e133813b065e13242e0859308fa174e2e98a008b27099c52445019e0a170223bc37f133d099e23b813b065e132408885c104ce11f42f784ad8b261c5437f8a0884cf1404133813b008204442e0837f0026456c0d684ad0c5a1c2c4a34501a2b6170409d81c90a02059c4f78267031e0cbc22f84c9095a1c2c38687d088ef04ec2e08477155622ac0b34aab82761704264847704ce12b4385804102220dfc0098c010c5a251e2cf8510915727bc09d85c1099211dc133915b095a1c34385818f065e117c3e8c96913fa28443138a3b08f6203c3c389d913d61f441fc840e8e03004c6cb81ae84cf0cbc26482670e02471c09c8aa68e03099c09d832f0992010408885c11e0a170423e83330c6e41cc23046f597e624ca133c0410b82099c782826702760cbc26485c108fa1bbe2e98ed113f9174e38a8713145111862308a090df62802230c7130e0228e2133c46104ce1406264832f08fa04ec2e091090a01164e518870113f914064848715120111de323832f06fe0df41e0c6af05064022133c4610c561324197847d04ce13a409d81110b820f043068c1b0d8e0cd48a943c18c56191c1bf837d0d5e24b42f786790782065c77882e512fa1c044c9446184ce11844b689cb08ee108c486447782760a8c08885c1032e3c0423b8f170aba28b451185d3208111de2e085dd14591186133813b065e13242e084610c3e1c34385845f02ce25a44fe880f032e11ec4f58a3b13b20fe43c387d1081d118609d85c10e1622aa133c13b065e132402081110b821184782876704cd11861bf847d08c2476c4fb8713142911863b389f70e2a2842133ca190e16284209dc041022217041bf82670276146406d863322a904ee020813b134110e602d821c8277099c19784c9008204442e089a7027626bc782858d1e0210e447b8197032a256c4a3891c887301045a2902c82770dfc1be847d133a1bf438789b3135619242f786af02760cd462384391239099e264801304ce118423b8333066a06ba230c46108ef010413385c11e0a11dc8ad859288ef004c23b4461865e132402081110b8211f44ce89a70dfa1c3c4d985ef1355099e19784c9008204442e0826708c211f431986c7133a19cc26ac9b30dfa269a230c041022217044d78f6d0d223cba133c2090992)) (q (ReplayFast.packedGroup 6 0x1704087824904ce0eec11e828f054b090c73385a70b220a94403835b0cfa0b8418984fe854b3e347a182f51315096e2e087031389092651c8703146107a613382c10c8e043c1bf837b03d22ed41bc828d05260d6c1aa8419125a456c4b789930a7e185431682f1139a108c12d41e98492099c160810f07760ec417181e90222108c2ae856322b6198c30a85fb04b60d6c1638b328333454c48288f1033223b212dca31121e289450e896f0b1a0a940cb8aa283d3043c4e682e304ce191c02085c106b618146b6824503d2415409a805b145e08f4380876704b6425473684f3137907a613382450c8e01043028d6d05c60eec1d8837b047a090c3be854103d20f04020915b002606ac17b425b923e251447d825b12b90bde17b89c5123e008c47d858d032a35fa17bc94b120a24a44b2825b854a3d22124c5c11e16010413382c10b82043c124860506b6191c1dd83b906fa0ec41bd825b0efa2a6c331855d0bf6160437284a70b9202dc930425b84ce0b043b285c1021e09241ad83790026004412d82f7103a0c9419185690ac602940d58aa685ef2584384896884b7095413382c10b82043c124864706b60de402086051ada0ee40088481014e0bdc4e8886f13fa0254185845b0d1e229c597825b0e021d9c731819913ed0c2e74b858d0bba27dc2b18e9485ef095400880a70e12276417b887884cf02cc2e08267133a1c244d342678a0202cc185895b0c46269c4ca81110846158c2a0855d11ee26844d182a5032e06dc2c682668617456c28042f788ca025474642ef86fa18bc210425b924a1c24497424994621c24504423f847e222c17b8918847f0c2c17a8894839f068c06d4167856e0d541878378821f043c2e086d102ce08fa022c3bb07720a5c1aa8044830f0df441141678dee1bc451a410f8b82004c0b38187021e09248ad825b12da18a43be8a410a82073c4e5425b8b82061c08782490c421bc40b380130efa29042a089c5039f108c2ae81ad039d09264ef86f113b1073e36883b1077617142e081cf143228b44b6890d1446065c2d98f1a839f1904378866b12d228444848a1f04920a940cb84dd039e33b44f583f90e7e1dfc3fd825b0d2213ea0e7c969080e00440538879012a39720c3c1870de21bcc4fe4187945a1bf45024167816617044d786f1134d02ce1b485c101663c1209dd047131d02ce05985c10276061c4e58563022104ee05985c11432061c516810f13be18944e58111084615042ae890d22b6288c15581b712da13740cb81cb0fda21843b7410f86fa00442f5862f0eca04ec15e916a8213151c0db82e5039d02ce2e081870166042408782ef06561704385837f06f6059c4ec8a11101e2e9431089c513d6287c211864507f240f426e890922b625a4124819714761dfc3c2873f10021a1c27d432b8b821c2c1b4837f06fa0dec4f7862d20b625ec0b389d9121221e450f880f208e18841558643036e27ac4c380b104960d0c175878b0efe42ac4b4859f103902ce08785c101660cac0b385c10e161ba419789c48783416c2e4432f876204442ae89128657061c2e040b38b8202cc0c342ef86fa18bc09d832b0835099e26e87ec83a723740b988728167043c2e0870b02ce253c470880f13d6191405981d3142218b44bd817310f1074e2e0870b138a108c484915b055606d44b48197160504ee1be847b0fd104262e08707021204ec0e9817910f5074e07f85c1027643fc17784ff0e0e048c0b788e2827703fc008813b0bd6456c054413b81fe0044604412386ce2c02084c109021d04461bd83f50739042608480ff07b610742e0870b022211ac4ec411181fe0f6c74641098212456c087c5c106d23c12084c0ff0b820da408483db1e0904262e0870b083a0422085cdab12be0244435410993b2025c4b440418b82099c0858167027603fc084810b065e0f6c0918041022217044d7895b1eda1a3c73b8091012e219c2f589968217099c02085c102161184086c4ad09a9042e08681090c8e0dfc1be83c1021a11e408489ff0c560cbc091813b01fe010408883b900221b1c33c80fb0216074c087900883a739a40828e42821f03fc00883b901f6074c03890b68217043c08a8d850216358a087ce691c86043c6a7446184ce01042e0838d895a26720e9c0ff00220ee407b838d0b26074c4ac809110c50436084862b065e048c09d80ff008204441dd83b10d961b145868679066e083c086432f8246042409d80ff00220cba133c123021204ec07f801104ce0cbe05485eb0145099e020846104ce256c4d78109027603fc08885c106fe0df41ed867f0676411c317899708d60cba230c109027603fc08883b90c5619cc68086c5077f0a0c8e54267821204ec07f81110772004409182670bd6121c05483bf027603fc09180110212099c2f580a90772121c4b689df05f6025c7348e7708ce281427f878c84cf099c09d80ff0212048c00880a307b604441dfc3bf1ed90f6e1dc837d090e18bc20f43bf82760c0c09180ff00823ce41a0820f0a71099e09d817910fd0856502817111cd061e0c38a2d0e2a28120c3c70b0e1a27f2091d15b021301042e08f05024604ec230818713160ba41ed801101fe0ee407d85c10ba61bd47f988e301be303c68081090c6e0efa0c3c12307b629241338187049a18dc68041238082170478280411356) (ReplayFast.packedGroup 6 0x272c05d872f132a1c8c4e683490cd623ec4e282ab0dda09741af879f108a411436989450b6613544e0425d938a23ec37f89cb05ba272405d872f132a1c8c4e6866b0692196c12e895d0cba0eec00980070762004417183010606471c44f891f1136069c02d89bd0ade163426a85cb128a16dc0118dd884bb0aac05d86ed06fa188c17e835f1fc61e8c22f87830836097420689b48dff0b744e489c50e52170450089cd0dfe2654160823d15f225144ba81ed0486247a16ec8fb138a004c327855505ba15cc4de870313961e242e087110dee26544e6835b01c620964ae87a5835a2d6a3c4c9c50dda1c7c3c489cd0ba6209c41289c08e0726f44e2855507761a1405d8703127e16342d1883320c228ec393899513ca1e94279895d123e25d418b8f8c947727144e685d30fd227042d98fd485bb0b744e285c101761bdc4e589cd0c6628ae3028d0085bb271447d82dd132a1cb439389cb139a24fc4138845208a08f44a242dd8dda23ec15989c50aaa0dfc1be860505ba272c319871f139a0d241e0883320c20db45158bcb0c261a9c426c2e30c6621344ae88c70ebe247c1738974945727141dd83b10c9648849348c6d0b662702426c2e30c660b9417c8975123e16843af43c18ca6186c44689b485bb0da437682b30c9e27141bf801306fa001c0088685127e1dfc399882910661e0483084f312ea19f482387c10c7225744da82fd109a3c7c1e08347123e226c468831d05b9258e1be863912c5282e45a82fb12d51c2e2a0837f06f61804319870b1031280631589f39a021fce14187f28a770dfc1bd853a92f7093431b86128ce319c41a7837f06f629fc369897b128527be17c891893a319cc315912a939f12344f5416b85ca206c79e8f430f3e17540b5499f8b1e2592387c99305ce24ea377c3490686264a210c0a108410e36377899d13561c3c4d3410d821a0e324bdc5ad0b662c144d146fd86fe0df486286fd0c25258600888a1014a044a37ec3b9002219e435380fb1111079e0f386fd0dee28020f3c1e713f922361be888c928f18d421049318c6a3402210c37d08fe1082489c969032224ba40cc37f06fa20640dd864b0ba618cc82648e38dee1c3c50445d386fe0dec3f485368b7b16f42e98a308b7b16dc2de8a1e8a9b004c0d68f1717c2454c1948aea83af0acc0db854d03ae074221dc48b09221234473843b13e1209640185b31049234e1be863d0835232e4ef858d13b1231e0d387d09187106c4e748ab8fce22e244fc3bb0b46469c2d3488f836e4a22382c61d0e092186516896905fa269a256c4ad121920666858907143e155451044fb89f6430a163c2c71a16241a403c7fb032e25a42c6896c8ff724342c689088fd30eec0068007076200441bd81c3092a1712119c56304651c2e850870a8fcf004c003801104d2163445847d186fe232a3e0c37f06fa0934956478d86862b52383c86712b626ac4cc8707132d1e1648e82fd122913ee27d888e8eff191c32487328e27009c65c470d945227ac43c89690e0e27622b2c56514521c2e2b28a1f0a8a28422b2d0670a86152450a41a38aca068a384c37f06f6328a29dc1bf0ac214ea255c3b906fa0ec41bd8433086e03042554707812a41d2382c2a9248221da21dc37d06f6030421d4701856a195237cc6230c2e25aa37ac4651f591bce2de920c816702cc05d89ae821f02ec0878a3c809b013485c41a387760dfc119862d0346169c28846f18dd224dc3e0892e8dd34174372c5910b1e286232bc5b51fa919062fd86e48c7f0dfc30a861f0c2e146450a45eb81761bb44e4897512ba0bc456945dd891e27ca2c9c2b30b25174e2da8a248b3f16cc4a644fb85fa0bac4ac427d855613ec3d184f304fa262c2c9c1d120de24fa279c2ab09e509f6155827d036e0d7c2afc2eb1305154e4d589a30a030acc49f81b7210113ee4158773127e07440db8a2089e70d0c175835e89ab150405d86ed06fe0dec58285570b5a26f440c86d289930d0c175836c895b23c417e88f688d728442a58a0c84670dfc11942c7858e342c2aa8a1e88c3063c5034423a5764ae2112c291044901161ad8044821b12c408644198c5a157a1edc08314550f063148dd286ab0aac491432f8aaa227a185c2111c590bde15390aa854b0ad432b422f8e5a442a019c22f00650a3e315900481771a1405d4267a43a4aca12dc3d1185109262ea90ae844b0a24926417f820205fa0f4c0bb016626bc11e85c10176281405989af1e5628b41dd801307620dec2e4905b1432048c4868551048624dc0d581951e2e15744e5412386fe0dec7dd40bb8b8207a405d901481bf01241cf40bb83d2099c08785c104920d6c40782a50c7e1c0c4f5825b12d2059c51789871ffa13fc82a824b01be21e415a80b102da2384374849d0b5a02ec02f822d048a0a3c48481b50449037e1dc81870246121c470902901be359a12dc25b06f60bdc1fa839e85ef1704152870305ee21e4024825a85ef0a94154825b0b82043c0f482490e06099c1ad82f706f20b8c18587811052282c2a0832b87760ee4006837b07b201fc1ce430b9262391c047809113b2498c7fe42f7854a17040f4870304ce0adc1b98969037a0c1c1218fee858f0dfc1bd85411a1614ec51042a58b8207a4163828f1452043c124826707760a92163c23d04cd096e0f4825b1452))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1741228eab11c6066405a821d80ea0e7a05ac37b077d01b6009800707620dec32486730782236410e80b509621c7c7f98235045e181402e84ff02d606bc122823d033201b41dfc0231aee35d46988d5f029235c211ac0b51fe61c7c10e88d90c9219cc1e08011046a0b8c07386cb102211f481c4235816a1c7c339821d0c920f0411a86c709fe0efa363c0b50e3e22da11ac0b50e3e170446c867310a2150432483c10d8e3d0c79e86330bde17845088a2912d213dc41d40b5817202d402588d481cf44f44b989ef12b102d650080b510d6170410e86490ce60f0446c8eab071a08d4196805d01cd21ae324861186fe0df430290c4816b087432486730782236475588e310a20dfc1bd85ef0ada2e94515861110d602d43654611843a23642f788510c9219cc1e08eab11c6066448085c1046a07fc3088f3c846b08d44974901843a0dec1bf88d90bde2144324867307823aac471856d11d72e9443548e386fe476a308c6490ce60f04755854106fe0dec60b816b0ada2e943088f4510d71c8412346118bc223aa1dfce49066d087646c86490ce618441df805b0482181449683270439120e6d38a1b1a790efe30883bf0e3a1c8437688510a82192433983c101720dec24186150c6a18cc1cf804900961aea3f7c10b1cd6047c74646bb807a004405481bd0d762b943f7810b004638d23f7caeb1fa2221a174c6c511220ba44ac46c585f60b9444a46bb941626aa241c71f11b2192433983c101720ee41be80110d9a120c06f916a8c230efc38e88510a82192433983c101720dfc1be837b05c6431435d8335073e0124308801101523fdc4af886b1142276c15387ee877f236433983b911c618ac2f78d010d8a0cd41df48eb945225a444d883a91c7170446c80b9048618141c682410ce61924496832706fe0df41bd839f00f2136c357821c91b319241dd837f001a0ec43028d6d02d62f2c86889d10b4a170412184db071923561bd839e81bf0dec06f489b9e062842428d0f7017120961dc83b10db2129240dc90111fe123c45f478586fe0df45e590c5043909763c289af04ba256a3c2c78512da0be449b478586021e123f6c3bb076214d4586811888ef036c23b8eaa851b04bc9604045851a01123eac60517951e8651c89ab1266262c37782e70da642d459b479f85664a243bb88330cb11e261dc837d07620dec8da47839356265c4cc89b3119e2b943ea42c5858a28d239bc92112662454445809715a51c2e0cc8f1683cf079c51c88e3146117761c687370b8112462488a090bba23aa248c49111b2123446a44918922124c4f1470992162b4c47846ff87720ec432bc4ab094917361d883bb027913763fd890488d3091439c43c186fe0df44bd43038776090c2d286ca85df0df48c442c594521644499425d84aa0c1c3c24099877202620bec617055e4394329417b8c2e0abc7ef8652813318e404c416b8c66340205cc0b9137209744ca89c50e2a170416287350e6e18ac4e68349243a0ec41fb837f06fa18145e590c50c2619a433c897502d625740098007002205ec0be889b169221a2162c25d017226e44ca89c50e2a170490e83bb06fe004c1be800700220b144e587390c0a0c0c2c485a3034618b447d90470c260aac4ba866905d613243d087f10d3a29bc3508623136a117c234895d05de028444d430384ba02e44dc8995138a1c542e082c50e72272c1bf837d0606068c31685110ece23ec82385410aae063c1558975138213240db89dd0f450c0e162825d017226e44ca89c50e2a170439c89cb06fe004c1be837b137a163430f830311f60aac2a883c113822e944a283450f4e25d482386310cb620921e0c9bd138a23ec2a883bb0762147426e81b70ade1fb40ca891f046e25142e4865686070b144e589c50b1a097405c89b9132a1c542e08739024627042a1823b128a21442da8803102a1792162c60504ba265405c89b9138a1c542e0871d139248741bf837d1a02431431b870b12ba0b148cf883320c2206a16ec37f06f616b42d98b051381097612e823d0486251448f91e703da25d212ec9cb04ba08f44a280bb04860dd448f81ed058b3e344ba425d81720ee41d884ab094a26dc12e89c1139a26e424683bb076227142e285b31f7109764e689b9095626dc24683b9076212944e583bb04ba27142e98557137a168c2c68fb684bb272c39880ba8173271412e82c513920c0c4e686f70b8206e415782b505522654434895d0e5a061c01689cb136a02e405b89b70fb623420dcc2dd139227144e686f70b820d7c1bf837d06d21ccc1e088271066200c83086ff05c61c0c4ba824f0cf206e44ae86370c260a5c3ff41b98e0625d433c82e3139a0eec00980070762004417d82f91136247c23e85cd0642172c4a289bd0e1206e44e0470385ca0b9c4ae81a1123d1bfe1a486f706d90c0e4e2825d058a27241af83030dda1c7c39389cb132a185c157865310664184120823b123e25141808f2486bf0dfc1bd85410a9242844e043038b821c4416ec24513290b1616289cd0e4602ec50089ca858b097416282dd13961ca480442dd87620eec12e81230da217144e289c10b661a140d189bd0b4616347e0425d938a23ec16e89c90dfe272c05d86ed0e5e1c8c4ca89cd05560d2412e85d3138216cc2a581b72406211c3b980290395097616e89c90dfe) (ReplayFast.packedGroup 6 0x2f6c0398ba081b304241bf837d002209cc06c80a52112042c60290c50fdd079e03e8dbc82270ee41d884ab094a22f471988a3091a316462d892d0cf21a9c1398870821301b407680b907ea17040f38a2b00da03b405c83f50b820e340848245064e090c03e8023022635e2086c37f214d03b6460862b13e603b42e0806d05360432076c0ed0c8e1842076c0ed201201b40848605045e03b4334807d0bde07e431583e907720ec437687290d4e0fdc0118665095615042ae84a505a20b1c4fe897d13f20d3c2f442d187720ec425584a514120b1e6dd84b71b7903b6036807f01da0eec1dc800d07621ca432e83d907ed03b608485ef0b8203b414d806c821301b4084829b87ea02e2084c1090ce60a6c3f9822e85370a6c2e081090c920eec1bf800d07620e34302816b21a22f24181429b821219243ea410982121a9414d8605045d03661398283052203648ee802718050a6e03683b102120ee42ee84ab094a18145e5829d18b6124403b8ba0846b37046de8daf1b8622a46dd421d86fe158c28841f9849e19e4117406d81720dec39e806c8223334468f91cf193d01be4b4899f122901b61d8806d00de0ee432b81108227063c47188c90331044608880231b7904461bd80b9043a008c69d8f351b5d04262e081e701db23040864093914e21bc0bc899c80df0044084806f0172495404983310c6e223406f80a504e20a2c1e0867901da1a9c142828900da044403882c682230ee4008810900de02e492a8093066218dc44680df014a09c414583c10cf203ec07686a7034209d40d381bb049a063c37e8961116a221c11b861b0972095a084c0ed00de4954049824d08fa212c02d81090516098c3c24109817201bc92a809300b611f4198814301fe03b40d081f50c6e0934036868507760ee41d891a7037604245e5875f209208dc2e584d3037643dc2b6851d0962056401181111b5e29841f6411186f61f143e187e520ae1dec3a687b3090611d423883ad1b8234ec6d287d90b3504266be802317c903b60379255012601b42e0824311ad024e05c806d00de03b4049801101be2234052908900ba18dc1dc88d70b820424138828b078219e435380fb12c2044c45e888b116a22541738a96821301bc00880ed0172037c44680a5211201b446b85c100ba09341bf837d0d8e4312049c06f002203b405c80df111a0294844805d0c6e01b404985c1228a235a049c01101be223405290890c6e09341bf837d06f61ca44d580931332193421b90c5051209c2049c86711321bb44cb861b012641d401e9105010103b603786370172037c0368421116e1bb43968729021226cc4cb89ab10ce269c1b28827108a40fc338897301da19e446783c10b0619344cc4109916e1ca439686ed00de18dc23e8333017201b41bd81090ebe1b34334839d073e134c2a0804b00ea122c01e86ef077201e41238143209203740ad8111108e1e5c36a89930e1e0b42088c82b0ee6044415581d1036608c42d686590f41044648582af0cb1042612680b907760dec5e585a50516382c011850b034a0e8440c80791aa901be05c837b00de0e7a05ac2472276039a037c0b508fa02e406f806d07760ee41bf83b100220dec025839d04e6136c26980a70e5204440a081451fc23aac084806f01fa433c3c4824f17960a64471856d033214fc78384491bf904461bf837d066a1ae475588e31afa06648628805183d042605a80ed08fa136c39680110172037c13980a706f60e7402581090d520cd435c86b51d56238c6be892d0332308a084c14709a612c41bd81411fc205640738e051e7a35c479d40b58172037c008837b016a07e405181090cf2447c45088911132215431486c505460bdc04a87870e76235401e817314fa220c24c88a2821307e418f80b900220dec05181090b821aa4353873d0225042605c80110146447c08581f90cf217ec3068603016a01b408486ed223e042c1dd837f001a0ec411a88d70bc2176c088855d0b8a3a8486884da82131bb41dd83b106f60a6c120823711ae172c08885631d1215741cf86630b7a00f4150894311de252c4a0893d0212253214dc0e7066e3cf211ac9a702f221e20fcc605016a01b41178235045e02d403680b907760dfc1be83b106f61bb40fc922103861fa42e2892d218a15042b08b870c2a18d446a80490d7507e61df80b906f607e414c829b052624b4359839f00da004403a82c7955a1e2426941f986f602e41cf837f06f614fc11783bf016a02e402582c7102218cc0fc86b9066e082428c41f9802202e402480a30c6624b490082970c9a13a402586ed045e0efc05a84b100da07e40fa85a1064201d427f878305d23cf46158b2d1e8507e602e80e71d562f3439b81f91831204641d80b8877f0c7c1df88110b8120ee1bd839d073e012c2b64811849e0dfc1be82e105be0a5c86243bf849e08bc05a806d11ad0c7e1dc801101f60efc18f916489ff1acc2658ff512590efe1dc8f2700220dfc1be83bf09fe43148b244ff8022017405c84ff0102012405186c780462f0a27fc0b906f608721dfc3b91e4e004407d8679045e02d4036823591ae1702117c6470c5624b205ac3b9002202d48f380fa816b1cb41218605017202d411786c309b508be39683bb07720dfc00683b1045e136c26c90cf21a108be1bd821d0fb902d625880b906f6)) (q (ReplayFast.packedGroup 6 0x1704398810f145a15546df839b01b1043e30e8a2d0c9e0dfc1be837b073a037c1cf854110fe00f4025919f121a20bc3ba817511ce043c4f89075011e107c31c856d14322e940cb832f12a9043e1be837b094610ca066c3b914061214469409180f62bd405c837b07ea0e7c025803d022601b41dd801302da043c08b8a29147228d4485887b05620244066826d12d6258c2d181ad142a065c2c68f18819b2bd40488a3506fa0dec46984cb086627b405880cd0eb22114822823d12a102461be808f083e107431e847b12d6024445a411780da01ec05c83f502260dec1ce854102da043c376839f009600f41dd837d002208d430b8651104e20a441888450fe21cec1348277014609b420f841d0c72117c2d181170fce02bc04889690b1a259208bc013035a1a8478c811715d509de036807b01720fd4089837b073e00f4025839d0a8205b411a810f0dda185c3288827108a20a4418873b04d21fc41eb84b1080e0eec1d8863d056e234c22f84cb04ee15642e287f904fe1a8434d82e30cd2227c63087c084ff13a42c488c7070201743d787c700460fb46d74277821e1bb46be892d0cd21a6c12186f084db004c1be80110146107c31c81ad00523972134c10f0dda280c23d8963083a134c047848b04d209dc15a82a9105a294a134c2690e0a090c0cc426992de217c416827f019908fe0cb8704846b01b403d8af501720fd4089837b073a15040b6810f0dda28b41cf804b121a0cf4417877510fe0ad401e85cd046a15647748a22846b24342a0837f06f615b450c853f0c3206cc838416d95ea1c9c2e080bb09b6136443f847b093a3ff40b688e683db22840858855012a224207dc937140e2432064c3291fc102be43c858d10e501ee07d80c90a8201ec03683b9048a08f4121810903da02ec393848106ea02bc03e80231b8236ec34c81bc815f06f41dd8f8d00da0ee4240854103da02ec05c8649076244dc11f80ff015e15643e080230b921b641bd839f00f208d2057c06d03da004c7c6823f0772120405c837b0de206ac31f80af028e0e7c7d18fb1007a01e401184c10eae3d2a0f6c2a7146902be00981ab202a170489b9117015e261c4be89771302262c47a8465082229a2089c3f501bd03ee03d806d00221c9405d823d0486255449b82d101f6456c054831303da263a07dc06d00f6192406485410e4a02ec30282d101f6292c05c40fb848624dc0848245121a118411e895513be0ee443f82690562248c3b887810c0e25b43188325125a121c82a87ed1171032603d80fb05a2044c0368013048a08f41218f8d08ee1bc40d5807318d231ac7a18f1703ce07dc15b8937125e23b44998911123209b411f82b3127e06d41a5809b104e164c3c580c910b90b461ad82c10e4a0de20f3ceab01b61c2a07dc37b01f609a405c816780920e8a07dc07b06b601b41dc801103ce1c9c12180bb13be28b4168896d02ce28bc07d848700ba14d445c42d18e4e02ec3be806d06f602e451a880f07ea037c4f883a10a4221fc058803d121a02542aa8fc283cf01ec1ba81e683d307a44ef88b908ce28120f4c45b0bae22820f3c35b00da170480a866103d2190203dc37b00f602e41fa81e707390b1e9408e9083cf044c03d806d021e1cbc05c83f501be091411e824303ce150408786ed0de20b142ac82a7058e253c2c88910858f0b442c8893b1242217433582c714fd0b4651889d910f2287c33586f3058f210c1b242a7921a277c4aa893708c2034a0f3c0b906f60fd439e80231b81044e03681098776090c2d3409387ea235203dc0b900f6037c036810f00f61cc403688d50096042403683bb0026090c03c80928213191c1dd83b9049a18c44968683061e042455940ed88d6241203dc0ed00da043c39883b90902079c13482c10776004c0068113248e19941ec85d3229618b4025807b035a2fd45088905141a152c2a6411380da079c13482c10c8e043c0098563073615a432d907d04d20a9c03683bb0772004c0d6811303322bac188810b0d06300c49642a78026300419283290332044a134c0112191079e323810f07760ee4008837b009203542fe83a30522196c4968683061e0c4c05440ed80da0ee4087873107760df41d8837b01da012454d90e9074612942488563048601f401185a90de2373a076c06d07721204087873101da042403e814482130b040098011014e18c444f91c7043a091489340ed80da043c39883bb002600440528ab3048a090c03e80938b4e10640d7819900461bc46bf407386fe0dec2b290a1037501b600880730c6e18d41bd837d01da2a6c053806d01720fd42558109086e030414a87210d661ad41dc80930282483c07e40938022029c3f78883012605d442a4113803a336a076c06d00fa004403986370c6a044c05380ed00da042435986b50c66004c00381450232228471988b1116a228c13488551122153c05882a7012a424425b8e8c822701b405c804900fa008c06cc01d18f501ce03680ed01720fd40398a2b0bb901ce03680b907760ee4006807300fe0f62039c06d00fa008c03680b907ea042439084ab00e603fc1dc83b1094a1a141dd8bd71b7a2f6c496823d0d4e172c6dd92851b8501ce03680ed01720e6c2a083f502121c84011811300da02e41fa83b902121c841d884ab094a079c24890e901b21a9c302892d053a) (ReplayFast.packedGroup 6 0x1cfa0dac0a5008a074c4d04171814a01b426e413b814a01b437880cd008a02cc087865b0a821bb40b889af121a21fc50c89f1055613dc32280b1036a072c3b987750f4604ec1b6828105c605cc0bc824b11ce22e416c898e82770dfc1be8349068604ec51e41b580da24340da823712a905c6052806d015e05c43fd84f70b1a27ac32280b103a1095e1bf837d06920d0c5189047130d074602289a70562029403686f1019a15040098237129e06d41a283550ede05cc0bc878b11c2037c1258c2118020b644c34171814a01b437889e70c8a02c40b88175846e252a0b8c06d008a02cc066810f0cb61dfc0528a11120a2684302892d0a820ec410f883702e216d4506855d017105c6631801d1db5043e0668541014a01b402280b306fe0dec399856d174a043c50c8a15120a252c30b81b502ea41c2087c37b06fe01b402280b30e660334052856d174a1504087861f02e21fec27b858d129e03c45144171819a02942b6851d00da011405987390962074411a806d02e20eec05285a31f4508d61e2927d23860e220e8c06d077602942d1837b1f2905d61bd80b902e2455a087c37b06fe01b402280b30e660334052856d174a15044868a3512aa18640da802904ad03b671d8fcf1e6a3eaa06fc0a500da22aa05dc0ed207a287c2a88906814b03341be80a50c72107c05d81d1011e05d40368a2d008a02cc376837b01721ce40b88a290226203c1cf861710f227ac01e907481770294066806d008a02cc1d882ef017605c42b1898881770dfc052863906fa0744823841f011e03342a0806d008a02cc376837b0172037c1cf85670ac6156401e873912c6203c11a810f04fa242c47f80bb10b1043e036804501661bb408789aa846b011403689af10fe05e445c41d1819a01b402280b302ea1cca052c0cd014a05c40bac563017105c60368045016602e41fa8738814b01b402280b30efe03341bf837d0172159c2b185590e721ccc089880f172605d431d87c1208e19a436c80a502e207444d5890b145221ec4f6898b14420aac058824b09e60d0c0db900283a3231c2c480cd00da02e42b38541008a02cc37681d111ee23d4175817c83a3185c463858900da03342a0804501661bb433388290fe2216c34d4171972601b402280b30dda26bc4ef887f121a28d44f88a23131e0abc30d8701016206dc12591ac814b01b402280b3019a02e42b187330efe05d43e086d906fe18ec1dd8a75014a09940118170836724244478a1e82e301b402280b30e721ccc36884b106f6134c4bf8b1d02e102961bf806d008a02cc06680b90ac61ccc1be81750c76411c0d9877f0f821b6439c81130022008c0138e6b014a134c09b8d88836701140368ab912e6263c180891882eb01b405c8045016603342b187390e66044c2ac8567059205d40d982691f1906ce036804501661dfc06680b90ace15642b187390e66044c40782c902ea09b41bf837d208e142430a8361049e004405385410dda001c1bd84cb093a0e7c062803d053e1c340d9825f04ba08d40e882c713be276c2c988fc846b02e411a8f3c84bf19f412f8f8c84db0d8412783bb0026001c1d880110b92071c3ae912c84d30d8433e806d101e0114059877f07760ec437585c904d22ac411b834084d3093c05c8113000e0044062926083a30b8c1bf806d008a02cc06680b90ac61ccc1be8175208e18541b0867d049e1ce408985670592203c2ac877f0a821bb4009800700220dec24e839f018a00f414f87070366071c528825f058a194c41788330eea41840e8836d068e22fa12fce1f0f3505d6008806d0172011405980cd0ac61ce408980a70ab20eec1d8837b032e05d412f8f3d06720cec02d80231b6a368c10482371aee17246db910515b234e212fc19700da011405980cd0172158c39c84b10ab213a41dd83b1046a0ce419d81f500b6008c10482370b92097c0148d7e84bf2cb40148d80846b01b402280b3019a158c39c84b10ace1dfc2748f43046a009c7558bfb03ea314c5968e7082eb065c008806d0172011405980cd0ac61ce408980a70ace44fc0ba8235804e00a472a4197808a01b427d417580da0eec022830b016505c66d28d531b5e36f46b383c5209d05b60c88966822f155487c410f8c2e266483a8866819b02e470088508177185c83a409187760dfc191826514e901ee2c689fd02e22382022c3bb00da01ec08b86390b460244066810f0176011439882430de2091411e88131e863e3489b411780da01ec04880cd021e02ec022873107720dfc1be90470836107c2428139026e008c6c48243226d011608780bb012201ec03683bb07720df4323862f0e4a011420d841f090a04e4096860521ce24b2087c09100f601b41dd83b900260ec4502810f146a18bc1608a2d01721d94507887d0e4a19940668a23121a12ac51e84a50b8a158c4b681ad087616cc50c81971e45043e036864f01224054516807b019a25b430e82a9021e1074177808f14324044414878104be065c0b6410f80da01ec0488a050c9e02e480a85c10e6203344b6810f07d20df41bd845f022e27c4219848b10ee1fd4263411780f6193c05c83b9012201b4242802308be281480a85c10e6203344b6810f07d20aa430e865510621fdc263848b091e239c6eb811702db0914486411780da01ec04880cd12da193c80a8a050172))) (q (q (ReplayFast.packedGroup 6 0x17ec057822f0c5a05c2059c5430ba62702057c9c9015e0aa44ae86370c7605c2057c9c5021e27242fd861501be01ec4da804500821bb432a882710521e547b5813b1cea02cc4e581710f821424286895d1eda3bec04b8259113a1a7c22f8689015d05c64e589c5008a0eec2d189bd0b1a3db209dc04500821bb44e486150caa27140878f6b10521f3c417880101be01ec4da837d00220dec04784130bea0fe409d89b7139610cc54d8415014e26e431d8497037215ca09dc08f021e27242fd8615008a01043768633078226f44ae84f9047e163c47d8241123d043e4e4835f1be902ce2fd8601008a01041bf801306fa1acc3198bcb218a0f044de895d012e22747f0891f035e1b3a057c04500821bb487e8591123e3f84064805b063a265409f897506863d1a052c79300cf053c0334093815e21fa03dc07b0c7218bc049407b80f6037c0228041077602cc89980a51ed902ce03d837f06fa043c8238975008a010406f89f5125a1a9c4e5841f011e1bb41dc80b30e4a1c8c4ca905f12ba188c4cd410f81be27d449689cd021e174c2a0813b0aae02ca09dc07b008a010435389cb0cd2037c4e2845f0dda024c4de80a50246187c47d869b107e20e43ce884509fa41140ca8945046e247a087c07b139a037c4e2804500820eec1d889c10b8a16cc0879133014a3e1a087c9c50b660114020807b01be27d449686a713961bb41dd80b3034623ec2a580b91f0e169c2f28815046e21148228944817301142c485910ece247c1218209034e265479b82fd12b902ce06f807b13ea24b405980b881bf271402283bb0762192c324922113822734066c5b3189d02e64e489c508be011402086ed0cd21a9c4e586170d3620fc415893f11f60d7c329919f056a25740c38868816718e403d8045008227d405986a7187224b2059c9c513920dfc2c490330a820df431c841f011e01ec02280410dda272c059859112c6247c44e88c712ba0c2456940b3811e011402083b906fe0df44e5873120be411c2f5409380f6011404980b300e6311405240b3812601ec2b5864b014b011402089bd138a16344e586350d4e27d4496409380f6011402083bb22663db203dc04507760df413982ef0836234c2d1862f1eda01ec12086f080f70eec2d18045002606b457685731e2e3e0c40389bc808b01ec022804b0171011605c8093008901b651185b512a9011603d806d008a02cc1bd80b90e7202760258569074501ee0b880cd01be01b402280b3021e196c39a809d00f60eec05285a30efe0ee41bd8f9518be24b409d86d90dae12047db8fc11f620f3421f819700ee38aa0cbc37b1f2a018c8a4874e82e3011403680b301be1cd405c809d00f60334087865b077602942d1877f07720dec46a807518aa24b436c813b09023e547d88fb71c563e8c2598d7082770dfc036804501660334087865b06fa037c39a904700f60eec05285a30efe0ee400683b10836107c82f8b59032e3d0a06fc0b906f60eec052806d0b4601ec7ca84b1013a0fd446a80751f4635c4715409d80f6033403680450166043c32d83bb014a168c3bf83b906fe0df400683b106f6051c04e80df0e6a411c09d843302e206d448688f5103623f41758c670836107c5ac8f4282e305c409d80df00f601b402283bb014a168c4ce848f1f6d06d6155837f00da011405980cd021e196c1be80df0e6a411c03d877f0dda18144968669036a072c17581cd0992187c47941cd814a05dc4fb41cb80da05dc50241b582ee25f20b8c0cd00da0114059810f06fa0dec09d843306fe196c06f8735208e02944f5899913e223fc4f38979068e0aac3d3413b808a01b405980df0e6a051c066810f0cb61dfc1dc837d07620dec25386d9086e0a4449640df80da0114059810f0e4602740a3807b019a196c1dd80a50b460ee41be83b1027610942578fb70926278420d84cf01be02e209dc4b1019a01b402280b3021e196c1be837b02e2133426784331185027604e813b09620a6c0b8c37b0776029403685a300f63e5405c88d500ea3e8c715892724f904ee04e840700da0ee4240804501661cd403d80cd021e196c1dd80a50b461dfc1be837b1f62317c49686d9086627c423289e2813b051c03d80cd00da0114059810f0cb60eec05285a307720dfc1be83b10022109404e8735094e411c7db80fd02963b7204ec09d08be10940a3807b00da0114059810f077602942d183b907621c8c2578fb7092627341fa84d2813b1094203814700f601b402280b3021e0eec05285a307720ec404e8723095e02e41fa80df91aa01d47db814f1c55027603d806d077602942d183b909023ec203dc07b0276033403680450166043c32e8a55017101ee09d809d06f6033403680450166043c1be8a9b0cb61dfc05286ed052202dc496807b1432279c46e89d501be044c39187db1399037e05289d513ce01b450c804501660ee44fb88250902123c37a409d819a01b402280b3021e196c1dc837d0836107c04e8485022602e203dc17109ee01b409d80b7014a1bc400980b90226035403d80df00b6026c0d6929280f701b403d821482e304ec02480b8827705c403680cd008a02cc087865b0a821dfc1be83b106f604ec21984370522030449686690db21cd486c84cd083602e446a803d004601e46dd81b509ea13ac27b88cb039a10243b78bd517b2) (ReplayFast.packedGroup 6 0xb9417d90011b3d065e1dd851d0762172402289ab12d625442da81cd1e6e313449682e50cf2262a0bdc1b7008a010437692890ede1ddc40188331502285c49e85ed0b6a149a003c013000e14740e380d30b1205c4471818f012e011402086ed126623b40668911048e0acc0db816b0b6a0cbc1b88377127607343b7829f015a0d420b8cd0b012e01a402280410dda05c41f483f50e7208f4121893311da244415981b71f4905c604b86430a3a011402083bb0026001c1d889f502e21cc439c864906ea08f412185c9038e24cc49b88ed122240bc49f82b3036e16d47c680ad104e312c48c834b0f1505c6034837b22ae01a40898d0b01a6162428e804500821bb40b888c7046e090c399877f0592203c13681971216243425688f702f623ba0cbc51d008a01043768197146a25b430e81d6832f09f42a94171812e24cc49b850111d9026603483f5008a0ee40088485014602640f48f6681a7034c28e86f1008a01040cb851281a706440228171040a310c62280970a3a28a44978197046e090c120894f0bba242433989310782276444d80d2840b025c28e8c0d125d074e31b8d010bb905c62c481710baa16cc2da81910a3a004c0e98237048609044a58957039615b4477867307821e9449e41d38322025c28e893b12221924339823b078215b40f341718322162428e804500820eec1d881cd03a63e143f486d70b920f0411d823703cd003603483bb077200340b841d38a3a15b402283bb07623dbc11d85c883a3011461a41cd808a0eec1d88c5c839701a4022804118620fd490e419780d20fd441d409783ea025c08681970dd206d20e4c04503fe07240fd8ef0839307d40228bf300ba2c7409781fb15a106d60228f6c832f025c0c881f5021a1474022804106fe0df409d856d032e311c62490c51e8607dc0ef8f00832f077c0ff81fb03270114020837f06fa306c7788c1d2189064628e8564827707d4034804500820dfc009837d06f631146218f83218a3ccc10382051b363c5c432807d074104361dd85a4812f07d41dd810d0b4e043404b81c903ea0114020837d0d4a04ec68592670a16311458d413b835e011402086b90d4a07d41dd837d07621ee40da909b02d60a2c9108c4f183a23140c889130b6625ba086c13b0219061e0fa804500820dfc1be90c50666312402e820117a104360c981f5012e072423b810d0a1a03340c3851d008a01041dd837f06fa0ec4514819702d6171451c85b3189e431479b419794520724034804500820dfc009837d058a28d47a18b4106ea39f439c87331356044c823887b019609f20c9c10d03ea025c0e480cd08ee01a40228041027628a40c983a9058a3124629823d1f0e16d44a8419383ea04ec51480970392033428e804507760ec40b585c5147216cc0ff8f868277025c086818f030e06dc02280410dda1e7a086c1f5030e025c4718b9f0fa20434171825d14be44da086c193027604320c9c1f5008a0b14521896a8277011402086ed1e3e25b42c881931e01043602280410dda28a47798968819b0dfc30092670a31025e0fa8069008a0eec1bf8197019a043404b8601188629d42b39266812f03340868069008a010404b85670a420fd42344097819a04340cb8069008a0104376837f12122434485859102763d0c0e585190fa218e4478870911fa43f404a80970cde216444388f502260c4c39c41cb9212043448685910276011462481f508ee01a402086ed1d56314c3e08f870cd216d40be88ef047a23da09dc045121204344868591189207d423b806900820dfc1be830705ea23c447a863b0fa2411c629813b121d04360fa851d00d2011402083bb06fe0df41d8810d11c6159c933890902d6171448785b3189e3e1c86281b983fe3cda066c19703ea01a402280410776169c0668567188631145e540cd877607d42d381af019a499c0da40cd92121474022804107760ec40b58bcb0b8a033448741b5808a07dc60d41af808a010435c8c25184e2f2a0cbc1f5030e06562a0804500820eec1bf837d0762342c2d387b90c661ae40d2819524421fa45e58721208e039c6124195808a010435c83fb05e62f2c127824501cd061e2a081f500d20eec1dc800d08ee05c602583d8821f046c103805881bf0f1454a9230817301e46ca40b380ea383a057c23d00f716f44a785bd0b3e255a034c07b01be02bc03489f5125a26e44da8045077202e2034c07b136a02cc4e4861b138a043c05780df008a010437683bb06fe0df41d8837b186a3d44328892d104e20cc334884520c205c44e5818712ea411c4e68a7f128a0b747b7920308920d4c707806911a1061e4e5804500821bb41dd83b905961a0c3938995055e13220b8c0af01be01140598c35125a27140878f6b00820dfc1be8bcb218a19e4353872d1e5e25d44ca884d0e0615ca059c0af01be01ec4da8045077202cc4dc89f5125a02e605c8673139612042328f66817326e40228041139a12ac4db8825091a3da2059c9c5008a010437683bb07621cbc3918729132a27344e58349016640d447d8171138217142d9854b2406212405c885682e3155c2e940b3808a010439489cb0e462734335872f132a0d244e283bb0762168c4de858d01663e0c0b884d5128a172c2db8f8682e327344e2804507760ec44e085c5027716cc7c340b3938a150405940af8c02)) (q (ReplayFast.packedGroup 6 0x3402280410d620ee41d88bcb1a0219348668a2513d212346204091800e01bc510805b13460abc006804500821adc034837b0962044c1fa888d0e3e287c43a8bc713ae28945e5864d185a07340e58c3d13d20f3c2d785d90162424448b921680df0034022806f0081016e00680450082016c048806f8c9601ba048c0450082016c390800d047a01ec0e881cd179501be0e88bca80b704240064011801a16240038069008a0104376837f06fa15042848559208e28845118967130619bc17890fc801b001c0348011001a016c2b3853b143e24ac506858f0369016e0068011000e01a4009805b0ab2033450f8907125601bc2c88a2302d6238c0d4818700e608f4008805b019a001c00680690ab224ac50f890700de1644511801311c606a40c3816b144a18cc51089a3013222344eb8a9705fe0b9c456898308fa1d7a039c3bb07621714022807b037101be034855912560114020837b18923d540378c531f0e441470b8755143501be02287d102da3c0202dc00d00220114009856d035601bc3788f010332016c039804500820eec1d8823d06ea172c7a18f8703ee24bc49d85b7122101ce15b80451e0203ec02083b906fe0dec5d2872710263d0c8a881f709022484039892480b70044037800d0ada0114020837f06f6016c399406f8022004c0d5800d0ada35f4022804107760dfc1be83b106f602440378c471eaa3c048628199118a0a1c29f85cb089208b470b406f802200346be856d0122004c0d58541008a0104376837f06fa0dec037824d078218dc46490c50cd219e41378099050e0aec44681c90a7e21744908933127624742d682a50dde4742037c011001a35f42b68091002606ac2a0804500821bb41bd819900de3bdc0c98c1b012e24b433486790d4e3bf40e48933127624648cf82cd104e211436a8b350da5025e0088013035606640c982e30c2a02d40068541002208f40e4893311da03c44884091808a01041bf837b11d5016e5d28246801b0044022804106fe0dec00684770376024402d8c4503ce1bc429b85d30dae0f02039c4651eed016e00380111256287c039809102761b92008c01100fe004403e804500974a3c67a401180d20dec1cf801100b601140fa8d9501fe001c02c87430f6601141bd8f51143602ca008c09700f2004403480490146011473a801100d20124051804b008a004c1be810b083e18e40d68c0a812f011404b8f5881330934022804103a61ce204bc1b5118e01a441d864b008a0dec7a88007008a01041d883c507121edc3e383ed123612c47b78237048620dc1e08738812301140398f82800f059c04c83bb0b4e05c404c8097008a01041dd837f06fa168c31d81a701221f0433480c9113e0adc3999047015e28b44d3898705d6001a057c097077602642d181a701221f0402280410192227c15b87330dae0dfc31d837d208e01a439c83f50a2e159c0b8837b073e00f47b78237015d03261dd804506160102003c099000e011402086ed145228b40be89a6815f16d404c851d11de01b413e894281230eec2d1863b008a0104145877f113e02448254099812e093428e80450082059c0b886b917960a2c62288c50a1604340d0856c812f059c04b809901921474022804107760ec435881d1179634049108c4f015e4872064c0690022223408980a6813302640b3809700d2011402080110192029c08980d281930eec2d18963008a034c020409782ce05c404c804500820eec1be809717fa39ec5ff8bcb2196168c02d850b1815025e0b381710132001c022804107760ee41be80970b46169c09f873901923b7c240413f92c601a4089804500821bb40bd896d12d6217c4af86f9054a20a43e787f10322016c02280410dda3f84064813f05c60c744ad80dd0f1a25620bdc05b008a0104376817b13b6277c30e919f10521fc40ca8fe1019204fc171831d132e03743c68976832b011402086ed08be29e4351869b05fa19a43358997206227820bdc0690226011402086ed0c52025443f887b233e20a43e787f102f6064622f869b0be2103a0bdc0690226016c02280410dda3f84064813f05c60c7443380dd0f1a218a04bc099128e059c02280410d721adc04b8069028a016c48a8921012a292c42e4167808a001c7b64099800e01140b380991eda05c60c881950482342a0b3c069008a004405480a302263db4022804107720df40b8841b0d6e121204cc007008a02640b38e7d008a0eec0208bfd17fe2f2c2d1850b1cae006c65580791815059e00380451eda0df40b3810b083e05c61dd86350c72168a085c10b03d9059e525806881a7042439c409980d20dec0b38007008a3e0c6218041188a2f2c1dd80d30132168a069c37b073a01a2003c0d30b12025c034804500821bb41bf8007145224bc463896902e2342c8cf88290f0205ec4718519145a18e44ec81971c8e2b4c43c808f1495065e121886082f714742c480d3000e28a404b892f118e05c46858969008a0104376919f105e1dd40c781b282e301a42b381ce800f034c034837b000e159c02583a2800f034c2c4817111c6063c685809700d2001c11e8237126623b406681b702d64a242ee8777111a044c4198921054a2172003c0d30b1205c4471818f0c66342c28e804500821bb41dd83b10b92001c46382430412082c0cb817b11e223dc47788cd0b6a) (ReplayFast.packedGroup 6 0x7c607f8213078a379c5d88df303db11145ca41e99c2a39ec8e78bb11d8d079e65b91cf1762333a0ebc01903a7006c6fb8e57239e2ec475341d199122ec464541cf991a329c8e78bb1197d07360e580791b75072e68a801b1e2507260148f12838315fc0e48d3d03823cd43e18dc724fa03ec2628dcc83934b1c28e8235098a12ec6e683e51b8d071e1f18195037d071659e82da83833cd48c683e31b8d06fe1f19221201e05ea0ddc51d046906e608f8107198106de3688716836b07f402c41b384221ab48fc419d8db6136c54a4007800e06720d7c0070b3906b6003911c834f001c55241a3800e3e820d0c0071c4d067e00391668333001c52c4197800e067a0abc00702ad065600386748327001c8fa4191800e30fa0c6c00722e5061e003900a82fb001c7f3417b800e0f0a0b6c57903e21de40b6417983e61d3a0bbc74d23c105d6106850b151245040b8d1e322c905be4d28417253d05b62ef8ff882d711cc1c0410b8bbe042a0b3d24321c64a7209fc13b0af207fc1e2883d23fa1f143e1822120ae46943d985970b32407450d923b09d613d4410868b0ff904ee8ce91cd1235048e258912082270f2c1f791fd0f86087c3a687b32352286c0a3851d01ee03e42e3808d208d04367c685c682170fbc3e29057162d042685887c281f715fc12d40f18d2612fc5a940e7a232435a069c68105bd033621f84b308e103262f08691200e20f205dc44b0f52132c8908147084a018c8568386816b192c92540b183ee01ca057c74d0f6648cc5ab8984813b1ea4297912480630574018406f841a2ebc54481df00de08b494c40998426475c1cf8422812f084c51381df15ae2d0a049c579012307fc2cb407b88964762039c223031a4382016c0cf005901be1f3857f175e08b410681df0b96091c33992730e424192036c007210501ae0df855b20b101a60598cf480cb008477d405b8bc60fca026ca4502ee05cc0b78a46808b0f445384041800e04b4228808522ca315c4c68c3f090a01ac24d8e1d126a05a200ac0070382071400a40138aae4162008caed20b22bba006d1311519001e0068615000e01a402280410022162410e805b00261cac03980970ba61fa40268a11143a28342d98f85048202ea026c05b0026001c02280410e5601cc04b87e90ba6004400684ed015e3e12009c00d0c2a01a400380110b120874022804107720df4009841f0836019402688230142417c04988b90e5e05e44d74065801a185403480070022162410e80130de2016c323804507760ee41d8861f0c461a5c5088a1d12ca093415e892d141e1a0c2e28a0d062e16cc79b405b801a185403480070022162410e804500820ee41be87230e3a004c20f841b20be013430f862312c9004e0068013143218944ef4013801a1884009404d801a2864313896c8027187c4ea4011800e01a4022804107760ec400880130e3a01943f44011800e0114020837f06f60134009872b00e6025c29b80110121004e009804d80d2003430a8007077608cc10e90f5000e0114020872b00dd004e02283bb0b463db2008c00700d20dec04e400d800e01140208013001a1c74395806f00e626cc4d389a1012e174c3f489a30b66150c7c2400d8026001c3238069008a01041dd800d0ac6196c2ae85a3186a3db449686f100223dbc02d89a70e5e1c9404c86ff095628c44e78f688027001c034804507760da400982a105560ab4151806d016a02c403d8123009a068c2d386f110f221cc43a85431f0501ee03d8006816b001c03480450776158c2b485a3120a1fec7b640b1800e090403dd24711e101b6003862b00e6025c332401386d2001c022804100da1c740378073012e174c3f48013188601ec626401380da0df40038647008a01041bf90c517960da4039809700de18ac0fc8013248e409c79781ad08720ba204bc0450082001c38e806907760ec42ae85c5015e3dba039c06f000e07e402280410c8e01a41bf801306fa074486280730ad22b040738f2e80e701140208007077601bc2d2871d0ba61fa40398f831f0e01ee05d823b00f501ce003804500821c743f485d300de004c04b81ab047601ec0398f85125e24ac2a18928812f001c02280410e3a1fa41dd806f0b4a07e48e381c901ce24bc79b85d11e6501be003862b03f2191c03480450082087435281af0b420f04073406d80de093400386470c6224b4034804500820eec1bd80970ac615742d18f51186630dc7b680110de23dbc02d806d1ed21b64057c23700f501b61be837b091610cc057405b80b608dc03640af849a001c3238631125a19a450f825713d6149429184270851016e2c6805b141902664fe8a050b1a27da04bd247000d01be037800c812302ec7b5406f800e191c034804500820eec00985630ad2196c2ae85a3035a30d47b68efb125a1bc444d8807002228347b7805b8b6a05d2008c04500820eec1d88c2e801b0cac034400780d20eec1bd800d00de001c00883f50b4615641ce401180de016c02287390081001e037805b008a010439c80071442016c4d182af00de288c30b800d0b12011402086ed0776168c3bf87330caa20a43f880110f8219a433e855f0d39004602d8045008201bc0348733077600342d183f506f600441ce406f80b6003400381af00de268c048824d049e259c17289828123001c037809113f2)))) (q (q (q (ReplayFast.packedGroup 6 0x49647c682d1048e010c02481f1028a2acc91e80f483e301540429211000e18bc91f41d78c92000c88786e306c248446b541c586ce46e2037c25b012e02bc03783e90377017c040417987c6115c8ae406f84b6025c057806f0247320400e8d9a80df03b451f825b012e02bc076806f024631bc00e8d3482471f0c3d987c509820f14116812318ee009c2bc8c7123821ec46398c7f1fd22cf47c681bb0b8d048e11683c5130a006400e851d1a9e44442e385790b0e47043d88d631b323fa437181c480df096c04b80af1a76096c04b80af00de3702076c25b012e36ec057c079024603b40bc80af239e0f148e489030f8a051c8d2843d03ae3b1c67d91d30491075e013801d196e474c66740af84161304057811f03fe28fc34c81df0f8a1f0c3cc8a830e9a13a488a84e3043e09541868246815f28fc05781df04160f143e287c3234a1d3421e91152352087c0a3824723a6075c0f4812f01f203dc18790de83d3338c0f3c0191cd1075e013801d04bd02be51f81df0416473c26087c50f961f0c3d687e10e9a445410f824706d2075c40981e71d9a1784347871b0da202ba0f3c027003a059c65241d79982007475a4179824603b403c8071147e15e402883c50f8a47043d88179003200746ef8ded1c260f8c0d141799922009c0f88c88824703b40eb81231eea0074139412380f2048c7b380271d1905de00c801d1ced048e79a812319ee346c3d5816719d207fc0f481791995059e09a816682473cd41e281770bc207a476b8a8d0e9e1d443a691a50f6e1f0c21e923b07da10947d681231f6905de1e283ef0f8a1f0c8d2874d087a2a348d4814723a6007476140ed852209fc0bb84c100be0fa40f38f83004e03b46b891cf1d3e051c8ea8eec83cf0a4413f817700f215fc02f8051100a079c79a801d22722c4c7be850f0a0e071a148cad704fe05dc03c805f1e6a0a4413b8d248523007400c821c82ef05dc7e58f351f8a067c07d8ee31f9a05242628d70850311542c3817a84ff01c413f82911c76385400e828085232b5c715427f80e238c456b8e2e82ef2b5c7d8409784b6441404b81771a7636ec6e184c104fd0a2e205838084df333c00c8e4c8493006473d417782ee0924260826f04ff2dd4587427d99860064721426f82ee09248e7807904db09b467f8ecb12063cd40a38f8108ae00648e98e7e84db13040138d711e6a051c00e8cd319764754693424982ee04ec7d941779c4a05dc03c83c5049209b46488ded003207a46ef426d878a092401381f103e7007464441f1803a322c0f4c12923d9059e0ef816682ef386400e80791941025e12d9105012e07a40bb8dc91baa02946a041e99bb2372c0528d4282ef096c8828097078a35546dd8d3b178207941068a89175e2194090818b0a7e15b48ad872b2392091c0bb87c2814b2dd451f409787d207a4137809701da13048af828104da28fc79a87c51c2a009c0f84097812e07cc13e8f7f014a385a13ec3c5004e28fc3e1874d0f6609f48e789031e6a445450d8eeb028e3a6c2dc919123a509f651f87c307a638da137c1e904de025c7178f351f8909be7e38f351c6107a60f4826f04fe09f4140c07903cf33ec64e802703cd09fe04b827d80f209de2608c9f19fa35c401381470222475465c41f383e638f2137c1e904de09ce03c8d1c84df3ec404bc3e900f2025a0f4c48b07d200f4137801d0032087404b81e8843b087470b426f9f5e00f41f480971f6109b600e8f7c84d315ec8e0425f958e32a212ec29d052e0584867425b817208ca127cf351b79093602981991b81085603a8d3a839f07ec59641c9828e357c4c68d4a817302e40e781c8841f01e400d8214839f073c77d801b049d072e0e58cfc839f073c10780290499095e3b080e4849b3cd478a420f839e2014014820f004e3972107d1d7049a01e410784b1008235c400e8149197d073e01481ce849b0f8c22590cd00a2064c2c381371d72477a121c1ff02f107260e48243049a095c56c8efa84af090c8828e0e849b3c6c00d824c8487090c09d9105005237f2126c0791a3107260e48f1900f2006c68b41c981720724126824f80f233d2126c21323ae092e00c8e748393007401481c8848700a478d423fa20a38aa0e4c07919b502e605c81c9046735e40148d94833b06742574221a20a34ea044c089018908768e78903028e08720f9c4c11f0e009c6b88f35239e3a840a38fd323aa3bba0e5c0751c2d072603c81c882f305e454641c98392072c0f98cf51206473c79a81470032006c110813b003628fc00c87c31206051c3e28f35239e0f141f48233047e3994730845707c60674057423f828e08d68e9843d234908ce1e287b3070e10941f48eb11d5a0f8c05790a9231908be72b8ea723aa3bfa110ce631d5e4754790421d9cfa3b248ea8f7e83e707cc10ac071192d084634c90d4840b190c322838483e7006c0e741918252021462b8190839f01c46fe41c98392009c0f98f35239e240c0a3801d0052073a0f9c02903e507e60388c9e83eb15f43dd41f3803a01c464641d780e238920e7cca719be475465f41cd803a323205cc1cd039e02e403a8079147e1f0c0eb857f1a763cd48c683e31b79075e03a8079005228fc3e1874d03ae36020e7c1cd039e4a9463d41d7a33a34c20e7c07103ae009c014801d039d075e03881d719e9) (ReplayFast.packedGroup 6 0x67c1364099807e026406480ba81330f1426083ed0f861ecc3a680dd007e49bc85d826d0132006473e819f1cf100960128057070601bc05781ca819300640388c90817701c46ef40af91b61f143d685df078a07441e2803f02162b1c0f44025804a083c0128079007e01c46ee8019191902667b6819f00f233e2012c03f013202bc012801b011d02be04c803f1cbe01e400c8cdc8133026402b83830086025c01f83c51206472479a91f1028e1f2c3e187e10f6648ec21280af003602ec0128079197502ee1c180570086051c3e587e1084a02bc00d803f07d2009405d8079033e32d205dc1791d3502be8f8803f015e00645d181bd017601e467040bb8982032479080bb08ae0f8c2f184af0db63ca2064c079033e337a05dcf2108ae0f8c25786d10db64a5479440af9cca398c0cf8e608133015c1c18043015e177c46d87c520ae039405d8027013102ee01f8079194d02be01f801b003a07ba04cc07919ad025e04c809700e237c204bc0af013203c401f80b916d2040479a809723e2006405d8e50812f0e0c05c80f1020200f404c803f0192025c13740c9815e02e40788f3502022da404c803f003202ee1e28e4b1c8202ec2bc81ff0192394a080c09900f23322072c4f11a8902be0578099007e006400e8e42815f0264057807900e2322a057c0f10132014405c807919a208bc79a91f1199a06646694099815e026400c8071007e378a04cc0f1013202e45b48243037902e602b80b8815f02bc0388079192d02be04c80f1007e015c02f825b16d201e4057802700f22da41218ce2813301e4078809901ca0614080801903f104060808a8d00322cac3a8874d1a4a1edc3e190bb2476016c695842500f634b20c2c0e5013203c401f8185007e08fc01f83c5151a1d3c3a8874d0ec21edc3e1801b2176016c7318ea11d462da405d8f4301d23a6a072c0e5013203c4038801900a201e41098c9702022a3400c8b2b0ea21d343db87c32176016c0f9802719fd07ce0cc8bdd1a51039601f80e500f201c40f98dde81cb0fa404c854100f20e0c1d0821301e200fc0288a8d0ea21d343db87c32176016c0728e7f003a32ea072c05f033215fc8fc8bdd1d7a058c81b88931d390266078807101ca38ac072838300ae096c03c807107d2026471440e580ae096c8f680ff16d22a340a4874f0ec2039471f8f4281cb2a343a7876102920e0c02b825b00f247b407f8b6907d2026412a801901ca0b3c675425587d20e0c02b825b00f2026401f8e8e847f01c46f4422f8706333c56b8096843b1f0c02d40f1839603c401f8e77003208720e9cb89191d072e0e980f1047e473c22283c523921f1401f822f003246940e541d381e2074c11fc079007e09f20e9c213078a111402e80ff0982074c8e4422fa34a39f2084c10912a503c60788027007e007404740f1807e009c00e80f1026b01e40388c8881e300fc8e78079194903b671780751a39023e03c8cb2807f00fc09b805723da096a01fc0f1011e08fc01f80711c2100fe03c825500e20f148e487cd0eda1f1c3a087c520ae13040c7822f1c2e32442ef8fe5021615e48d28e03238210f409a8ded01da42cc0638147007e06042a3846284ab01c4648801b1bed08be1e28beb042603fc09480711bda13048e4844503a72e543e2408f81e20f14047823f03a6236c5a887c5028e05248d2843d23a63b0a0e9c22f03a6023c6bd91ed1e8603fc0948ee502922a343a787611c7d08be04780f11dfa006c10ec07919ed074e11f808f01e21fac5f581291e623b0c546874f0ea21d343b087b70f8642ec02d8f791ef603ec0748f72811f01e411f81d301e208bc1e291cf1e6a017c047821d1af647b4094810b1d6908be078808f04aa3cd448191cf028e08ba12ac0f11e6a240c8e7801b028e33e48ea8cc283a703c41e2823f23e201e40e9915f0252472479a91cf0f8609b4124c57f231a0f8c76241d380be023c5f58129239e074c661423f80ae0e0c02140f180f2023c02b83c50706010c11f80f1003a177c46d84ef176e2ecc3e287c320ae1eb43d98bb907020e1c28f8579234a165433686210fa503c611f80f1003a347a11fc0570706010c07883c523921f143d681ed03e3177c0e8c4ef0702415c0e841ed803a07e400e805f04ee3cd469240ab81562e120e8c57913524692078c0f103a201c400e8c9883a303c404783c5098247243e2801d17d6084c07f807103da0742078c7eb0706014402b804317623cd48f880f1042607c400e8d2083e347e4894863303ae007468d41d781f603d436440f1a3e23cd402891cf003a09b46608ccd037215fc1f180fb02f6335421e80f081eb0f8c14040ed9bee37b48498e02815f03b4644409796d20fa410591ed23ae2d8c07f8099012e02bc07a827d048607a207ac01d0276334c1218cee81db32941218ca8815f082c8eb8071015e324400c8dde815f01c410591d7003a009c64440979e8608fc04b801d003239f204bcd2b19a24674167814917cd010e03780ed04b6025c05780431b7d022610b85ba808728fc10a87c30e9a46a40a39115043e49bc3d98a9f03ca14a4402923b1436109428e85c70c92359c021850d01ea07c4104925110260dbc1b9866303ae15c481d8a4b01120a7a0f8cf8d028a19dc6de40f58c9202149088f8d208e3b641ff926a808719240f2856f0ada)) (q (ReplayFast.packedGroup 6 0x32601183e907063cd400380c903321d241ce89c7210e23e2064cec51e8202fe0fe800c817300c407880af137608345ee857f1cde00cc01180b9003e39ea05cc03100460fa41c18f3501723a0473c85e3029902e600f8030806701d40188025078a080c0118e1b1c06178c01940af8062027401180af01723d9a05dc57f1e6a02e47b98f7507c603ec8c6821d1ef502e6022857f11be3cd448187c3028e1d343d98249231a445450d80850766087c07e40af813a00c401180af003e39da057c57f0062008c46f8f35003e1f0c55f8e78813b01d404e409780ea025a04ed0f30061025e0188023003e377a02dc1270369010e5658a98800f15fc0c38006807f07f4897403383fa3b82018c02507d200cc02f8081006600c409d804301e2009401f89bb1b8100fe0188025252d00c601880b8806700941104031806200941278031015e010c40280f1004a00cc01f8d351b362f446cc83e700ea14a4474857918ee1f0c7a68d630032353c09f8156807f05dc00e803e8067016c0128d431b3a01d40e0403180b600c4021810d019200cc2f080ba806703c402d83e30062010c08680c90896122c0578025078a0fbc8fe80df0f8a1f0c10f84b120ae1d343d991a9151a2d3c91d8a1b028e109428e81350da2025c0ef918d0aea1eec0198da11ac6027409290db1b09027607881df0a520f141f787c30e9a46a40a3925b026614340894033878a0fbc3e187b3040a1f2c3f087c50f5a02bc2d6804308be03c401280bb00660da41b592511b1100ce1fe871b0d1a1a1c3de87bf0fae09ec40f83808063040401280bf1a7602bc021880501e2009401885e11b7e00cc06c8bd1013a368206cc02500ea036204ec7a9013a0ddc0ae403180863fac116807501e2016c4028025078a0fbc3e29057024600c40b78bb90a3a00747f89111024a36146d0857521b505be63a85f718e5048e0578025024502fe0128d3b00ea009405f816f1a9d02fe012807502f2009405f4031845a0f8c01981df24a20dcc1b780b5006104fe5928ed917e2440a080c05b008600941268d42815f02bc02d8043004a040409f8b511e6a051c0a48d991ad6009c4c68d56827f3cd46e74101815e150402d8043004a0fa41c1810d03e603245a889a5028e0524322818501c204040db898d1ac62f1409f41b7804a353c5df813e830b03c4012805b015e010c08681f301922ee428e8b51028e47f410f89a5084a04d437186e111b61f1482b8149041206144c6813904ca358c170857909de2a2c19f4185804a354c080c0271b2902be05780750a82016c01283e9070607a42ef88db0f8a415c08080e1256a31dc049c4ef0125040602d807503d2009495a80f10086009403a818502022c9409c88db0f8a1eb44028c77174e13bc1c081b71f1e101c1de86c1090d07a60128d9d0383007464141b78bbe2ee428e9110830b00940bcc02702df006463b41019a9e02fe00e8c7080b703c401280bf00b6010c22f80f1004a04042f1820d17ba368400e8f35190e06140ee8061801601840d441018a82016c021880501e200941f483830f2644e4589850f0a0e1aac0a68be30202113458d816f1aad05360cc839d138504060138d9880b703c4012805b017f355489c405b808620140788025078a083489c8b1317ba13a428785070d5625245de8d351a8e2c6c226805b0f8a1f0c3d687b3004e0e041c38d2f080e4a7a003c57f00aa1144096898d010a05ec0d08c5702d202fc05b8f1d2126001c0cb91650769010e1c1804323e202e40db8383008600941f481c11e6a04046e58dc711b62d443e1814903d235a2080c383008606dc1e291c90f861ecc50d851f040a48ec3e290571206053401281c11e6a04046e78bdf0bbe05e42bc91a503da11042154101836e0f148e487c30f66286c28e923b084a1d3488a821f239e00940e083e907c63fc408084db08ae1e442bc8d6e83d3115c08041c183d200940e041e98afe06dc1c1804301e200941e291c912063cd43e287c3029a1eb43d9923b1436081428f8179041a46341f1876317be13a41458d98836f009469d80251b760e0c021802503f247c46e1838300860f148e487c30f660e1c21283890a3a15041f4803d074a007400c87cb0fc21f142608025258e06dc0f484d31b82177c5c041e98a3a4b1c116838300860f148e487c50fca3fc40f441b78a3a4b1c11683e70982356c0fa85df1fe206da0fcc025252107d66ab917b1ab507ce2ef85e31bb507a601283c51b3a3684085928b03d106de82b87e51ab635748d2857925161a3c21e8d490b2a05642a281b7095d07b634a84ed0b2907a66c28b3d1ac5074610b8a7a839712cc236419d802a12520c2cdd1033237320bcc44303e905de0128214826b0f8c25783bd0b9d04363d4807b028e109460391a881fb1474935810d01f904063d9923b084a1d348d4814707c6067206ec0dd1c4903c612d802300c9039608e83c50e861d1c3a28917202e1f1449c858b16a9037603a8d14819300946e040bb804a371205cc0251b8502be0128d3a813317841f84097804a36fa047c51d071612ba037c57f106900fe63d8025804a02e41058b63012d0096012803f00de0074013808e80df01e4012803f02ee33da012c079007e015c1e28383004a01bc26083ed03961f0c06e874d0f66026401381ed003a04d493790bb196a) (ReplayFast.packedGroup 6 0x1b4407640e987be03a2076c3c710820fb2074c22d03423f6c25091b881cf128c1f040e587961d343ef8b61244d01be7c9806f1f2d038603c80218042008c88040219df600846ca40df9d663cba06cc3cb1a75032682c85c6817f00c47c540bb8f8a1f940e540b98afe0f8c5ce817a814f17242e383b70dba06b414f40a5842e3a92019c5ab23c64712018c57f000e27d4053805100f201c4109912923f218cc0198ad70a0e00c45d581c723ae2f7415c8f3d017232547108de11c4637bc065836b02fd00ce053821300e201e402880070afe02940188ebd23ae064c15c8f3d006602e600380b8814b029c0388007014a37ec0538071000e00a470640a5814e084c8fc8051225218cc4fa857f0a06071c03c800707060e7c0528ebd0fd62ddc269841d096a2de474280be814b001c7ac80a7042647e402891290c6627d42bf8503038e02ec26980071e7a01e41c1839f0a8216242d680a5176209d420e8e8516462de45a58b7b096a0be42f386ed16ca205c460882b10ee2df205fc0d91eb502960038f3d014e01e400e80071da6331c68782cf014902ee0038f3d014e084c8fc8051225218cc4fa857f0a06071c03c91d7057202e605f874f0ec23f5c00c8e8701d23912053c007014e36ba055c57f144d029e00392a2814b0f44055409d81ea426c894405b81ea06fa018c031000e3e7a022cd771d521fac0a481071e7a0b3c0734031806202ec02280570375011605d8007014e02ec04e80310046001c0228ebf0afe029479e805b0e861d348c6916d07c63d72052c007070604ac05c80a481770274018800701763d7c6d980510fd601e406440bb813a00c41e880070176364c3f58beb176203fc75f814904f2039a05dc0bb013a00c40dd80510fd603261098beb176244a48fc80ff0d0a18cc0eb8007017e1d3c3f28939003a344205fc00722da2a3476a40bb813a00c400380791b260f442bf80291aee083405d8f3d023e03243a787510f6e286c05f8db1087e12dc5ca40bf8afe02fc427800707c603ec2248db90da2130c1b592950d26152438c40c9800e46a48b68a8d028e36c46b283e31d263e3422440bf800e1d348c6916d07c636c205dc00700f20f441c180b9025629c46b2409d813a001c011801f1ce5027601880bb013a001c05f8051042644a48fc863303ae032406cce7319e61d4c7ae409d87a2001c05f809d0193009c00e8cae817f364c0138d508177001c03c8dae8157052407340a780463d7a052c0211df100c601880070046383403a801719e502761468a711d7d023e5b9914e80ef01540a180f280db0154036404d8e3e47da019cc95003637ea018c04d00f200c401940699c26007464d4059839a37da026c0311a7500fe05392a7015500ce03e80071c1a007464a403180ea001c03b80711b26007463c4025881a05aa006c29320b22642003c007002e00c2003c007017633d2003c03100460094003811b1e5d001e01280a50062001c0118033013a06f4103810f001a1d0c9328ec0806700c40038023078a0274019803f008a080402c874b0e8603942ea874d0f6644548d4821f028e3dc47b48f6f1d82115c7f883e30db6023a01fc03100463d9a019c0250062001c011858907d21bb42f084c50cfe136c3658b98804b029401f84e10062008c07881dd004a082492182650a0a143459c803301fe047494e918101a2033c0268b2518721abc309829f05aa0cfa026c0ff0be630f457d82d303c100ce0188007004600f41e2803300d203c40ee82090062001c0118f71040215e4409821f009900ce0198098814b00c400f80a4815f2e3c7b740a59b1e00c2026d00d222900fe018800701e207742c4802507d20e0c026803f01fe025c08d80e0812f082492e404d807e025c0188007004603c40ee80250a720d3408a811b1cf639a42ef88db16a21f140a382010af2415c876925a807f00c40038023040201643a287c511b63daa019d2b10f89001e01885ff100a00cc02680a501e226ec03a8007006200fc08d80af00463cca057c03111ca008c701403f900a00cc02680a501e226ec0188023007d029607889bb03ba00c41f48383004602bc1ce901318890136078820d00ea077401980070b5a20140188025070602942858baf151249cc3b1802310ca41dc8a081211afa478c135818b0a7e15bc2b6804924aa198c460824704620d8c1ae86df24224124860853d009a2972052c0070176029201fc007006200948f882031e6600fc3da40a5a3e2009410180a51ee900ce00385ad006203c41c191f10066007c7474033841a01d40ee850b175e2a240d58121240e42240c582470a7e08c42b68285156649ec3314007806220142ff80f1006200cc00380bf0192046c05d8c4f015e3cda064c033000e00c405d81151cfd02fe0198007006202ec08e8f788177008c018400781e20834018857f017639bc05f80070236040c0118eb4817f03c42bf820d1cde00c408d8115004639a205dc0f101fe077401883e90706047408a80bf019202ec939817520a102ee0188023017502e610680d103ba490c13280b8819300c40118a72817f03fc106807503ba00f45788de524e6490c13280d101da02e62878b39073a199400840af841a04e40af403380660c64018403381e208340ee80310afe02bc4dd8bdd1cde00cc01180b9000e032476380bf1e65))) (q (q (ReplayFast.packedGroup 6 0x2c4c4fa9221032a033430990790282021c0028263032e003c52740058042014428783df162606544fa84e70afe4884309876b0802028c1ef857f244208640028037035249fc11d86dd2371039e58f8b0b05ca2c52072ce0701c33a2c0138f6481bb430479e40d187be00bc05b805504a20332062c42f0189033602a80fc817f3e343c79020817b11548ac40b78c9a3f72056c2f905ce2cea04fc7390dae44d204ac3df045602b40e28fda8007000c9544083848e011e1168080806b002c0d4403396e22e6c5cb86fb16dd003e11591b90dba418a001c033006a27d4010820d09ce15fc444814300060304287800f017e0774041914f035242dc927906d008e016a041c57f0016016a007c0210182143c001803307be00d40569021028622241068081010607740074083a0da43042698a99152229dc17381bc808f214c4408173112d003e0b190210286222400780492182134c28d809f14ee0c1452e8afd1c11003e01e818f218210742698aa9148e2a1452e80950c524532001c03300420f7c01a80ad2042050c444857f244227d410680c10006003c0238081005e077406883db017a00ac930800b2225011e010820d13ea0f7c2bf9221015a000c85b8aad149e0a6411280b71e3a011c53181a5032e283c45988af110a15546aa80231ed5003e0b180cc8007000c007808324fe06a4131829f24c2444a066c9f50102034405e90c109a62292060d139004102f601c802a815b0084106805903ba0202015c29f149e02f41c9802b074d028e1d383928067067c019406d80da008c00f8e8080db32f46d0404583b6293c0be4033806a0f7c2bf922113ea0084273803302320514022806d0a1e3b3c138907b0512387430580f9086a3e342698a5b01c101b610685ab00da2eec0ed914080db05c42d540458066051408c803507be15fc91089f500420834273818f010200f40ee81a900b206c4007850f1d9e03dc70e8169083a02b405b90c109a619945478aa9148e2a1404a875a806706f402a83df0afe48844fa8021041a139c0428039014602fc01781dd21820164036826b04c601140cb8ecf053e03fc05085ab00661a140a380c12286184c33985cb043e03841e383ed0f8a1f0c3f2874d019a489c06e40e19b7a008c7b4406d87be008410681dd00b200bc0368055010a00e42bf922113ea0384072405984560162070c02103ba139c4fa83df0afe488410681b10a1e3b3c05480ff00aa06bc274808501c103968838b3121b903868609221080e40ac0809211028e039407083c707da1f343b6818281c303840c140e586d22cfc58840e18ed21db43d690bf07023dca054c085187602a205fc0350101028e01a8bac80b346e41ad8246808f0f7c2bf9221008e08ac0e240479bfe293c8124045810a015413582631d9e315c8b28a4f032e16aa01ac3df00ea08b47ed91b906ce00d407883df045a46e47ed807501cd00fe0cb8bbb0b5500d601083df045a46e47c68fdb06ce00d4106857f244227d40ac8fa902a6076c12383771e9e0b4457f84d723ee011401f8119028a381c28a403f804200d41ef857f244227d41168fdb1f5208340ed824706ee46e41b38f4f02a62bfc0ac86e7205600fa022c22d1fb60f7c8dc836702b247dc01a80750afe48847a08f45008e01140768ce8808f04640a28046808b0214051803f01fe101c23780171b15008602c80bf0042011404ec9f5013901160708059008a343202bcae315d20be4573404580b20084038801b1e1a37ec02287eb16ee03ec72d8f11033e032c75484c314d9011601089f500e2016400d8dfb1e1a084c02b80b917d63c3c1ea80e5008a0502072c05d1df2009c72d405981ca00c4010805901ea038466c821323ae03ba07ac05916120394010805901c200c4028819900e20ae410991f902c6006c6828cc51926054408640e58042201402c809d80a21dac1ef81990afe084c8fc922117ba43442998c1280b300840708031013a03943f5805919b203be00c8e5880b30084072809d01c201643f58ca7004e335a072c031013a039401080711bf2201405c8f351e11039640280210172038402c809d0212323466f802119ba12cc028876b087a0f7c2bf821317d647e407f8685019a1f8c0a780e480b3027401080e100a21dac21e807104262fac8fc80ff0d0a29ac7cc8058813b0084070803101de1fac04e801b0225027640280ef021e008410d80f50afe01441f1817b08a6488404e40f5804215fc028810f07c605ec07a80ef0436201407091f90d7e06fc29985c5093e0e9c1c8410f804203bc3f580e10062006c0878113995a009c678410f804203bc07dc0510ed60f7c5bb821b0afe44a48fc8c130d7e14b4299851681df03bc00d80fa821b331467281f7206e2fb205cc57f00a20f8c0bd80f50426488405c40bb8176254a084c071004104067c6878f05b502e605c810082070e9c81241018b4a41e480c405d82520172077c02101c2006c4028beb01fe01441ef857f2442084c3b59019032a169431986c9017201c4077802919f2324467b8109198503be80c85a50c6604a407782750052338c67c8c911956053c12c81f7159903a61ef822d01d23f6c8dc836723ed03f6767876a81f700c40708d0281e70f7c845822d15e603a47ed91b906ce03c60b280c107c103b621f84b307be08b47ed91b9028e) (ReplayFast.packedGroup 6 0x4023800d0afe000c39080050ec617148dc84e5047206aa002c00d000600c400080470e420a3c010820d0d4a1ae42bf904300660edc00a8005001a00c40008037008e1c842bf9043076e00cc010837706e208343528b1b047a443c2e3819d09ca021c0474003804244e4010820d000601d40154003804200c40008037008e083400686a50d721adc04081dd048e08ac11487ff000a361c58d8003073a416403b80110012003a006c0310002011c010800d051e00d48af832d00f244e412283a1004a0de402482870021005601b83a10006002e809801115de2c6c14381890016005201ac00d0062000401b8047004200d41f380530afe083411682bf01c6172c12291f7036215fc283850f00b500d601a83e3001a000402380210afe083415f803b03ba08f407185c909ca06a201dc0350062000401b8047001a0a3c01083a1000600ec1228aec807715fc283850f00b6271c4e190870a9223e403589be806b003402380210afe083404081dd006a1d8c0d882bf01c500d601081dd041a00340008047004a47dc07181a909ca08f42e3403380d608e42e3400d818200c40008037008e00842bf85070a1e003402d80350066414c03581dd0742271c00184a9138500ce0108031000200dc02385a10a0e143c0068035048e08a41ce8032801b00c400080470042168400681dd048e08a41ce81dd00f200ca006c0310002011c01083a1008a414c035804d258e003423e915f010100360188001008e00841d0804520a601ac02686ab258e07542bf8043052a0a5c006822b00760edc2e3817d06ce094c33d8f9715be2b6c38a8ae0809b135c25a8b6716fe2e045c185490e223e72022c001074200c402385a10106091c115822920b201143ff8049002220740078ce5003a3cb2024cd07003a3d4a022c031000201c40108b09158e135c25a81630b622fe456f4043800201ac8fb823b0b8d003e0738057001e152c5af82ed169900de4028c50806b15fc028805a8067407c008800280570004963806b01050096149835b06ae0322005c087229d002655982bd010e443c0cb400597a6008c61640039b52008c7a940018042000400183d707be14b475d86730afe2644910850b09ce001411286db214a15b48ad862b22ee2c9c309400587be15fc29689911d764884285914709ce47dc0268af70e4246fc04f81e3214a10bc1cb400380022a240104001800a138400080030332001401080470d6e1d2436183df211640dc35586bd0012014c225802f016e139c309842d230611fc23c8417094e42dc3ee8bbb13f63d141068a6680070f7c002802f016e0084000908b09ce15fc1068b0900ea07745d491391626000c5ee824702c6143c35590d109b2184c004800b004a49848a780cf0189009600581a9057648e2001c3df0afe0834584913924420afc5ee850f06f2076c00140058002027407980808007139c14182b7089a00d43b5400180420f7c0018001005e02dc00280250056077410b857f036202248a09089061e107475b80bd23062af2015c02103a2136c0158021042e0294010907f00f2478c01940258042000c00280250002077410b81b1011242242d54025800200ac1ef80210006085c02c8001004a00ae0ee8020804b008400080050006022410b907f083a04841ef802f016e029414f9141036200dc0e884b509ae00942d586ad0666360c55e915f08b200aa012c0050042000c10b907f07be139c2178024805714d402188091f7d00161ef8001005e02dc010800300560774002402b804200040ee8003008a0dbc015403d807a384c0a48ec4807b053c0a58dec80570084001821716e6000493384b50a1e011433084d709ce03441ef802f016e00f40c7857f00f201d41b981b31626058c2c0832d038600ac20e853514ca2ad45478abb156e1bdc08b4045804200040ee80210006085c5b9800107be407c02c802109ce143c0688045042e499c1ef802f016e15fc02386ad1b062c6c0e1829f085e0e4c045802f00ea058c02480c4808f2c4c0104045805e085c1ef828516da098400582c9008a1dac356845d08023e6a002c2170afe499c0028061089d011610b81a90672002c17086810ed500ce1ef802f016e00840ee8247012a498421885c3044900962bf92210b561afc583400588a63fea000c0050006008427383df0afe27d491081b322722c6c287842d00b600040514005800a0084001821716e60f7c2bf81b30b0204f2002c0210006085c5b984d10042139c1ef857f244227d489c850f019a2c4c3428003042e2dcc074800500a2457c3f5876b01fe10f401280e501c200cc7738e991f920764691403388e2405c3e4923712a601a2012c02113ea0f7c2bf92212272000c0d98b1b000a01443b5843d1626457c07f87eb09ce143c066868509d2085c5b980e90cbe0094201857f07be304c0b1803323ee01640be838f0cf62b7a012c4c5097a0092002c02107be15fc91089f52272000c0d98b1b042e2dcc023806d010e0f7c2bf922113ea008404a8005008a49fc000842f0205011e01b802113ea0f7c2bf92212272000c0d98b1b13f61dac201804587be15fc91089f5004202540228004806f008489c850f0006085c5b9865e800b011c9284003800601e400240259d0e3e9c0128f5c801f02b45b5400580420304287800322be014427383df0afe)) (q (ReplayFast.packedGroup 6 0xde3a6806323260722010c00300f2000c03a8045000e01a469b4005800a0082015c2951465006e07f8c57111100261118008802701e4001400b89763da2001c0030026002c5d580408017002c68a804b006e0f2c005801b00860fb43e28029004e1f0c009804100be15e48d28b91087a3ffc65a8cdf025e00aa00dc0130096010401b83cb0016006c26083ed0f8a009c01480530af24704028805500af1eb40f84055999e32dc097805a80a700dc1e5800b09820fb43e287ad0052009c0098041239e01440b38ac7194901460058cda806f00dc0058c968097006c0058d16808712ec2608d1a8073114402a812d010a315c01c92bd1fb2434c14f401b803601040218be90025010e005804100261fac02183c9006e0fb4013828d1966329454f8c888087130468a403780e2010200dc00b00dd00666a9840d1b75004e00980410032002c001813123da4a6a00cc0070026002c1f489f5008200dc0008019003633040e98ce51e823d0c1e5803319d602346548579075d006e6648071020a010c1f48001193e326c1e38447155d006601b89f50016004c0208ce700a2064c2ba83e9000201c4003804b198a322c668801b079607fc66a80990bc20062025c071009500ee167803a8097041464b8043859e0f2c01dc14904ae1d3c8c9401b88960f8c12e84cb00f61ea436d8431085a0584549801a806f002c0208cc919ce01c408282cf192e05240448d188027002c68a804100a6002c001801300e200ec260804300960fa400080370982009c91b90eb00d9012e1f480010e25010e03990bd07d2000401b83cb023e017491b8147046a1f1201bc037193500ee001800b00a601040098cb108ae0f8c0c840138082002c03880590026010c0258d2b19de349c01d8ca08097015c5aa87c30096074c0358f4080970184035804b1a49015e2ea80568027000c00580530082001c22b80671a120f740c8801280cf0164001800b00a6010403381bd004e012c65c406788ae4754878815b05b6475409480852056458a030c04b193d017626091c90f8a1f343f2876d0302031c84b8407250e240c64f405980a60104001800b04260174658404180160104001405780ce327a029c00b00b2015c6658ce9059e014c1f4807119320f2c0a480891a4200040308d1e81132f9c846405780b2002c1f480710112000408881bd1992130402b408980163324005805900e2014c0de8089239e3282044c445079222ea02cc00b0006022c001800b00b20fa400080890982008c63a80571905016602c808b804631f202cc0590113008c6394059898201640118c8480b30f241f682690f89014e0dc8ce9020a332a020c02318f5006e1ac873480331a44803400b803a000a002c007005235d2001ccf5008e01640298005251e016403880511ece023c0018e150bbe025400d8df704162da45b1808b1c0637b41678b1880070f7c00183cb0112082c5b48b63003239a40308e4280070fa40008137175647b4020800b01b601041f483a70006037c5ae409583f607fc6fb8b691c05023e4fa928f00b200147b383e90002092c046c52d07be014409b91d71756090411b906b016a171c1de85871d7249e48ef85ef0e3e0c52045c0d322de113a030d1930bee1d3a02cd28f00e24a3c00280591ece092c09b8bab17d647b47a18f8700c2385a02ccf6700b2092a044c01b03dd016609b91ed1c1e3dbc02c8efa810f45e46c440839a9a45e46ae4081899640bc1334057820e111402b4077892e173a035c74d00d501ce1f480011a2d01be1f480011a31019e2ea80671a4901b66548cb5153a32e2035c14f17220eac91340698baa089a008c7c30e9a004202bc057042101860588f0080970f2491440058096001403883c91c1e00443a687c3239101660fd8072800b33d400d800480af0b3c0754005800a3dbc029c3e900a500164fa804b00e2001c02b8f6f00b200147a84031965219dc04690df22820b5c95640059df6383c563806100620f8c002403183be082c22f803101aa107454380191cd22ffc34c81ff149a481c0c640618b120184105845700a2021409490b321e2315c01c815505b617ec3048b8d0a2241da030cf6b0796042c0f3405b88ae42cc84982c3012d016670791cf1d81015e0388f691e6a383a029c0011ed9013613282171db204ac02681e10c1e3b3c16986bf067d013613280a8805700ac9354043878e010a024c3cb078e34fa023c0071ea101160038dac80870f2c71c403ba32e2a7201bc43f078e462a01ac2231ab100ce2ef87928063032c73a402b98ae26c4849402583ca013a010c0071b2100560038da48027009c65d4011844648ca007c0f701f20c6c86f400d9ea2009c7414001800202ac010400ba2de02fa004c1fb02d9001602a81a2800749247de40018062000401b8047001a1a9435c80210afe08340018051182a01e41d080490012002c1478004801300840008003006200dc023800d0d6e1ae42bf8c1522be014435286ed0d0a066c03581db03aa08ec90280b50ffe1724053927f16360ecc85181a70282450c7c88f8b080e02ec0374005806200040018079004200dc023800d0d6e1ae405c857f182a01241d0915f00a2083435282470016404c11582290e521c740098b1b0ffe410c2d883b301ba003c55980a1057a021c20292610186065a001c021041a) (q (ReplayFast.packedGroup 5 0x48448247043e00ac4e991fb01ae00fc56e802524f63d5a008c00d0046004200ac005100a000c08e811b0be629cc61e804d1e6100460088f6a801b0064002800f041a142c8f18a89000607746be8121175e26ec03c90c7001a49cc00a8399004a00242fc809b003627fc550400d800a003c1068a89000607745d7805f07d2000484482470056274c06b80250019006600180791b7e004600891f280270fa40008f6e801f003c011800f00523bd4001400f80ca003a004c003073200bc40281eb22e2013a002c0090046000c03c80051b8100267b68005800a008c00480b30005002600280230006004c00280190042001400181dd07963dac2ef82010e963d9c00f8e75001206f408d803b200247ac7604021800a008c0328004803328dc0574013800a008c0234005800601e40018075000a006469d8021002a004c0014021829e12ec8478b0e802728dc6e14005802600d40018075000a012401092af07d61f146df8005001e36f400180750092015c0198d3c8043000c03a8005009236f425d83eb0f8a415c6df8003046607740078075004e008400480930f2634ca010c0331a5d00660028dbc801f004c6ca400d800e0032002c013000a000c03a801507ba28dc1cc83950a3a34ec6e185d5044616fa002c005218e36540078021079648dc3e280571b7d003e6ca8005218e08cc003800300ea34f46e48da7079648dc2ef84ef001e1f143e184070032415c3a691931ad225c476c85750122362a010c2150005003e27783810f5e1f1c06c800e800b000c03c8004801f177c1f74005800601d469d80050006005451b8dbf079600840028d950006005451b802f07c602dc0ee88050896177c2778d59004e0fbc10f87c50f86415c3d6874d0702464c0318407028e1ea401b820900123524099925b001e00c493c84891426137c03b4037810600e40498d608043000c0028d95002a28dc01080358bbe36fa010c00300ea34ec1e583ef004e00a401b87c2800b00845d58dc3004200141048003100a005401783dd016e00d4012839921320e5421684310a6214ac357804101ae0a7c09c826506de0d02020c1dd00ea0dcc4e99250806b0084002800300ea36540ee80091b7e009c01a8d2e801304e404b40059b86000c01088050012001401783dd0732426405b8395085a10c4298852b0d5e02046ca8d7909ee371426281ce8013000c03a91011ae634d40048d9a8043000c03c8dc3000601d4010802f07ba02dc40285d500820e6484c8395086214c40de8d3b03fe088c52b880b010e15dc6e28685010101066ca800300ea010c02084ef00d23502021cd8d006a34ca020c1ff1019) (ReplayFast.packedGroup 3 0x18017000a000403e8d94800b0074001c00500fe000c0118cf4800b000c01180008007001c0018004800f01fc03e8c7a800701e4001400180023d62002c0011a19000e6d78001800601e403a8001000a008c69d4005800601d47078001800a008c0004005800a001c0094001800601e41f480050002370c003c00d0046003c001800500f2003400889bb002a083428591e303ba35f487781210ec62ebc544805f100a001c9399077008e0e6401280090ae626b42c2802d13fe05d41238ac50dbe002c01e8a5c800f003c001800500220774106850b228221b48778baf1512001c1e5805f07d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31648 : (runProg 6 (evenMask 217) (s31648,get4 s31648 0) p31648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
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
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h16 h21 h24 h36 h38 h44 h72 h85 h88 h98 h102 h108 h120
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u80 := (R u16 Z777 16)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31648 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3780,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1105 21),Z4664,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u121 Z2102 121),Z6198,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2934 121),Z7094,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4122,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u27 Z1377 27),Z5115,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2376 u102 102),Z6727,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3150 121),(R Z7256 u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z672 16),Z4288,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1515,(R Z5408 u120 120),Z1515,Z1515⟩,⟨Z2567,(R Z6847 u98 98),Z2567,Z2567⟩,⟨Z3274,(R Z7528 u98 98),Z3274,Z3274⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4492,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R Z5770 u36 36) u120 120),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u101 Z2732 101),Z6957,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3564,(R Z7761 u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3837,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u21 Z1160 21),Z4700,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2168 u98 98),(R (R Z6373 u44 44) u108 108),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2952 57),Z7147,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z504,Z4156,Z504,Z504⟩,⟨Z1394,(R Z5150 u36 36),Z1394,Z1394⟩,⟨Z2424,Z6746,Z2424,Z2424⟩,⟨Z3182,Z7290,Z3182,Z3182⟩⟩,⟨⟨Z688,Z4336,Z688,Z688⟩,⟨Z1536,Z5462,Z1536,Z1536⟩,⟨Z2600,Z6872,Z2600,Z2600⟩,⟨Z3294,Z7558,Z3294,Z3294⟩⟩,⟨⟨Z920,Z4532,Z920,Z920⟩,⟨(R Z1867 u98 98),Z5854,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2797,(R Z7000 u98 98),Z2797,Z2797⟩,⟨Z3615,(R (R Z7798 u44 44) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3879,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z4907,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u37 Z2281 37),(R Z6552 u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7177,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4194,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1427 91),Z5181,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u16 Z2450 16),Z6768,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3203,(R (R (R Z7355 u44 44) u98 98) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R Z720 u80 80),Z4376,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1552,(R Z5598 u36 36),Z1552,Z1552⟩,⟨Z2647,Z6897,Z2647,Z2647⟩,⟨Z3353,(R (R Z7713 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u91 Z977 91),(R Z4572 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1903 101),Z6034,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2830,(R (R Z7019 u44 44) u108 108),Z2830,Z2830⟩,⟨Z3670,(R (R Z7830 u44 44) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u8 8),Z4074,(R (R (R Z321 u3 3) u5 5) u8 8),(R (R (R Z321 u3 3) u5 5) u8 8)⟩,⟨Z1344,(R Z5078 u36 36),Z1344,Z1344⟩,⟨Z2335,(R (R Z6644 u44 44) u108 108),Z2335,Z2335⟩,⟨Z3100,Z7210,Z3100,Z3100⟩⟩,⟨⟨Z628,(R Z4240 u120 120),Z628,Z628⟩,⟨(R Z1499 u85 85),(R (R Z5273 u36 36) u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2519 121),Z6804,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3251,(R (R Z7382 u44 44) u108 108),Z3251,Z3251⟩⟩,⟨⟨(R Z771 u80 80),Z4444,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1592 91),Z5696,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2683,Z6921,Z2683,Z2683⟩,⟨Z3443,(R Z7745 u98 98),Z3443,Z3443⟩⟩,⟨⟨Z1029,Z4620,Z1029,Z1029⟩,⟨(R u101 Z1997 101),Z6082,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2873,Z7045,Z2873,Z2873⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3789,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1132 88),Z4672,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2122,Z6222,Z2122,Z2122⟩,⟨(R u121 Z2939 121),Z7124,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4130,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1381 91),(R Z5123 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2381 u102 102),Z6731,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3166,Z7270,Z3166,Z3166⟩⟩,⟨⟨Z676,(R Z4300 u120 120),Z676,Z676⟩,⟨Z1519,Z5432,Z1519,Z1519⟩,⟨Z2578,Z6854,Z2578,Z2578⟩,⟨Z3278,Z7534,Z3278,Z3278⟩⟩,⟨⟨(R u65 Z859 65),Z4502,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u36 36),(R (R Z5779 u36 36) u120 120),(R (R (R Z1788 u3 3) u33 33) u36 36),(R (R (R Z1788 u3 3) u33 33) u36 36)⟩,⟨Z2753,(R (R Z6985 u44 44) u108 108),Z2753,Z2753⟩,⟨Z3570,(R Z7768 u98 98),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3859,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u88 Z1181 88),(R Z4712 u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2188,(R (R Z6506 u44 44) u108 108),Z2188,Z2188⟩,⟨(R u57 Z2956 57),(R (R Z7154 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z510 u66 66),Z4166,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u27 Z1398 27),Z5158,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2431,Z6753,Z2431,Z2431⟩,⟨Z3188,Z7312,Z3188,Z3188⟩⟩,⟨⟨Z702,Z4348,Z702,Z702⟩,⟨Z1540,Z5474,Z1540,Z1540⟩,⟨Z2621,Z6877,Z2621,Z2621⟩,⟨Z3302,Z7565,Z3302,Z3302⟩⟩,⟨⟨(R Z930 u66 66),Z4542,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u37 Z1879 37),Z5958,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2804 u102 102),Z7005,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3620,Z7810,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3884,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4915,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2299,(R Z6560 u98 98),Z2299,Z2299⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7182,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z570 16),Z4206,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1446,Z5190,Z1446,Z1446⟩,⟨Z2463,(R (R Z6772 u44 44) u108 108),Z2463,Z2463⟩,⟨Z3207,(R Z7359 u98 98),Z3207,Z3207⟩⟩,⟨⟨(R u16 Z726 16),Z4398,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1560 27),Z5607,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2652,Z6901,Z2652,Z2652⟩,⟨Z3378,Z7720,Z3378,Z3378⟩⟩,⟨⟨Z989,(R Z4580 u36 36),Z989,Z989⟩,⟨(R u37 Z1961 37),Z6057,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2855 u120 120),Z7023,(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3692,Z7836,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),(R Z4084 u36 36),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1352,Z5085,Z1352,Z1352⟩,⟨Z2345,Z6689,Z2345,Z2345⟩,⟨Z3105,(R Z7238 u98 98),Z3105,Z3105⟩⟩,⟨⟨(R Z642 u5 5),Z4250,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1503,(R Z5363 u36 36),Z1503,Z1503⟩,⟨Z2541,Z6833,Z2541,Z2541⟩,⟨Z3262,Z7388,Z3262,Z3262⟩⟩,⟨⟨(R Z775 u80 80),(R Z4456 u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1606,(R Z5711 u36 36),Z1606,Z1606⟩,⟨Z2693,Z6926,Z2693,Z2693⟩,⟨Z3470,(R (R (R Z7749 u44 44) u98 98) u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u88 Z1034 88),Z4632,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2011,Z6106,Z2011,Z2011⟩,⟨(R Z2884 u24 24),Z7050,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1136 88),(R Z4680 u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z2140 u44 44),(R Z6256 u98 98),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2944 121),(R Z7131 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z471,Z4140,Z471,Z471⟩,⟨(R u91 Z1385 91),Z5131,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2392,(R Z6738 u98 98),Z2392,Z2392⟩,⟨Z3173,(R (R Z7275 u44 44) u108 108),Z3173,Z3173⟩⟩,⟨⟨Z680,Z4316,Z680,Z680⟩,⟨Z1528,Z5441,Z1528,Z1528⟩,⟨(R Z2588 u98 98),Z6858,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3282,Z7545,Z3282,Z3282⟩⟩,⟨⟨Z894,Z4510,Z894,Z894⟩,⟨Z1812,Z5805,Z1812,Z1812⟩,⟨Z2768,(R Z6992 u98 98),Z2768,Z2768⟩,⟨Z3577,(R (R Z7776 u44 44) u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3863,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1200 u85 85),(R Z4720 u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2214,(R Z6540 u98 98),Z2214,Z2214⟩,⟨(R u121 Z2976 121),Z7160,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4176 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1402 27),Z5171,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2435,(R (R Z6757 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3195,Z7318,Z3195,Z3195⟩⟩,⟨⟨Z706,Z4358,Z706,Z706⟩,⟨Z1544,Z5491,Z1544,Z1544⟩,⟨Z2630,Z6887,Z2630,Z2630⟩,⟨(R Z3311 u120 120),(R Z7691 u98 98),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R Z935 u66 66),Z4550,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u101 Z1894 101),(R (R Z6002 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2810,Z7011,Z2810,Z2810⟩,⟨Z3637,(R (R Z7820 u44 44) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3891,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4988,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2311 101),Z6570,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3073 u44 44),Z7186,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z605,(R Z4216 u36 36),Z605,Z605⟩,⟨Z1470,Z5214,Z1470,Z1470⟩,⟨(R Z2482 u108 108),Z6776,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3211,Z7369,Z3211,Z3211⟩⟩,⟨⟨Z739,Z4412,Z739,Z739⟩,⟨(R u27 Z1571 27),Z5635,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2660,Z6909,Z2660,Z2660⟩,⟨Z3385,(R (R (R Z7734 u44 44) u98 98) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z1014 u24 24),Z4596,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u37 Z1971 37),(R Z6064 u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2860,Z7030,Z2860,Z2860⟩,⟨Z3713,Z7844,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u88 (R u72 Z382 72) 88),Z4098,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1356,Z5091,Z1356,Z1356⟩,⟨(R Z2353 u38 38),Z6714,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3118 57),Z7246,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z656,Z4264,Z656,Z656⟩,⟨Z1507,(R (R Z5378 u36 36) u120 120),Z1507,Z1507⟩,⟨Z2554,(R Z6839 u98 98),Z2554,Z2554⟩,⟨Z3266,(R Z7512 u98 98),Z3266,Z3266⟩⟩,⟨⟨(R u16 Z781 16),Z4470,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u88 Z1641 88),Z5735,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R Z2698 u120 120),Z6948,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3509,(R (R (R Z7753 u44 44) u98 98) u108 108),Z3509,Z3509⟩⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z4644,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6134,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2924 57),(R (R Z7061 u44 44) u108 108),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3829,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1140,Z4688,Z1140,Z1140⟩,⟨Z2162,Z6360,Z2162,Z2162⟩,⟨(R u57 Z2948 57),(R Z7135 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z488,Z4148,Z488,Z488⟩,⟨(R u91 Z1390 91),Z5141,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2415,Z6742,Z2415,Z2415⟩,⟨Z3178,Z7282,Z3178,Z3178⟩⟩,⟨⟨(R u16 Z684 16),Z4324,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1532,(R Z5450 u120 120),Z1532,Z1532⟩,⟨(R Z2592 u98 98),(R (R Z6867 u44 44) u108 108),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3287,(R (R Z7549 u44 44) u108 108),Z3287,Z3287⟩⟩,⟨⟨Z901,Z4524,Z901,Z901⟩,⟨Z1854,(R Z5848 u120 120),Z1854,Z1854⟩,⟨(R Z2777 u38 38),(R Z6996 u98 98),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3599,Z7787,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1232 88),Z4728,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z2221 u108 108),(R (R (R Z6544 u44 44) u98 98) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2980 121),Z7165,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4184,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1422 91),Z5176,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2443,Z6761,Z2443,Z2443⟩,⟨Z3199,Z7347,Z3199,Z3199⟩⟩,⟨⟨Z716,Z4366,Z716,Z716⟩,⟨Z1548,Z5591,Z1548,Z1548⟩,⟨Z2642,Z6893,Z2642,Z2642⟩,⟨(R Z3316 u120 120),(R Z7696 u98 98),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u27 Z954 27),(R Z4564 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1898 101),Z6018,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2819,Z7015,Z2819,Z2819⟩,⟨Z3651,(R (R Z7825 u44 44) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4060,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1324,Z5061,Z1324,Z1324⟩,⟨(R u101 Z2320 101),(R (R Z6634 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3077 u44 44),Z7206,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4228,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1494 u85 85),(R Z5248 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6797,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3240,(R (R Z7378 u44 44) u108 108),Z3240,Z3240⟩⟩,⟨⟨Z765,Z4424,Z765,Z765⟩,⟨(R u91 Z1585 91),(R Z5659 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2676,Z6913,Z2676,Z2676⟩,⟨Z3432,(R (R (R Z7741 u44 44) u98 98) u108 108),Z3432,Z3432⟩⟩,⟨⟨Z1019,(R Z4608 u120 120),Z1019,Z1019⟩,⟨(R u101 Z1985 101),(R (R Z6075 u44 44) u108 108),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2865,Z7034,Z2865,Z2865⟩,Z3721⟩⟩,⟨⟨⟨(R u88 (R u72 Z391 72) 88),(R Z4108 u120 120),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u27 Z1364 27),Z5096,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2367,Z6723,Z2367,Z2367⟩,⟨(R u121 Z3138 121),(R Z7252 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z668,(R Z4274 u36 36),Z668,Z668⟩,⟨Z1511,Z5401,Z1511,Z1511⟩,⟨Z2562,(R Z6843 u98 98),Z2562,Z2562⟩,⟨Z3270,(R Z7523 u98 98),Z3270,Z3270⟩⟩,⟨⟨(R u16 Z789 16),Z4484,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1655 u80 80),(R Z5754 u36 36),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6952 u44 44) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3517,(R Z7757 u98 98),Z3517,Z3517⟩⟩,⟨⟨(R u21 Z1101 21),Z4656,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u57 Z2067 57),Z6178,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2930 121),Z7086,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1112,Z4666,Z1112,Z1112⟩,⟨(R u121 Z2109 121),(R (R Z6206 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2935 121),(R Z7118 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4124,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1378 91),Z5116,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2377 u102 102),Z6728,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3155,(R (R Z7258 u44 44) u108 108),Z3155,Z3155⟩⟩,⟨⟨(R u16 Z673 16),Z4290,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1516,Z5409,Z1516,Z1516⟩,⟨Z2568,(R (R Z6849 u44 44) u108 108),Z2568,Z2568⟩,⟨Z3275,(R Z7529 u98 98),Z3275,Z3275⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4496,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1765,(R Z5771 u36 36),Z1765,Z1765⟩,⟨(R u101 Z2734 101),Z6958,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3566,(R Z7763 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3840,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u21 Z1164 21),Z4704,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6374 u44 44) u108 108),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2953 57),Z7151,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z506 u66 66),Z4160,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u27 Z1395 27),(R Z5151 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2427,Z6747,Z2427,Z2427⟩,⟨Z3184,Z7291,Z3184,Z3184⟩⟩,⟨⟨Z689,Z4342,Z689,Z689⟩,⟨Z1537,(R Z5464 u36 36),Z1537,Z1537⟩,⟨Z2606,Z6873,Z2606,Z2606⟩,⟨Z3296,Z7559,Z3296,Z3296⟩⟩,⟨⟨Z922,Z4536,Z922,Z922⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5857 u120 120),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7001,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3616,(R (R Z7800 u44 44) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3880,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4908,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u37 Z2284 37),(R Z6554 u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7178 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4196,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1428 91),(R Z5187 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u16 Z2451 16),(R Z6769 u98 98),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3204,(R Z7356 u98 98),Z3204,Z3204⟩⟩,⟨⟨(R Z721 u80 80),Z4380,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1554 27),Z5599,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2648,Z6898,Z2648,Z2648⟩,⟨Z3372,(R (R Z7715 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4574 u36 36) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u101 Z1904 101) u102 102),Z6036,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2850,(R (R Z7020 u44 44) u108 108),Z2850,Z2850⟩,⟨Z3689,(R (R Z7831 u44 44) u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),Z4076,(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨Z1347,Z5079,Z1347,Z1347⟩,⟨Z2339,(R (R Z6645 u44 44) u108 108),Z2339,Z2339⟩,⟨(R Z3101 u108 108),Z7212,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z634,Z4244,Z634,Z634⟩,⟨Z1500,(R Z5317 u36 36),Z1500,Z1500⟩,⟨(R u121 Z2523 121),(R Z6829 u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3257,Z7384,Z3257,Z3257⟩⟩,⟨⟨(R Z772 u80 80),Z4446,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1596 91),(R Z5704 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2687,(R Z6922 u98 98),Z2687,Z2687⟩,⟨Z3446,(R Z7746 u98 98),Z3446,Z3446⟩⟩,⟨⟨Z1030,Z4624,Z1030,Z1030⟩,⟨(R u101 Z1998 101),Z6084,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2876,(R (R Z7046 u44 44) u108 108),Z2876,Z2876⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3810,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1133 88),Z4674,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2134,Z6224,Z2134,Z2134⟩,⟨(R u121 Z2940 121),Z7127,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4132,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1382 91),Z5124,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2382,Z6732,Z2382,Z2382⟩,⟨Z3167,Z7271,Z3167,Z3167⟩⟩,⟨⟨Z677,Z4304,Z677,Z677⟩,⟨Z1520,(R Z5433 u36 36),Z1520,Z1520⟩,⟨Z2580,Z6855,Z2580,Z2580⟩,⟨Z3279,Z7538,Z3279,Z3279⟩⟩,⟨⟨(R u65 Z866 65),Z4504,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1791 u3 3) u33 33),(R Z5780 u36 36),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨Z2755,Z6986,Z2755,Z2755⟩,⟨Z3572,(R (R Z7769 u44 44) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1183 88),(R Z4714 u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z2193 u44 44),Z6528,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2973 121),(R (R Z7155 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z511 u66 66),Z4168,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u27 Z1399 27),Z5159,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2432,(R Z6754 u98 98),Z2432,Z2432⟩,⟨Z3192,(R (R Z7313 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨Z703,Z4352,Z703,Z703⟩,⟨Z1541,Z5479,Z1541,Z1541⟩,⟨Z2623,Z6881,Z2623,Z2623⟩,⟨Z3303,Z7566,Z3303,Z3303⟩⟩,⟨⟨(R Z932 u66 66),Z4544,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u37 Z1880 37),Z5962,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7006,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨Z3632,Z7812,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3885,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4918,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2304 101),(R Z6561 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7183,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z576 16),Z4208,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1447,Z5191,Z1447,Z1447⟩,⟨Z2464,Z6773,Z2464,Z2464⟩,⟨Z3208,(R Z7360 u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u16 Z728 16),Z4400,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1564 27),(R Z5608 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2654,Z6903,Z2654,Z2654⟩,⟨Z3380,Z7721,Z3380,Z3380⟩⟩,⟨⟨(R Z1011 u24 24),(R Z4584 u36 36),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u37 Z1962 37),Z6059,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2856 u120 120),Z7024,(R Z2856 u120 120),(R Z2856 u120 120)⟩,⟨Z3694,Z7837,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u72 Z335 72),Z4088,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1353,Z5086,Z1353,Z1353⟩,⟨Z2348,Z6691,Z2348,Z2348⟩,⟨(R u57 Z3106 57),(R (R Z7241 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4252,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1504,(R Z5375 u36 36),Z1504,Z1504⟩,⟨Z2547,Z6835,Z2547,Z2547⟩,⟨Z3263,Z7389,Z3263,Z3263⟩⟩,⟨⟨Z776,Z4460,Z776,Z776⟩,⟨(R u16 Z1622 16),(R (R Z5713 u36 36) u120 120),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R Z2694 u120 120),Z6927,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3472,(R (R (R Z7750 u44 44) u98 98) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z1035,(R Z4636 u120 120),Z1035,Z1035⟩,⟨(R (R Z2032 u36 36) u38 38),Z6114,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u57 Z2915 57),Z7052,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1137 88),Z4682,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z2141 u44 44),(R (R Z6266 u44 44) u108 108),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2945 121),(R Z7132 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z472,Z4142,Z472,Z472⟩,⟨(R u91 Z1387 91),Z5135,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2401,Z6739,Z2401,Z2401⟩,⟨Z3174,(R (R Z7277 u44 44) u108 108),Z3174,Z3174⟩⟩,⟨⟨Z681,Z4318,Z681,Z681⟩,⟨Z1529,Z5443,Z1529,Z1529⟩,⟨Z2589,Z6862,Z2589,Z2589⟩,⟨Z3283,(R (R Z7546 u44 44) u108 108),Z3283,Z3283⟩⟩,⟨⟨(R u2 Z895 2),Z4512,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1813,Z5829,Z1813,Z1813⟩,⟨Z2771,(R Z6993 u98 98),Z2771,Z2771⟩,⟨Z3579,(R (R Z7777 u44 44) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1228 88),Z4722,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2217 u108 108),(R (R (R Z6541 u44 44) u98 98) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2977 121),Z7162,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4178,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1403 27),Z5172,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2437,Z6758,Z2437,Z2437⟩,⟨Z3196,Z7319,Z3196,Z3196⟩⟩,⟨⟨Z707,Z4360,Z707,Z707⟩,⟨Z1545,Z5492,Z1545,Z1545⟩,⟨Z2632,Z6890,Z2632,Z2632⟩,⟨(R Z3312 u120 120),(R Z7693 u98 98),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z936,Z4552,Z936,Z936⟩,⟨(R u101 Z1895 101),Z6005,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2811,Z7012,Z2811,Z2811⟩,⟨Z3642,(R (R Z7821 u44 44) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4050,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4990,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2313 101),(R (R Z6602 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3074,Z7187,Z3074,Z3074⟩⟩,⟨⟨(R Z612 u80 80),Z4220,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1476,Z5215,Z1476,Z1476⟩,⟨(R (R Z2483 u80 80) u108 108),Z6777,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3233,Z7371,Z3233,Z3233⟩⟩,⟨⟨Z761,Z4414,Z761,Z761⟩,⟨(R u27 Z1572 27),(R Z5647 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2662,(R (R Z6910 u44 44) u108 108),Z2662,Z2662⟩,⟨Z3386,(R Z7737 u98 98),Z3386,Z3386⟩⟩,⟨⟨(R Z1015 u24 24),Z4598,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u37 Z1972 37),Z6068,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2861,Z7031,Z2861,Z2861⟩,⟨Z3715,Z7846,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u72 Z383 72),Z4100,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1357,(R Z5092 u36 36),Z1357,Z1357⟩,⟨(R Z2354 u38 38),Z6715,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3132 121),(R Z7249 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z660,Z4266,Z660,Z660⟩,⟨Z1508,(R Z5379 u36 36),Z1508,Z1508⟩,⟨Z2557,(R Z6840 u98 98),Z2557,Z2557⟩,⟨Z3267,(R (R Z7515 u44 44) u108 108),Z3267,Z3267⟩⟩,⟨⟨(R u16 Z783 16),Z4472,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u88 Z1643 88),Z5737,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2699 u120 120),(R Z6949 u98 98),(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3510,(R Z7754 u98 98),Z3510,Z3510⟩⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4648,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z6142 u44 44) u108 108),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2925 57),Z7064,(R u57 Z2925 57),(R u57 Z2925 57)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3830,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1141,Z4690,Z1141,Z1141⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6362 u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2949 57),(R Z7136 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z497,(R Z4150 u36 36),Z497,Z497⟩,⟨(R u91 Z1391 91),Z5142,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2417,Z6743,Z2417,Z2417⟩,⟨Z3179,Z7284,Z3179,Z3179⟩⟩,⟨⟨(R u16 Z685 16),Z4326,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1533,Z5451,Z1533,Z1533⟩,⟨(R Z2593 u98 98),Z6869,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3288,(R (R Z7550 u44 44) u108 108),Z3288,Z3288⟩⟩,⟨⟨Z913,Z4526,Z913,Z913⟩,⟨Z1863,(R Z5849 u120 120),Z1863,Z1863⟩,⟨(R Z2778 u38 38),(R Z6997 u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3603,Z7789,Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z139,Z3874,Z139,Z139⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4730,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2222,(R Z6546 u98 98),Z2222,Z2222⟩,⟨(R u121 Z2981 121),Z7167,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4186,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1423 91),Z5177,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u16 Z2444 16),Z6762,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3200,Z7349,Z3200,Z3200⟩⟩,⟨⟨Z717,Z4368,Z717,Z717⟩,⟨Z1549,(R Z5594 u120 120),Z1549,Z1549⟩,⟨Z2644,(R (R Z6894 u44 44) u108 108),Z2644,Z2644⟩,⟨Z3337,(R (R Z7698 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u91 Z964 91),(R Z4566 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1899 101),Z6030,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2821,(R (R Z7016 u44 44) u108 108),Z2821,Z2821⟩,⟨Z3661,(R (R Z7826 u44 44) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4062,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1329,Z5065,Z1329,Z1329⟩,⟨(R u101 Z2322 101),(R (R Z6636 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3089,Z7207,Z3089,Z3089⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4230,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1495 u85 85),(R Z5258 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6799 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3245,(R (R Z7379 u44 44) u108 108),Z3245,Z3245⟩⟩,⟨⟨Z766,Z4428,Z766,Z766⟩,⟨(R u91 Z1586 91),Z5660,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2677,Z6914,Z2677,Z2677⟩,⟨Z3433,(R Z7742 u98 98),Z3433,Z3433⟩⟩,⟨⟨(R u88 Z1026 88),Z4612,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z1987 101),(R (R Z6076 u44 44) u108 108),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2867,Z7035,Z2867,Z2867⟩,Z3722⟩⟩,⟨⟨⟨(R u72 Z392 72),Z4112,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u27 Z1368 27),Z5099,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2368,(R (R Z6724 u44 44) u108 108),Z2368,Z2368⟩,⟨(R u121 Z3143 121),(R Z7253 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z669,(R Z4276 u36 36),Z669,Z669⟩,⟨Z1512,Z5403,Z1512,Z1512⟩,⟨Z2563,(R Z6844 u98 98),Z2563,Z2563⟩,⟨Z3271,(R (R (R Z7524 u44 44) u98 98) u108 108),Z3271,Z3271⟩⟩,⟨⟨(R u16 Z793 16),Z4486,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5757 u36 36) u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6953,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3519,(R Z7758 u98 98),Z3519,Z3519⟩⟩,⟨⟨(R u21 Z1102 21),(R Z4658 u120 120),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u57 Z2070 57),Z6190,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2931 121),Z7087,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1113,Z4668,Z1113,Z1113⟩,⟨Z2112,(R (R Z6208 u44 44) u108 108),Z2112,Z2112⟩,⟨(R u121 Z2936 121),(R (R Z7121 u44 44) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4126,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1379 91),Z5120,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2379 u102 102),Z6729,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3158,(R (R Z7265 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z674 16),Z4292,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1517,(R Z5412 u120 120),Z1517,Z1517⟩,⟨Z2571,Z6851,Z2571,Z2571⟩,⟨Z3276,(R Z7530 u98 98),Z3276,Z3276⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4498 u120 120),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z5775 u36 36) u120 120),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u101 Z2738 101),(R Z6982 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3568,(R Z7764 u98 98),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3854,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R Z1173 u24 24),Z4708,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2170,(R Z6494 u98 98),Z2170,Z2170⟩,⟨(R u57 Z2954 57),(R (R Z7152 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z507 u66 66),Z4162,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u27 Z1396 27),(R (R Z5153 u36 36) u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2429,Z6748,Z2429,Z2429⟩,⟨Z3186,Z7292,Z3186,Z3186⟩⟩,⟨⟨Z690,Z4344,Z690,Z690⟩,⟨Z1538,(R Z5467 u36 36),Z1538,Z1538⟩,⟨Z2613,Z6875,Z2613,Z2613⟩,⟨Z3297,Z7561,Z3297,Z3297⟩⟩,⟨⟨Z924,(R Z4538 u120 120),Z924,Z924⟩,⟨(R Z1869 u108 108),(R Z5863 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7002 u44 44) u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨Z3617,(R (R Z7802 u44 44) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z176,Z3881,Z176,Z176⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4910,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u37 Z2285 37),(R Z6556 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7180,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z560,Z4198,Z560,Z560⟩,⟨(R u91 Z1429 91),(R Z5188 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u16 Z2455 16),Z6770,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3205,(R Z7357 u98 98),Z3205,Z3205⟩⟩,⟨⟨(R Z723 u80 80),(R Z4384 u36 36),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u27 Z1558 27),Z5601,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2649,Z6899,Z2649,Z2649⟩,⟨Z3373,(R (R Z7717 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u91 Z982 91),(R (R Z4576 u36 36) u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1959 37),Z6037,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2853 u120 120),(R (R Z7021 u44 44) u108 108),(R Z2853 u120 120),(R Z2853 u120 120)⟩,⟨Z3690,Z7833,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),Z4078,(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨Z1350,Z5081,Z1350,Z1350⟩,⟨Z2341,Z6676,Z2341,Z2341⟩,⟨(R Z3102 u108 108),Z7213,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4246,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1501,Z5341,Z1501,Z1501⟩,⟨(R u121 Z2529 121),Z6830,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3259,Z7385,Z3259,Z3259⟩⟩,⟨⟨(R Z773 u80 80),Z4448,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1597 91),(R Z5708 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2688,Z6924,Z2688,Z2688⟩,⟨Z3449,(R Z7747 u98 98),Z3449,Z3449⟩⟩,⟨⟨Z1031,Z4626,Z1031,Z1031⟩,⟨(R u101 Z1999 101),Z6088,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2881 u24 24),Z7047,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3811,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1134 88),Z4676,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2135,Z6226,Z2135,Z2135⟩,⟨(R u121 Z2941 121),(R Z7129 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4134,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1383 91),Z5127,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2388,Z6734,Z2388,Z2388⟩,⟨Z3169,(R (R Z7272 u44 44) u108 108),Z3169,Z3169⟩⟩,⟨⟨Z678,Z4308,Z678,Z678⟩,⟨Z1526,Z5436,Z1526,Z1526⟩,⟨Z2582,(R (R Z6856 u44 44) u108 108),Z2582,Z2582⟩,⟨Z3280,Z7540,Z3280,Z3280⟩⟩,⟨⟨(R Z878 u85 85),Z4506,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1799,(R (R Z5783 u36 36) u120 120),Z1799,Z1799⟩,⟨Z2764,Z6988,Z2764,Z2764⟩,⟨Z3574,Z7771,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1184 88),(R Z4716 u120 120),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2207,(R Z6536 u98 98),Z2207,Z2207⟩,⟨(R u121 Z2974 121),(R (R Z7157 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z512,Z4172,Z512,Z512⟩,⟨(R u27 Z1400 27),Z5165,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2433,Z6755,Z2433,Z2433⟩,⟨Z3193,Z7315,Z3193,Z3193⟩⟩,⟨⟨Z704,(R Z4354 u120 120),Z704,Z704⟩,⟨Z1542,Z5481,Z1542,Z1542⟩,⟨Z2626,Z6882,Z2626,Z2626⟩,⟨Z3306,(R Z7688 u98 98),Z3306,Z3306⟩⟩,⟨⟨(R Z933 u66 66),Z4546,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u37 Z1885 37),Z5966,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2806,Z7007,Z2806,Z2806⟩,⟨Z3633,(R (R Z7818 u44 44) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z187,Z3886,Z187,Z187⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4964,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2307 101),(R Z6562 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7184,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4210,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u21 Z1449 21),Z5209,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2469,Z6774,Z2469,Z2469⟩,⟨Z3209,(R Z7361 u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u16 Z729 16),Z4404,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u27 Z1565 27),(R Z5612 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2656,Z6906,Z2656,Z2656⟩,⟨Z3382,Z7724,Z3382,Z3382⟩⟩,⟨⟨(R Z1012 u24 24),(R Z4588 u36 36),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u37 Z1969 37),Z6060,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2857 u120 120),Z7026,(R Z2857 u120 120),(R Z2857 u120 120)⟩,⟨Z3696,Z7839,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z352,Z4094,Z352,Z352⟩,⟨Z1354,Z5089,Z1354,Z1354⟩,⟨(R Z2350 u38 38),Z6696,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3111 57),Z7242,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z647,Z4256,Z647,Z647⟩,⟨Z1505,(R Z5376 u36 36),Z1505,Z1505⟩,⟨Z2552,Z6836,Z2552,Z2552⟩,⟨Z3264,Z7392,Z3264,Z3264⟩⟩,⟨⟨(R u16 Z778 16),Z4464,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1628 u24 24),(R Z5714 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2695 u120 120),Z6928,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3475,(R (R (R Z7751 u44 44) u98 98) u108 108),Z3475,Z3475⟩⟩,⟨⟨(R u21 Z1044 21),Z4640,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6130 u98 98),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2916 57),(R Z7058 u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3826,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1138,Z4684,Z1138,Z1138⟩,⟨(R Z2143 u44 44),Z6270,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2946,(R Z7133 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z475,Z4144,Z475,Z475⟩,⟨(R u91 Z1388 91),(R Z5138 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2406,Z6740,Z2406,Z2406⟩,⟨Z3175,Z7279,Z3175,Z3175⟩⟩,⟨⟨(R u16 Z682 16),Z4320,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1530,(R Z5444 u36 36),Z1530,Z1530⟩,⟨(R Z2590 u98 98),(R (R Z6863 u44 44) u108 108),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3284,(R (R Z7547 u44 44) u108 108),Z3284,Z3284⟩⟩,⟨⟨Z896,(R Z4516 u36 36),Z896,Z896⟩,⟨Z1814,Z5841,Z1814,Z1814⟩,⟨(R Z2774 u38 38),(R (R (R Z6994 u44 44) u98 98) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3589,(R (R Z7779 u44 44) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1229 88),Z4724,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z2219 u108 108),(R (R (R Z6542 u44 44) u98 98) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2978 121),Z7163,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4180,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1404 27),(R Z5174 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2438,Z6759,Z2438,Z2438⟩,⟨Z3197,(R Z7343 u98 98),Z3197,Z3197⟩⟩,⟨⟨Z714,Z4362,Z714,Z714⟩,⟨Z1546,Z5493,Z1546,Z1546⟩,⟨Z2639,(R Z6891 u98 98),Z2639,Z2639⟩,⟨(R Z3314 u120 120),(R Z7694 u98 98),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u27 Z941 27),(R Z4556 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1896 101),Z6006,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2813,Z7013,Z2813,Z2813⟩,⟨Z3644,(R (R Z7822 u44 44) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4052,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1307,Z5003,Z1307,Z1307⟩,⟨(R u101 Z2316 101),Z6618,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3075 u44 44),Z7204,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4224,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1477,Z5221,Z1477,Z1477⟩,⟨(R (R Z2484 u80 80) u108 108),Z6778,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3234,Z7372,Z3234,Z3234⟩⟩,⟨⟨Z763,Z4416,Z763,Z763⟩,⟨(R u91 Z1580 91),(R Z5649 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2665,Z6911,Z2665,Z2665⟩,⟨Z3388,(R Z7738 u98 98),Z3388,Z3388⟩⟩,⟨⟨(R u88 Z1016 88),Z4600,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u37 Z1973 37),(R (R Z6073 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2862,Z7032,Z2862,Z2862⟩,⟨Z3716,Z7849,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u88 (R u72 Z385 72) 88),Z4104,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1358,Z5093,Z1358,Z1358⟩,⟨(R Z2355 u38 38),Z6720,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3136 121),(R (R (R Z7250 u44 44) u98 98) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z665,Z4268,Z665,Z665⟩,⟨Z1509,Z5383,Z1509,Z1509⟩,⟨Z2558,(R (R (R Z6841 u44 44) u98 98) u108 108),Z2558,Z2558⟩,⟨Z3268,Z7519,Z3268,Z3268⟩⟩,⟨⟨(R u16 Z784 16),(R Z4476 u36 36),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u88 Z1647 88),(R Z5749 u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2700,Z6950,Z2700,Z2700⟩,⟨Z3512,(R Z7755 u98 98),Z3512,Z3512⟩⟩,⟨⟨Z1095,Z4650,Z1095,Z1095⟩,⟨(R u72 Z2055 72),Z6146,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u57 Z2926 57),Z7067,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3833,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R Z1146 u85 85),Z4692,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6364 u98 98),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2950 57),Z7141,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z498,(R Z4152 u36 36),Z498,Z498⟩,⟨(R u91 Z1392 91),(R Z5144 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2418,Z6744,Z2418,Z2418⟩,⟨Z3180,Z7286,Z3180,Z3180⟩⟩,⟨⟨(R u16 Z686 16),Z4328,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1534,Z5452,Z1534,Z1534⟩,⟨Z2594,Z6870,Z2594,Z2594⟩,⟨Z3291,(R (R Z7551 u44 44) u108 108),Z3291,Z3291⟩⟩,⟨⟨Z914,Z4528,Z914,Z914⟩,⟨(R (R Z1865 u98 98) u108 108),Z5851,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2784,(R Z6998 u98 98),Z2784,Z2784⟩,⟨Z3613,Z7793,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4732,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2276,(R Z6548 u98 98),Z2276,Z2276⟩,⟨(R u121 Z2982 121),Z7170,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4188,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1424 91),(R Z5179 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u16 Z2445 16),Z6763,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3201,Z7350,Z3201,Z3201⟩⟩,⟨⟨(R Z718 u80 80),Z4372,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1550,Z5595,Z1550,Z1550⟩,⟨Z2645,Z6895,Z2645,Z2645⟩,⟨Z3339,(R (R Z7705 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u91 Z970 91),(R Z4568 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1901 101),Z6032,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,(R (R Z7017 u44 44) u108 108),Z2824,Z2824⟩,⟨Z3663,(R (R Z7827 u44 44) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z4064,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨Z1330,Z5066,Z1330,Z1330⟩,⟨Z2325,(R (R Z6640 u44 44) u108 108),Z2325,Z2325⟩,⟨Z3096,(R (R Z7208 u44 44) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z618,Z4232,Z618,Z618⟩,⟨Z1496,Z5265,Z1496,Z1496⟩,⟨(R u57 Z2490 57),Z6800,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3246,(R (R Z7380 u44 44) u108 108),Z3246,Z3246⟩⟩,⟨⟨Z768,(R Z4432 u36 36),Z768,Z768⟩,⟨(R u91 Z1590 91),(R Z5666 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2681,Z6916,Z2681,Z2681⟩,⟨Z3437,(R Z7743 u98 98),Z3437,Z3437⟩⟩,⟨⟨(R u88 Z1027 88),Z4614,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u101 Z1995 101),Z6078,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2870,Z7039,Z2870,Z2870⟩,Z3735⟩⟩,⟨⟨⟨(R u88 (R u72 Z395 72) 88),Z4114,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u27 Z1371 27),Z5100,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2371,Z6725,Z2371,Z2371⟩,⟨(R u121 Z3144 121),(R Z7254 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z670,Z4280,Z670,Z670⟩,⟨Z1513,(R Z5404 u120 120),Z1513,Z1513⟩,⟨Z2564,(R Z6845 u98 98),Z2564,Z2564⟩,⟨Z3272,(R Z7525 u98 98),Z3272,Z3272⟩⟩,⟨⟨(R u16 Z796 16),Z4488,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5758 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6955,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3539,(R Z7759 u98 98),Z3539,Z3539⟩⟩,⟨⟨(R u21 Z1103 21),(R Z4660 u120 120),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u57 Z2076 57),(R Z6194 u98 98),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2932 121),(R (R Z7088 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3787,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1115,Z4670,Z1115,Z1115⟩,⟨Z2117,Z6210,Z2117,Z2117⟩,⟨(R u121 Z2937 121),Z7122,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4128,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1380 91),Z5121,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2380 u102 102),Z6730,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3160,Z7267,Z3160,Z3160⟩⟩,⟨⟨(R u16 Z675 16),Z4296,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1518,Z5431,Z1518,Z1518⟩,⟨Z2574,Z6852,Z2574,Z2574⟩,⟨Z3277,(R (R Z7532 u44 44) u108 108),Z3277,Z3277⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4500 u120 120),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u36 36),(R Z5776 u36 36),(R (R (R Z1787 u3 3) u33 33) u36 36),(R (R (R Z1787 u3 3) u33 33) u36 36)⟩,⟨(R u101 Z2740 101),Z6983,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3569,(R Z7766 u98 98),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3858,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u88 Z1180 88),(R Z4710 u120 120),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2181,(R Z6496 u98 98),Z2181,Z2181⟩,⟨(R u57 Z2955 57),(R (R Z7153 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z509 u66 66),Z4164,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u27 Z1397 27),(R Z5154 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2430,Z6750,Z2430,Z2430⟩,⟨Z3187,(R Z7310 u98 98),Z3187,Z3187⟩⟩,⟨⟨Z691,Z4346,Z691,Z691⟩,⟨Z1539,(R Z5471 u36 36),Z1539,Z1539⟩,⟨Z2616,Z6876,Z2616,Z2616⟩,⟨Z3300,Z7564,Z3300,Z3300⟩⟩,⟨⟨Z927,(R Z4540 u120 120),Z927,Z927⟩,⟨(R (R Z1870 u98 98) u108 108),Z5956,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7003,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,⟨Z3619,Z7803,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3883,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R u88 Z1249 88) u120 120),Z4914,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R u37 Z2291 37),(R Z6558 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7181 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z565,Z4204,Z565,Z565⟩,⟨(R u91 Z1430 91),(R Z5189 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2456 u44 44),Z6771,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3206,(R Z7358 u98 98),Z3206,Z3206⟩⟩,⟨⟨Z724,Z4396,Z724,Z724⟩,⟨(R u27 Z1559 27),Z5605,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2651,Z6900,Z2651,Z2651⟩,⟨Z3376,Z7719,Z3376,Z3376⟩⟩,⟨⟨Z985,(R Z4578 u36 36),Z985,Z985⟩,⟨(R u37 Z1960 37),Z6038,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2854 u120 120),Z7022,(R Z2854 u120 120),(R Z2854 u120 120)⟩,⟨Z3691,Z7834,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4080,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1351,(R Z5084 u120 120),Z1351,Z1351⟩,⟨Z2342,Z6678,Z2342,Z2342⟩,⟨(R Z3103 u108 108),Z7214,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4248,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1502,(R Z5342 u36 36),Z1502,Z1502⟩,⟨Z2537,(R (R Z6832 u44 44) u108 108),Z2537,Z2537⟩,⟨Z3260,Z7387,Z3260,Z3260⟩⟩,⟨⟨(R Z774 u80 80),Z4452,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1598 91),(R Z5710 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2689,(R (R Z6925 u44 44) u108 108),Z2689,Z2689⟩,⟨Z3469,(R (R (R Z7748 u44 44) u98 98) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u88 Z1033 88),Z4628,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u101 Z2000 101),Z6102,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2882 u24 24),Z7049,(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3816,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1135 88),(R Z4678 u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z2138 u44 44),(R Z6254 u98 98),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2942 121),(R (R (R Z7130 u44 44) u98 98) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z459,Z4136,Z459,Z459⟩,⟨(R u91 Z1384 91),(R Z5128 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2389,Z6737,Z2389,Z2389⟩,⟨Z3172,(R (R Z7274 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z679,Z4312,Z679,Z679⟩,⟨Z1527,Z5440,Z1527,Z1527⟩,⟨Z2585,Z6857,Z2585,Z2585⟩,⟨Z3281,Z7541,Z3281,Z3281⟩⟩,⟨⟨Z883,Z4508,Z883,Z883⟩,⟨Z1801,Z5796,Z1801,Z1801⟩,⟨Z2766,Z6989,Z2766,Z2766⟩,⟨Z3575,Z7774,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1193,(R Z4718 u120 120),Z1193,Z1193⟩,⟨Z2211,(R Z6538 u98 98),Z2211,Z2211⟩,⟨(R u121 Z2975 121),Z7159,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4174 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1401 27),(R Z5168 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2434,Z6756,Z2434,Z2434⟩,⟨Z3194,Z7317,Z3194,Z3194⟩⟩,⟨⟨Z705,(R Z4356 u120 120),Z705,Z705⟩,⟨Z1543,Z5487,Z1543,Z1543⟩,⟨Z2627,Z6884,Z2627,Z2627⟩,⟨Z3309,(R (R (R Z7690 u44 44) u98 98) u108 108),Z3309,Z3309⟩⟩,⟨⟨(R Z934 u66 66),Z4548,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R Z5990 u98 98),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2808,(R (R Z7009 u44 44) u108 108),Z2808,Z2808⟩,⟨Z3635,(R (R Z7819 u44 44) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3887,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4980,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2310 101),(R Z6564 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3052,Z7185,Z3052,Z3052⟩⟩,⟨⟨Z593,Z4212,Z593,Z593⟩,⟨(R u21 Z1455 21),Z5210,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2475,Z6775,Z2475,Z2475⟩,⟨Z3210,Z7366,Z3210,Z3210⟩⟩,⟨⟨(R u16 Z733 16),(R Z4408 u120 120),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1566 27),(R Z5634 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2658,(R Z6907 u98 98),Z2658,Z2658⟩,⟨Z3384,Z7727,Z3384,Z3384⟩⟩,⟨⟨Z1013,Z4592,Z1013,Z1013⟩,⟨(R u37 Z1970 37),(R Z6062 u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2858,Z7028,Z2858,Z2858⟩,⟨Z3708,Z7843,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u72 Z380 72),Z4096,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1355,Z5090,Z1355,Z1355⟩,⟨(R Z2351 u38 38),Z6713,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3112 57),Z7245,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z648,Z4260,Z648,Z648⟩,⟨Z1506,(R Z5377 u36 36),Z1506,Z1506⟩,⟨Z2553,Z6837,Z2553,Z2553⟩,⟨Z3265,Z7395,Z3265,Z3265⟩⟩,⟨⟨(R u16 Z780 16),Z4468,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u88 Z1634 88),(R Z5734 u120 120),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R Z2696 u120 120),Z6929,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3508,(R (R (R Z7752 u44 44) u98 98) u108 108),Z3508,Z3508⟩⟩,⟨⟨(R u21 Z1051 21),Z4642,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z6132 u98 98),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2923 57),Z7060,(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3828,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1139,Z4686,Z1139,Z1139⟩,⟨Z2150,Z6358,Z2150,Z2150⟩,⟨(R u57 Z2947 57),(R Z7134 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z478,Z4146,Z478,Z478⟩,⟨(R u91 Z1389 91),Z5139,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2414,(R (R Z6741 u44 44) u108 108),Z2414,Z2414⟩,⟨Z3176,Z7280,Z3176,Z3176⟩⟩,⟨⟨(R u16 Z683 16),Z4322,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1531,Z5447,Z1531,Z1531⟩,⟨(R Z2591 u98 98),(R (R Z6866 u44 44) u108 108),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3285,(R (R Z7548 u44 44) u108 108),Z3285,Z3285⟩⟩,⟨⟨Z898,Z4520,Z898,Z898⟩,⟨Z1817,(R Z5847 u120 120),Z1817,Z1817⟩,⟨(R Z2776 u38 38),(R Z6995 u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3593,(R (R Z7781 u44 44) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4726,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R Z2220 u108 108),(R (R (R Z6543 u44 44) u98 98) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2979 121),Z7164,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4182,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),Z5175,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u16 Z2439 16),Z6760,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3198,(R (R Z7346 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z715,Z4364,Z715,Z715⟩,⟨Z1547,Z5587,Z1547,Z1547⟩,⟨Z2641,Z6892,Z2641,Z2641⟩,⟨(R Z3315 u120 120),(R Z7695 u98 98),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u27 Z945 27),(R Z4560 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1897 101),Z6007,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2815,Z7014,Z2815,Z2815⟩,⟨Z3645,(R (R Z7824 u44 44) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z247,Z4054,Z247,Z247⟩,⟨Z1318,Z5005,Z1318,Z1318⟩,⟨(R u101 Z2317 101),(R (R Z6630 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3076 u44 44),(R Z7205 u98 98),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4226,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1483,Z5236,Z1483,Z1483⟩,⟨(R Z2485 u80 80),(R Z6796 u98 98),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3239,(R (R Z7377 u44 44) u108 108),Z3239,Z3239⟩⟩,⟨⟨Z764,Z4420,Z764,Z764⟩,⟨(R u91 Z1584 91),Z5656,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2675,Z6912,Z2675,Z2675⟩,⟨Z3390,(R Z7740 u98 98),Z3390,Z3390⟩⟩,⟨⟨Z1018,Z4604,Z1018,Z1018⟩,⟨(R u37 Z1974 37),(R (R Z6074 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2864,Z7033,Z2864,Z2864⟩,⟨Z3718,Z7852,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4106 u120 120),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u27 Z1363 27),Z5095,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2358,(R Z6721 u98 98),Z2358,Z2358⟩,⟨(R u121 Z3137 121),(R Z7251 u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z666,Z4272,Z666,Z666⟩,⟨Z1510,Z5388,Z1510,Z1510⟩,⟨Z2560,(R Z6842 u98 98),Z2560,Z2560⟩,⟨Z3269,(R Z7522 u98 98),Z3269,Z3269⟩⟩,⟨⟨(R u16 Z787 16),Z4480,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u88 Z1650 88),Z5751,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u37 Z2703 37),Z6951,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3515,(R Z7756 u98 98),Z3515,Z3515⟩⟩,⟨⟨(R u21 Z1100 21),Z4652,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z2058 u102 102) u120 120),Z6170,(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,⟨(R u57 Z2929 57),(R Z7085 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3835,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1148,(R Z4696 u120 120),Z1148,Z1148⟩,⟨(R (R Z2167 u98 98) u108 108),Z6370,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2951 57),Z7144,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z501,Z4154,Z501,Z501⟩,⟨(R u91 Z1393 91),Z5145,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2420,Z6745,Z2420,Z2420⟩,⟨Z3181,Z7287,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z687 16),(R Z4332 u36 36),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1535,(R Z5454 u36 36),Z1535,Z1535⟩,⟨Z2597,Z6871,Z2597,Z2597⟩,⟨Z3293,Z7554,Z3293,Z3293⟩⟩,⟨⟨Z918,Z4530,Z918,Z918⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5853 u120 120),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2788,(R Z6999 u98 98),Z2788,Z2788⟩,⟨Z3614,(R (R Z7797 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u36 36),Z3876,(R (R (R Z166 u3 3) u8 8) u36 36),(R (R (R Z166 u3 3) u8 8) u36 36)⟩,⟨(R u88 Z1238 88),Z4905,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u37 Z2278 37),(R Z6550 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7171,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4192,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1426 91),Z5180,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2449,Z6765,Z2449,Z2449⟩,⟨Z3202,(R Z7354 u98 98),Z3202,Z3202⟩⟩,⟨⟨(R Z719 u80 80),Z4374,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1551,Z5596,Z1551,Z1551⟩,⟨Z2646,Z6896,Z2646,Z2646⟩,⟨Z3341,(R (R Z7712 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u91 Z971 91),(R Z4570 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1902 101),Z6033,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2829,(R (R Z7018 u44 44) u108 108),Z2829,Z2829⟩,⟨Z3666,(R (R Z7829 u44 44) u108 108),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z300,Z4072,Z300,Z300⟩,⟨Z1331,Z5072,Z1331,Z1331⟩,⟨Z2329,(R (R Z6642 u44 44) u108 108),Z2329,Z2329⟩,⟨(R Z3099 u108 108),Z7209,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z621,(R Z4238 u120 120),Z621,Z621⟩,⟨(R Z1498 u85 85),(R Z5270 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2516 121),Z6801,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3247,(R (R Z7381 u44 44) u108 108),Z3247,Z3247⟩⟩,⟨⟨Z770,Z4436,Z770,Z770⟩,⟨(R u91 Z1591 91),(R Z5667 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2682,Z6918,Z2682,Z2682⟩,⟨Z3441,(R Z7744 u98 98),Z3441,Z3441⟩⟩,⟨⟨(R u88 Z1028 88),Z4616,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u101 Z1996 101),Z6081,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2871,(R Z7043 u98 98),Z2871,Z2871⟩,Z3737⟩⟩,⟨⟨⟨(R u88 (R u72 Z398 72) 88),Z4116,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u27 Z1372 27),(R Z5105 u36 36),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2374,Z6726,Z2374,Z2374⟩,⟨(R u121 Z3149 121),(R Z7255 u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z671,Z4284,Z671,Z671⟩,⟨Z1514,Z5405,Z1514,Z1514⟩,⟨Z2565,(R Z6846 u98 98),Z2565,Z2565⟩,⟨Z3273,(R Z7526 u98 98),Z3273,Z3273⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4490,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5769 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2729 101),Z6956,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3563,(R Z7760 u98 98),Z3563,Z3563⟩⟩,⟨⟨(R u21 Z1104 21),Z4662,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u121 Z2096 121),(R Z6196 u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2933 121),Z7092,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31648 ok31648)
