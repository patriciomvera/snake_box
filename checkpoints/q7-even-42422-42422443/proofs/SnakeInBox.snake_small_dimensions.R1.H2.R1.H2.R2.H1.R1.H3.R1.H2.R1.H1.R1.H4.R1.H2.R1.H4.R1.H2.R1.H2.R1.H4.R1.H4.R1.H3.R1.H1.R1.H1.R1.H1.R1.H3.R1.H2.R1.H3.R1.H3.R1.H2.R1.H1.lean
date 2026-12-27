import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s19671 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123158725328920) (lf 57349) (lf 57349)) (node (lf 131404458745999) (lf 936852085981970492) (lf 131404458745999) (lf 131404458745999)) (lf 6376087579) (lf 141304224522429)) (node (node (lf 1171471) (lf 9298023806540972556346) (lf 1171471) (lf 1171471)) (node (lf 94902964506261946789871642) (lf 846766900637040676) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 15504007331) (lf 3162383)) (node (node (lf 6241361947) (lf 9396215850) (lf 6241361947) (lf 6241361947)) (lf 17248559265) (lf 15906726115) (lf 3342673)) (node (node (lf 8412526040113757855876) (lf 1153009474664923144) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6375989319) (lf 16980549861) (lf 1026913083346157608))) (node (node (node (lf 1335429) (lf 123155772211228) (lf 1335429) (lf 1335429)) (node (lf 1466515) (lf 1062963870664851536) (lf 1466515) (lf 1466515)) (lf 123709890978005) (lf 141304358887647)) (node (node (lf 1712265) (lf 9298276011418640646208) (lf 1712265) (lf 1712265)) (node (lf 68723570860085) (lf 999902482107449404) (lf 68723570860085) (lf 68723570860085)) (lf 15906709733) (lf 3490079)) (node (node (lf 990895282853224588) (lf 130853897338990) (lf 990895282853224588) (lf 990895282853224588)) (lf 12027736546106338197510) (lf 9298226494919463764140) (lf 3195235)) (node (node (lf 11342766245) (lf 936826797214531598) (lf 11342766245) (lf 11342766245)) (lf 184725470322766) (lf 8658034793) (lf 1116994971498381370))) (node (node (node (lf 1351813) (lf 7084387488397454164012) (lf 1351813) (lf 1351813)) (node (lf 1515671) (lf 1153052355886841966) (lf 1515671) (lf 1515671)) (lf 69825364451415) (lf 70927023743041)) (node (node (lf 10182981059645553180676) (lf 136354475212912) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 139100905971869) (lf 1062977066146562152) (lf 139100905971869) (lf 139100905971869)) (lf 131407143526599) (lf 3457327)) (node (node (lf 8191075032088930599054) (lf 1112518861339328548) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 647235) (lf 9372022478413690945710) (lf 3359091)) (node (node (lf 90068884532267569981440010) (lf 1153006176398475290) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14698569875) (lf 17114833147) (lf 15033303107))) (node (node (node (lf 1122313) (lf 1008908583192444980) (lf 1122313) (lf 1122313)) (node (lf 8120705081) (lf 936826793187688462) (lf 8120705081) (lf 8120705081)) (lf 141302345490653) (lf 1157564759124213952)) (node (node (lf 101165338640520) (lf 936847137911209992) (lf 101165338640520) (lf 101165338640520)) (lf 17114341567) (lf 13282196226605860044840) (lf 3211591)) (node (node (lf 1351717) (lf 1152998479548645384) (lf 1351717) (lf 1351717)) (lf 1794187) (lf 2023651) (lf 3539327)) (node (node (lf 1062952877763625100) (lf 990882087370981412) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1108003719927611542) (lf 70926889361469) (lf 1008898685708599320)))) (node (node (node (node (lf 548869) (lf 1008923974476415000) (lf 548869) (lf 548869)) (node (lf 1433769) (lf 1062952875548573756) (lf 1433769) (lf 1433769)) (lf 14832853147) (lf 139104127525053)) (node (node (lf 81605370723245044522893318) (lf 1135030263882940474) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 855787295844221082) (lf 1044925284241702948) (lf 855787295844221082) (lf 855787295844221082)) (lf 57731139264549) (lf 3326223)) (node (node (lf 121506840682651) (lf 114358605185075) (lf 121506840682651) (lf 121506840682651)) (lf 15369674953) (lf 1126030764565946594) (lf 3178845)) (node (node (lf 11745419427) (lf 1062924286098227208) (lf 11745419427) (lf 11745419427)) (lf 6375989263) (lf 16443547829) (lf 94565516730412))) (node (node (node (lf 1204363) (lf 1026930677478359080) (lf 1204363) (lf 1204363)) (node (lf 93091568025198314593337380) (lf 1044956069225103452) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 139103322218709) (lf 140203773386943)) (node (node (lf 188435) (lf 15034024048) (lf 188435) (lf 188435)) (node (lf 68723839311925) (lf 1153024869438324796) (lf 68723839311925) (lf 68723839311925)) (lf 16443613413) (lf 3309861)) (node (node (lf 52228882882575) (lf 98417029267470) (lf 52228882882575) (lf 52228882882575)) (lf 1035945575865450695) (lf 62129856897071) (lf 3178861)) (node (node (lf 11342749833) (lf 1062927586781134862) (lf 11342749833) (lf 11342749833)) (lf 184725470322766) (lf 136905641238713) (lf 105560633008192))) (node (node (node (lf 2617319431) (lf 123158725492780) (lf 2617319431) (lf 2617319431)) (node (lf 1466519) (lf 87970460024846) (lf 1466519) (lf 1466519)) (lf 12913288357382577569822) (lf 70926621089857)) (node (node (lf 10268893319) (lf 1144050659827368056) (lf 10268893319) (lf 10268893319)) (node (lf 9298023808194401697948) (lf 8707709969688055742500) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 9076843046387410583718) (lf 3408183)) (node (node (lf 10805829789) (lf 693631317556019208) (lf 10805829789) (lf 10805829789)) (lf 745539) (lf 62129856913489) (lf 3424633)) (node (node (lf 59927477723179) (lf 108862389715014) (lf 59927477723179) (lf 59927477723179)) (lf 958549) (lf 17114816747) (lf 1117018061242564708))) (node (node (node (lf 1188972293469052932) (lf 9298023803242437673012) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 12416622761) (lf 9445579720543152078862) (lf 12416622761) (lf 12416622761)) (lf 141302345474209) (lf 3227907)) (node (node (lf 50031738707987) (lf 78074721787918) (lf 50031738707987) (lf 50031738707987)) (lf 17114325167) (lf 136904835899561) (lf 3342663)) (node (node (lf 55528894341157) (lf 7674539163777948139528) (lf 55528894341157) (lf 55528894341157)) (lf 14832771277) (lf 1859795) (lf 837753102903230488)) (node (node (lf 34637770743823) (lf 1071946880663797796) (lf 34637770743823) (lf 34637770743823)) (lf 8120885273) (lf 114852675792889672121417788) (lf 1008900884731887640)))) (node (node (node (node (lf 548871) (lf 1135030261601239064) (lf 548871) (lf 548871)) (node (lf 1581229) (lf 990900779068653638) (lf 1581229) (lf 1581229)) (lf 14698569883) (lf 9335178535360133824700)) (node (node (lf 10805698697) (lf 109964048597056) (lf 10805698697) (lf 10805698697)) (node (lf 1126004372998078618) (lf 103364830920746) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 64328745918501) (lf 3293461)) (node (node (lf 103914654638221) (lf 120958292688988) (lf 103914654638221) (lf 103914654638221)) (lf 125358554317000) (lf 13429788193594314408036) (lf 3293533)) (node (node (lf 1384489) (lf 8707863076682223829000) (lf 1384489) (lf 1384489)) (lf 16040730831) (lf 974951) (lf 1026916381881040942))) (node (node (node (lf 1089541) (lf 1008922876038512680) (lf 1089541) (lf 1089541)) (node (lf 9002857885867424759972) (lf 1044957168736731230) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 139103053717661) (lf 9445881518900173848766)) (node (node (lf 10403111059) (lf 1117018065336205412) (lf 10403111059) (lf 10403111059)) (node (lf 68723570810925) (lf 1044949473497514064) (lf 68723570810925) (lf 68723570810925)) (lf 1892455) (lf 3457321)) (node (node (lf 105014166282395) (lf 135800693194788) (lf 105014166282395) (lf 105014166282395)) (lf 1035945575865442438) (lf 110621361578709332567638062) (lf 3342701)) (node (node (lf 15637881001) (lf 738675010679635994) (lf 15637881001) (lf 15637881001)) (lf 1008921229322191048) (lf 1153058410315284664) (lf 125357748478052))) (node (node (node (lf 4765048839) (lf 123156845953068) (lf 4765048839) (lf 4765048839)) (node (lf 1368215) (lf 990879888481943566) (lf 1368215) (lf 1368215)) (lf 140202833862815) (lf 141304359002361)) (node (node (lf 14429642887) (lf 1144052852273938544) (lf 14429642887) (lf 14429642887)) (node (lf 4362592303) (lf 1044938474622779434) (lf 4362592303) (lf 4362592303)) (lf 66528037642343) (lf 3506491)) (node (node (lf 15100813469) (lf 846753704886894600) (lf 15100813469) (lf 15100813469)) (lf 1695949) (lf 70926084186193) (lf 3375485)) (node (node (lf 15906218149) (lf 127554087387240) (lf 15906218149) (lf 15906218149)) (lf 1761367) (lf 16846119099) (lf 138547794247792))) (node (node (node (lf 122891) (lf 9150548929844295155764) (lf 122891) (lf 122891)) (node (lf 16711622825) (lf 8707800029585975410702) (lf 16711622825) (lf 16711622825)) (lf 1153045214564843680) (lf 3547567)) (node (node (lf 85232590957989897410068490) (lf 10738565171) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 11806492703664705601592) (lf 1117020816129196200) (lf 3260747)) (node (node (lf 88255274414891845003001860) (lf 846764700003172360) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1679501) (lf 8121131061) (lf 109961632899100)) (node (node (lf 11142112669538808283150) (lf 114358605185066) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 189124053745688) (lf 139105067180253) (lf 6862999526919656341528)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008905283046899740) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 483379) (lf 1071965572361470022) (lf 483379) (lf 483379)) (lf 1567320846287716436) (lf 115457138711704186634747966)) (node (node (lf 1155209) (lf 1144037463540351040) (lf 1155209) (lf 1155209)) (node (lf 35738222026781) (lf 129753110380586) (lf 35738222026781) (lf 35738222026781)) (lf 15906676963) (lf 3244315)) (node (node (lf 990879889489084556) (lf 129751768203315) (lf 990879889489084556) (lf 990879889489084556)) (lf 125358554316932) (lf 1135037413930598604) (lf 3277151)) (node (node (lf 57728185999397) (lf 738668413609869326) (lf 57728185999397) (lf 57728185999397)) (lf 16040845519) (lf 2023655) (lf 109963645575226))) (node (node (node (lf 11074084997) (lf 6862999537914772619308) (lf 11074084997) (lf 11074084997)) (node (lf 93696104730989123072213014) (lf 1071984264059142248) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 9298167940976811278492) (lf 70927023841393)) (node (node (lf 10182836931263069306884) (lf 1008923978502946900) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 139100906021021) (lf 1062970469076795484) (lf 139100906021021) (lf 139100906021021)) (lf 108203214782563847118798886) (lf 3260715)) (node (node (lf 122606218076303) (lf 135805256597608) (lf 122606218076303) (lf 122606218076303)) (lf 128106595147913) (lf 1144045712696983726) (lf 3309935)) (node (node (lf 90067113590792198824411146) (lf 990876589812842522) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14698586323) (lf 8389615707) (lf 1026938372113596502))) (node (node (node (lf 13355835527) (lf 1135001672419770412) (lf 13355835527) (lf 13355835527)) (node (lf 3825639465) (lf 1071944681774759950) (lf 3825639465) (lf 3825639465)) (lf 8265145767599913156766) (lf 141304224751841)) (node (node (lf 204809) (lf 76974941724680) (lf 204809) (lf 204809)) (node (lf 4228341791) (lf 8707800054874742849596) (lf 4228341791) (lf 4228341791)) (lf 62129454227497) (lf 3440961)) (node (node (lf 2885984291) (lf 999876092217769992) (lf 2885984291) (lf 2885984291)) (lf 1794255) (lf 2023669) (lf 3383707)) (node (node (lf 103915460010125) (lf 90169349062692) (lf 103915460010125) (lf 103915460010125)) (lf 122609976631495) (lf 68727732019293) (lf 900805697581842456))) (node (node (node (lf 1171595) (lf 1135006070466281524) (lf 1171595) (lf 1171595)) (node (lf 33539064422427) (lf 936836693758705690) (lf 33539064422427) (lf 33539064422427)) (lf 15504023779) (lf 3227913)) (node (node (lf 8043618171440365453450) (lf 98417297686564) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 12953559201) (lf 7315742763) (lf 3211601)) (node (node (lf 8412526040113757855906) (lf 999887087334047752) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 5436465223) (lf 16980582645) (lf 837756401438113822)) (node (node (lf 16040452263) (lf 129751768203306) (lf 16040452263) (lf 16040452263)) (lf 6241869907) (lf 141304224719069) (lf 8412526029114077249560))))) (node (node (node (node (node (lf 90117) (lf 109961364242456) (lf 90117) (lf 90117)) (node (lf 1071961176664227982) (lf 990895281510514748) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14967087323) (lf 139104664527069)) (node (node (lf 9961593097067773902854) (lf 123158725607482) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 94905178124558541550665754) (lf 936838893184614436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15772442787) (lf 3211535)) (node (node (lf 51131384569883) (lf 16577036330) (lf 51131384569883) (lf 51131384569883)) (lf 581699) (lf 16846266603) (lf 3211609)) (node (node (lf 3154452519) (lf 7674584199774221926408) (lf 3154452519) (lf 3154452519)) (lf 7449731143) (lf 16980549845) (lf 810742500255236140))) (node (node (node (lf 1138823) (lf 1116978477548830748) (lf 1138823) (lf 1138823)) (node (lf 1482805) (lf 1071971069919608912) (lf 1482805) (lf 1482805)) (lf 139103053766869) (lf 141304358887615)) (node (node (lf 1712289) (lf 9372062987713613070400) (lf 1712289) (lf 1712289)) (node (lf 68723570860077) (lf 1044938478381236284) (lf 68723570860077) (lf 68723570860077)) (lf 130307766132901) (lf 3178789)) (node (node (lf 1302559) (lf 130851279921262) (lf 1302559) (lf 1302559)) (lf 127008023060679) (lf 1135037413527748780) (lf 3408231)) (node (node (lf 11342766217) (lf 990869992743075854) (lf 11342766217) (lf 11342766217)) (lf 22549241934) (lf 8121032761) (lf 123158188351552))) (node (node (node (lf 1105927) (lf 9297996777246626889772) (lf 1105927) (lf 1105927)) (node (lf 2023609) (lf 720660612304289806) (lf 2023609) (lf 2023609)) (lf 52232909938719) (lf 70926889590897)) (node (node (lf 2080579607) (lf 138553498501232) (lf 2080579607) (lf 2080579607)) (node (lf 139100905906333) (lf 1071984265401319528) (lf 139100905906333) (lf 139100905906333)) (lf 131407143297191) (lf 3424565)) (node (node (lf 8191210140627843104918) (lf 1112519962461585468) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 745551) (lf 62129856946281) (lf 3391859)) (node (node (lf 1417261) (lf 90170692042788) (lf 1417261) (lf 1417261)) (lf 981902380739747986) (lf 16980599019) (lf 136354475368568))) (node (node (node (lf 1188963496369373188) (lf 837768494254080052) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3825541145) (lf 7305757407988951777294) (lf 3825541145) (lf 3825541145)) (lf 123710025212065) (lf 1157564758855778496)) (node (node (lf 101165808427144) (lf 1112503466297262088) (lf 101165808427144) (lf 101165808427144)) (lf 12819325103) (lf 13282196226605860028456) (lf 3227975)) (node (node (lf 29140078370853) (lf 720654014831771656) (lf 29140078370853) (lf 29140078370853)) (lf 1925259) (lf 2023635) (lf 3277185)) (node (node (lf 1433647) (lf 999889286625738788) (lf 1433647) (lf 1433647)) (lf 1108007568553853078) (lf 68726792364093) (lf 6641602569237720039448)))) (node (node (node (node (lf 90119) (lf 1026943870544150552) (lf 90119) (lf 90119)) (node (lf 1581231) (lf 1071960074803331132) (lf 1581231) (lf 1581231)) (lf 14967070931) (lf 9445872513900345131228)) (node (node (lf 11745353871) (lf 1135009369001164858) (lf 11745353871) (lf 11745353871)) (node (lf 1126004373065261234) (lf 1062939682751217700) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 59930162520101) (lf 3195157)) (node (node (lf 103914386186381) (lf 114361222922320) (lf 103914386186381) (lf 103914386186381)) (lf 14295834757) (lf 1941613) (lf 3195229)) (node (node (lf 15503515811) (lf 8707709954294892953608) (lf 15503515811) (lf 15503515811)) (lf 7449731087) (lf 16443416757) (lf 1116987274916986924))) (node (node (node (lf 1335435) (lf 1035937876733116456) (lf 1335435) (lf 1335435)) (node (lf 103916265447589) (lf 1062970467734618204) (lf 103916265447589) (lf 103916265447589)) (lf 123709890928797) (lf 9445881521099734106334)) (node (node (lf 221203) (lf 138553499123836) (lf 221203) (lf 221203)) (node (lf 35738221912093) (lf 936857584882286662) (lf 35738221912093) (lf 35738221912093)) (lf 15906676901) (lf 3326245)) (node (node (lf 52231030431759) (lf 135800424611854) (lf 52231030431759) (lf 52231030431759)) (lf 963883583378350214) (lf 69826572574767) (lf 3195245)) (node (node (lf 15637749925) (lf 1071934786035892238) (lf 15637749925) (lf 15637749925)) (lf 22549495889) (lf 141303956185273) (lf 1116998270033264704))) (node (node (node (lf 4764803079) (lf 1026930677746794540) (lf 4764803079) (lf 4764803079)) (node (lf 1564839) (lf 846764700405825550) (lf 1564839) (lf 1564839)) (lf 12913288357382309134366) (lf 14167680482238421467248)) (node (node (lf 14429659287) (lf 1144052858850623612) (lf 14429659287) (lf 14429659287)) (node (lf 9298023808194401632412) (lf 8781496945983028166692) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 9076870067985174806694) (lf 3424567)) (node (node (lf 10805829785) (lf 87970326577160) (lf 10805829785) (lf 10805829785)) (lf 876611) (lf 70926084202577) (lf 3449251)) (node (node (lf 59927477723173) (lf 114359947853904) (lf 59927477723173) (lf 59927477723173)) (lf 14832804051) (lf 17114816731) (lf 1135032459752079460))) (node (node (node (lf 13490266249) (lf 123158725558324) (lf 13490266249) (lf 13490266249)) (node (lf 12416622745) (lf 8117459183229922230286) (lf 12416622745) (lf 12416622745)) (lf 1153045214564942032) (lf 3293443)) (node (node (lf 85232590831888008332066826) (lf 135799216635918) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 17114325151) (lf 1117020816129425576) (lf 3162443)) (node (node (lf 88253503491431971867082756) (lf 8707556831907562078216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 15906513101) (lf 1728691) (lf 837753098071392280)) (node (node (lf 61027123585067) (lf 1153011673956614180) (lf 61027123585067) (lf 61027123585067)) (lf 8120868889) (lf 141304224768237) (lf 774702706307989528)))) (node (node (node (node (lf 286739) (lf 1035911484695953432) (lf 286739) (lf 286739)) (node (lf 1581225) (lf 999907978323411014) (lf 1581225) (lf 1581225)) (lf 16846119067) (lf 2089087)) (node (node (lf 1171593) (lf 123158188130368) (lf 1171593) (lf 1171593)) (node (lf 1548349) (lf 114359947362346) (lf 1548349) (lf 1548349)) (lf 130307766132963) (lf 3326229)) (node (node (lf 121508719763613) (lf 135804451127388) (lf 121508719763613) (lf 121508719763613)) (lf 116561924391044) (lf 13429734148749317144620) (lf 3342685)) (node (node (lf 22542605918217) (lf 8707908112678497615880) (lf 22542605918217) (lf 22542605918217)) (lf 14966972615) (lf 974935) (lf 837768496066019380))) (node (node (node (lf 73733) (lf 1008923975550156840) (lf 73733) (lf 73733)) (node (lf 1098981675520925874) (lf 1062971567246245982) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 9298167940976811344076) (lf 9408965512754617893054)) (node (node (lf 14161240211) (lf 126457259884646) (lf 14161240211) (lf 14161240211)) (node (lf 139101174472891) (lf 1062963872007028816) (lf 139101174472891) (lf 139101174472891)) (lf 57731273482311) (lf 3162411)) (node (node (lf 122606352326811) (lf 114361223086160) (lf 122606352326811) (lf 122606352326811)) (lf 14027399367) (lf 110621361578709332299202606) (lf 3211631)) (node (node (lf 8560118005452542083208) (lf 846761401736724506) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6107603027) (lf 1121531563521933496) (lf 13422690371))) (node (node (node (lf 13355786375) (lf 1117015864433901612) (lf 13355786375) (lf 13355786375)) (node (lf 2023575) (lf 999887087736700942) (lf 2023575) (lf 2023575)) (lf 140202699612319) (lf 141304359002337)) (node (node (lf 7895918115861830975622) (lf 9372081032898448162936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592287) (lf 1062952873400696874) (lf 4362592287) (lf 4362592287)) (lf 62129454243881) (lf 3350935)) (node (node (lf 123708011454621) (lf 891789701160681480) (lf 123708011454621) (lf 123708011454621)) (lf 1794253) (lf 70926084153425) (lf 3391869)) (node (node (lf 12684992653) (lf 129753110642796) (lf 12684992653) (lf 12684992653)) (lf 5839151175) (lf 9372081034554964132026) (lf 1135043454868357240))) (node (node (node (lf 221195) (lf 123157382823988) (lf 221195) (lf 221195)) (node (lf 16711622809) (lf 8781650056275731136526) (lf 16711622809) (lf 16711622809)) (lf 1153045214430625952) (lf 3383707)) (node (node (lf 102815008792731) (lf 12013797516) (lf 102815008792731) (lf 102815008792731)) (lf 1441222253865320508) (lf 1117020815994978472) (lf 3293515)) (node (node (lf 88255274414894044026257412) (lf 891800696276959240) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 15906611405) (lf 8389566565) (lf 123155772432412)) (node (node (lf 11142328850567594852390) (lf 120955675050026) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 189124053729304) (lf 139105067180221) (lf 900818891721572376)))) (node (node (node (node (lf 1106053) (lf 1008908581581832220) (lf 1106053) (lf 1106053)) (node (lf 1482931) (lf 990906276626792528) (lf 1482931) (lf 1482931)) (lf 1567303803656110108) (lf 115457138711704186634616894)) (node (node (lf 1319053) (lf 1116998268758130752) (lf 1319053) (lf 1319053)) (node (lf 68723839311931) (lf 130852622024746) (lf 68723839311931) (lf 68723839311931)) (lf 130307497681061) (lf 3277083)) (node (node (lf 990895282853224602) (lf 129754385711212) (lf 990895282853224602) (lf 990895282853224602)) (lf 1630279) (lf 1135037413930598572) (lf 3318163)) (node (node (lf 57727112224777) (lf 78074721157134) (lf 57727112224777) (lf 57727112224777)) (lf 14966972559) (lf 2023639) (lf 123157785698362))) (node (node (node (lf 1122437) (lf 7084360466799689891884) (lf 1122437) (lf 1122437)) (node (lf 1515699) (lf 1153049057351958632) (lf 1515699) (lf 1515699)) (lf 9298154428528259072156) (lf 70927023841345)) (node (node (lf 10182981046451145162756) (lf 1117015867118256212) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 106115557138589) (lf 1071977668331552860) (lf 106115557138589) (lf 106115557138589)) (lf 131407277777123) (lf 3309867)) (node (node (lf 122606218043535) (lf 135805525033068) (lf 122606218043535) (lf 122606218043535)) (lf 15638077641) (lf 1076488969238724782) (lf 3342703)) (node (node (lf 90068884478223274941366282) (lf 1044919785341386778) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14295916691) (lf 8389615675) (lf 125359359090788))) (node (node (node (lf 13355901063) (lf 1144008871808729132) (lf 13355901063) (lf 13355901063)) (node (lf 8120639541) (lf 1153009475067576334) (lf 8120639541) (lf 8120639541)) (lf 9371954918371161129118) (lf 141304224751809)) (node (node (lf 466969) (lf 135799082385416) (lf 466969) (lf 466969)) (node (lf 4228243487) (lf 8191345269503022563398) (lf 4228243487) (lf 4228243487)) (lf 66527500738601) (lf 3473729)) (node (node (lf 11208532131) (lf 1044912088491556872) (lf 11208532131) (lf 11208532131)) (lf 1925327) (lf 2056437) (lf 3408255)) (node (node (lf 130304812884133) (lf 846766899294863396) (lf 130304812884133) (lf 130304812884133)) (lf 122609976533143) (lf 70926889558109) (lf 1008892088638734360))) (node (node (node (lf 1269899) (lf 1144013269855240244) (lf 1269899) (lf 1269899)) (node (lf 67624059232299) (lf 1062937483325308954) (lf 67624059232299) (lf 67624059232299)) (lf 15772459235) (lf 3260681)) (node (node (lf 8043618172539877081226) (lf 135800693030948) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 17248559293) (lf 7449960491) (lf 3244369)) (node (node (lf 8412490009117514285188) (lf 1044923083607834632) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6376005711) (lf 16712114405) (lf 1026907585788018718)) (node (node (lf 12819226767) (lf 130851279847466) (lf 12819226767) (lf 12819226767)) (lf 8255152219) (lf 141304224719037) (lf 810731503327019032))))) (node (node (node (node (node (lf 155653) (lf 1135017067461705752) (lf 155653) (lf 155653)) (node (lf 12953444525) (lf 999902480765272124) (lf 12953444525) (lf 12953444525)) (lf 14832853203) (lf 139104664527037)) (node (node (lf 9961593105863866925062) (lf 123157785477178) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 105016045559963) (lf 990882088713158692) (lf 105016045559963) (lf 105016045559963)) (lf 1053968771944571042) (lf 3244303)) (node (node (lf 6241624093) (lf 103366106644540) (lf 6241624093) (lf 6241624093)) (lf 680003) (lf 16040943843) (lf 3227993)) (node (node (lf 6912548903) (lf 8707601867903835865096) (lf 6912548903) (lf 6912548903)) (lf 5302181903) (lf 16980549813) (lf 837764098019508268))) (node (node (node (lf 1204359) (lf 1144000075715706908) (lf 1204359) (lf 1204359)) (node (lf 33538930286629) (lf 1153035863212425296) (lf 33538930286629) (lf 33538930286629)) (lf 121510733455517) (lf 141304358756543)) (node (node (lf 936836692953890952) (lf 9372081002112122585152) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 68723570860061) (lf 1062952876890751036) (lf 68723570860061) (lf 68723570860061)) (lf 16443580645) (lf 3195173)) (node (node (lf 52228882915343) (lf 135805659086958) (lf 52228882915343) (lf 52228882915343)) (lf 127007083520135) (lf 1957999) (lf 3228009)) (node (node (lf 15637749927) (lf 999877191997833230) (lf 15637749927) (lf 15637749927)) (lf 184725470322766) (lf 113643749955258445950943288) (lf 1026926277485690944))) (node (node (node (lf 1006706695) (lf 864785693971841068) (lf 1006706695) (lf 1006706695)) (node (lf 1564851) (lf 7674539167076483022862) (lf 1564851) (lf 1564851)) (lf 12913288357382577635406) (lf 70926889590849)) (node (node (lf 5838725143) (lf 139653010145392) (lf 5838725143) (lf 5838725143)) (node (lf 7084401006900703232156) (lf 1071986464424575084) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 9076870068535266394310) (lf 3473717)) (node (node (lf 8191210140627843104910) (lf 1112519963132674118) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 876623) (lf 70926084202605) (lf 3424627)) (node (node (lf 33538124898341) (lf 10738565162) (lf 33538124898341) (lf 33538124898341)) (lf 1744981) (lf 16980599003) (lf 1035953267949748324))) (node (node (node (lf 1188972292462395396) (lf 9297996781644673400884) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8120639513) (lf 8560136005003482988558) (lf 8120639513) (lf 8120639513)) (lf 141302345490641) (lf 1157563659344150720)) (node (node (lf 32437673631771) (lf 78074721230862) (lf 32437673631771) (lf 32437673631771)) (lf 12819325087) (lf 136904835915977) (lf 3260743)) (node (node (lf 55528357437477) (lf 7674485120582419595272) (lf 55528357437477) (lf 55528357437477)) (lf 1053962173398220938) (lf 2056419) (lf 3309953)) (node (node (lf 25841409253391) (lf 1044925282899525668) (lf 25841409253391) (lf 25841409253391)) (lf 8120885333) (lf 114852675792889672658419804) (lf 6862963498122637312024)))) (node (node (node (node (lf 155655) (lf 123155503775768) (lf 155655) (lf 155655)) (node (lf 12953428137) (lf 1153024868096147516) (lf 12953428137) (lf 12953428137)) (lf 16846151899) (lf 9445872513900345131196)) (node (node (lf 7600842271574514024582) (lf 1144016568390123578) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9224227824150620029082) (lf 1071946882005975076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 59930430971941) (lf 3227925)) (node (node (lf 121506572230797) (lf 114358605504592) (lf 121506572230797) (lf 121506572230797)) (lf 15369576581) (lf 62129722662957) (lf 3244381)) (node (node (lf 15503581351) (lf 8781541966586139164680) (lf 15503581351) (lf 15503581351)) (lf 14027448519) (lf 991351) (lf 1116987273641484332))) (node (node (node (lf 1335443) (lf 109962437984296) (lf 1335443) (lf 1335443)) (node (lf 134702859460773) (lf 1071977666989375580) (lf 134702859460773) (lf 134702859460773)) (lf 139103322218701) (lf 9445881521099734106302)) (node (node (lf 1812127763) (lf 139653010751614) (lf 1812127763) (lf 1812127763)) (node (lf 68723839311917) (lf 990906277968969808) (lf 68723839311917) (lf 68723839311917)) (lf 16443547813) (lf 3375401)) (node (node (lf 10551960982613777399830) (lf 90170691313700) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1035941177416278150) (lf 110621361578709332567834702) (lf 3244397)) (node (node (lf 101716168319113) (lf 1152999579328708622) (lf 101716168319113) (lf 101716168319113)) (lf 15101206735) (lf 1153058410315284712) (lf 1135012668542779456))) (node (node (node (lf 1543626759) (lf 109962706419756) (lf 1543626759) (lf 1543626759)) (node (lf 1564823) (lf 891800696679612430) (lf 1564823) (lf 1564823)) (lf 140202833862871) (lf 14167680482238421401664)) (node (node (lf 14429642899) (lf 1135043453861691504) (lf 14429642899) (lf 14429642899)) (node (lf 9298023808193998979228) (lf 8781641061171104284708) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1908841) (lf 3359035)) (node (node (lf 15100813471) (lf 738667313829806088) (lf 15100813471) (lf 15100813471)) (lf 876635) (lf 70926084186217) (lf 3187075)) (node (node (lf 12684992677) (lf 120957017620572) (lf 12684992677) (lf 12684992677)) (lf 16443482325) (lf 17114816699) (lf 1144039659006836836))) (node (node (node (lf 7379454317793297612932) (lf 1008922876843819060) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16711622837) (lf 8191291195521168441358) (lf 16711622837) (lf 16711622837)) (lf 1013431976714698912) (lf 3318163)) (node (node (lf 85232590957989897477251082) (lf 98416626597914) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 1581121) (lf 1049465172316979368) (lf 3195211)) (node (node (lf 88255274414894044227608610) (lf 738678308946083848) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1810637) (lf 9224480056518695862450) (lf 109961363873816)) (node (node (lf 61026049810447) (lf 103363488743466) (lf 61026049810447) (lf 61026049810447)) (lf 189121772027928) (lf 141304224768221) (lf 9297933715856727310360)))) (node (node (node (node (lf 548883) (lf 1116976278525575192) (lf 548883) (lf 548883)) (node (lf 105564794618024) (lf 1044943974597197894) (lf 105564794618024) (lf 105564794618024)) (lf 9224371956933029675162) (lf 70927023726687)) (node (node (lf 1319055) (lf 1117015865776078912) (lf 1319055) (lf 1319055)) (node (lf 35738222026805) (lf 120957017227306) (lf 35738222026805) (lf 35738222026805)) (lf 15638241507) (lf 3162395)) (node (node (lf 121508719730829) (lf 135804585345118) (lf 121508719730829) (lf 121508719730829)) (lf 125358017413252) (lf 13429788193594314407980) (lf 3162463)) (node (node (lf 57727112241161) (lf 693632417336082446) (lf 57727112241161) (lf 57727112241161)) (lf 16040714439) (lf 2040055) (lf 1026919680415924276))) (node (node (node (lf 2483101701) (lf 123156577517608) (lf 2483101701) (lf 2483101701)) (node (lf 1098979476296319140) (lf 1071978766501003358) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 8265136760400524181660) (lf 2105473)) (node (node (lf 945853788618670227) (lf 1117019164847833190) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 139100906021045) (lf 1071971071261786192) (lf 139100906021045) (lf 139100906021045)) (lf 61029942616135) (lf 3195179)) (node (node (lf 122606352326799) (lf 135803645984848) (lf 122606352326799) (lf 122606352326799)) (lf 15638012103) (lf 131407411994799) (lf 3260783)) (node (node (lf 25841543503907) (lf 891797398010511386) (lf 25841543503907) (lf 25841543503907)) (lf 6107586579) (lf 1153058410315186360) (lf 136352864755832))) (node (node (node (lf 10134610055) (lf 1144037462198173740) (lf 10134610055) (lf 10134610055)) (node (lf 9076653869361316282518) (lf 1044923084010487822) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 140202699579551) (lf 141304358969569)) (node (node (lf 1253401) (lf 76974941167624) (lf 1253401) (lf 1253401)) (node (lf 8523358271) (lf 1153024867290284074) (lf 8523358271) (lf 8523358271)) (lf 66527500754985) (lf 3375425)) (node (node (lf 15100813465) (lf 936825697434468360) (lf 15100813465) (lf 15100813465)) (lf 1925325) (lf 13577380161132323242088) (lf 3416479)) (node (node (lf 15906349229) (lf 130852622270574) (lf 15906349229) (lf 15906349229)) (lf 6376054855) (lf 2072701) (lf 6641530511643681980440))) (node (node (node (lf 352267) (lf 1117015864970772532) (lf 352267) (lf 352267)) (node (lf 1531963) (lf 8707908115977032499214) (lf 1531963) (lf 1531963)) (lf 6913040483) (lf 3178761)) (node (node (lf 8043492070650799079562) (lf 10738565239) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1441222253865320504) (lf 1925227) (lf 3342667)) (node (node (lf 88255274414894044227608580) (lf 936836692550746120) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 14832738445) (lf 8389566517) (lf 1026906486276390940)) (node (node (lf 11142328850567594819598) (lf 122055186694186) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1794139) (lf 139105067049149) (lf 7822230218754297856024)))) (node (node (node (node (lf 1138821) (lf 1008911880116764700) (lf 1138821) (lf 1138821)) (node (lf 1532083) (lf 999913475881549904) (lf 1532083) (lf 1532083)) (lf 1567320846287716380) (lf 141304358985967)) (node (node (lf 1712269) (lf 1135012667536048192) (lf 1712269) (lf 1712269)) (node (lf 33539064504365) (lf 891816091050360892) (lf 33539064504365) (lf 33539064504365)) (lf 15369789605) (lf 3293467)) (node (node (lf 8117414157133615939724) (lf 129751768293484) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12027736550504854511682) (lf 1067481769849749676) (lf 3342687)) (node (node (lf 57728185999369) (lf 846754804666957838) (lf 57728185999369) (lf 57728185999369)) (lf 16040714383) (lf 2039929) (lf 1026922978950807610))) (node (node (node (lf 11074117765) (lf 900818893063749676) (lf 11074117765) (lf 11074117765)) (node (lf 1564857) (lf 1071986463082397804) (lf 1564857) (lf 1564857)) (lf 9298167940976408625308) (lf 70927023808625)) (node (node (lf 10182981059645553180690) (lf 1144030862041284692) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 139101174472885) (lf 1044957170078908510) (lf 139101174472885) (lf 139101174472885)) (lf 128108608643271) (lf 3326251)) (node (node (lf 122608365592719) (lf 130852622024755) (lf 122608365592719) (lf 122608365592719)) (lf 15638012041) (lf 1144045712696787118) (lf 3457393)) (node (node (lf 90068884532267570048622602) (lf 1062934183850901530) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 14698602707) (lf 8523833435) (lf 15033303051))) (node (node (node (lf 13356032135) (lf 123156980170798) (lf 13356032135) (lf 13356032135)) (node (lf 4362543145) (lf 7674584203072756809742) (lf 4362543145) (lf 4362543145)) (lf 9371950412022486253726) (lf 1157564759124410592)) (node (node (lf 87971199107208) (lf 98417029218312) (lf 87971199107208) (lf 87971199107208)) (node (lf 8523341871) (lf 8781641079862801956934) (lf 8523341871) (lf 8523341871)) (lf 66528037642281) (lf 3522881)) (node (node (lf 15235063971) (lf 1062926487001071624) (lf 15235063971) (lf 15235063971)) (lf 1695883) (lf 2007267) (lf 3441023)) (node (node (lf 130303739076749) (lf 891802895568650276) (lf 130303739076749) (lf 130303739076749)) (lf 1108007568553951430) (lf 70926889492573) (lf 900806797093486616))) (node (node (node (lf 11611119757) (lf 1008911882130030650) (lf 11611119757) (lf 11611119757)) (node (lf 34638576050203) (lf 8781541976481743814682) (lf 34638576050203) (lf 34638576050203)) (lf 15369789603) (lf 3293449)) (node (node (lf 1286173) (lf 9395658794) (lf 1286173) (lf 1286173)) (lf 141300197728417) (lf 8255266859) (lf 3260753)) (node (node (lf 8412526037914533249156) (lf 1062937482117349384) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7449747535) (lf 16712114389) (lf 1144001176099864606)) (node (node (lf 16040583343) (lf 140746884644906) (lf 16040583343) (lf 16040583343)) (lf 6241869851) (lf 141304224653533) (lf 9297969744653746339864))))) (node (node (node (node (node (lf 286725) (lf 1008922874964770840) (lf 286725) (lf 286725)) (node (lf 1433773) (lf 1044938477039059004) (lf 1433773) (lf 1433773)) (lf 16846135515) (lf 139104664395965)) (node (node (lf 9961593105864873598986) (lf 1117015865373425722) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 138001394393243) (lf 999889287967916068) (lf 138001394393243) (lf 138001394393243)) (lf 1876069) (lf 3293455)) (node (node (lf 103914654638235) (lf 135802974732358) (lf 103914654638235) (lf 103914654638235)) (lf 811075) (lf 16846282987) (lf 3277145)) (node (node (lf 6912598055) (lf 936823494652805128) (lf 6912598055) (lf 6912598055)) (lf 7449862223) (lf 16443547861) (lf 1026915282369413164))) (node (node (node (lf 1335431) (lf 6862963501421172195358) (lf 1335431) (lf 1335431)) (node (lf 4094074917) (lf 999920072951316572) (lf 4094074917) (lf 4094074917)) (lf 123709890928845) (lf 140204578824415)) (node (node (lf 1204243) (lf 123159665246294) (lf 1204243) (lf 1204243)) (node (lf 35738221977645) (lf 1071960076145508412) (lf 35738221977645) (lf 35738221977645)) (lf 15638241445) (lf 3227941)) (node (node (lf 52231030431771) (lf 140754065391744) (lf 52231030431771) (lf 52231030431771)) (lf 127008023044231) (lf 69826572574823) (lf 3309929)) (node (node (lf 12416524453) (lf 1044913188271620110) (lf 12416524453) (lf 12416524453)) (lf 184725470322766) (lf 141303956283625) (lf 105562445316160))) (node (node (node (lf 1543577607) (lf 9298023798844391161900) (lf 1543577607) (lf 1543577607)) (node (lf 1466535) (lf 738678309348737038) (lf 1466535) (lf 1466535)) (lf 12913148743045081579550) (lf 70926889525313)) (node (node (lf 10268893331) (lf 1135043460572610680) (lf 10268893331) (lf 10268893331)) (node (lf 9298023808194401697964) (lf 1071946878649974820) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 9076870068535266394278) (lf 3359031)) (node (node (lf 8191210140077751713934) (lf 639588122027474952) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 647179) (lf 62129856946257) (lf 3252619)) (node (node (lf 59926403964965) (lf 103364831576124) (lf 59926403964965) (lf 59926403964965)) (lf 761941) (lf 16980598971) (lf 125353654616164))) (node (node (node (lf 9740061028098481635332) (lf 1008911881727377460) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12953526453) (lf 8707709957593427836942) (lf 12953526453) (lf 12953526453)) (lf 141302345490593) (lf 3195139)) (node (node (lf 50031738740763) (lf 98415821291534) (lf 50031738740763) (lf 50031738740763)) (lf 17114325179) (lf 136904835915945) (lf 3293511)) (node (node (lf 55528894308389) (lf 720660611901636616) (lf 55528894308389) (lf 55528894308389)) (lf 1712333) (lf 2056403) (lf 810731500307120152)) (node (node (lf 61026049810471) (lf 1062939681409040420) (lf 61026049810471) (lf 61026049810471)) (lf 5839167513) (lf 114852675792889672658288700) (lf 900814493674995736)))) (node (node (node (node (lf 286727) (lf 1117015863091724312) (lf 286727) (lf 286727)) (node (lf 1417385) (lf 936857583540109382) (lf 1417385) (lf 1417385)) (lf 14967070875) (lf 9445872513900345000124)) (node (node (lf 1171597) (lf 123158725656640) (lf 1171597) (lf 1171597)) (node (lf 1126003273486450842) (lf 1153011675298791460) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 64328477483045) (lf 3277077)) (node (node (lf 121508719730843) (lf 135803645821008) (lf 121508719730843) (lf 121508719730843)) (lf 15369674885) (lf 68727060930605) (lf 3277149)) (node (node (lf 8486285992611741450374) (lf 8191291192222633558024) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14966989007) (lf 1040503) (lf 123156979802158))) (node (node (node (lf 729663413244969092) (lf 1117002670025932840) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 846777897163571364) (lf 1153042460282191964) (lf 846777897163571364) (lf 846777897163571364)) (lf 139103322218653) (lf 9445881521099733975230)) (node (node (lf 5570256915) (lf 125357748256868) (lf 5570256915) (lf 5570256915)) (node (lf 33538661785629) (lf 999913477223727184) (lf 33538661785629) (lf 33538661785629)) (lf 9003074085041039229092) (lf 3424553)) (node (node (lf 88521357615255) (lf 90170691870756) (lf 88521357615255) (lf 88521357615255)) (lf 1035945575462789254) (lf 110620845065368920025317422) (lf 3309933)) (node (node (lf 12416524425) (lf 87971266134042) (lf 12416524425) (lf 12416524425)) (lf 15101206729) (lf 9445854497302812360888) (lf 15034024075))) (node (node (node (lf 4764852231) (lf 1117002670294368300) (lf 4764852231) (lf 4764852231)) (node (lf 2023615) (lf 936836692953399310) (lf 2023615) (lf 2023615)) (lf 123710025162911) (lf 14167680482238152966208)) (node (node (lf 14429708439) (lf 1144050653250650224) (lf 14429708439) (lf 14429708439)) (node (lf 4362592315) (lf 9445795905419894161444) (lf 4362592315) (lf 4362592315)) (lf 57731273498665) (lf 3391803)) (node (node (lf 12953329821) (lf 76974941093896) (lf 12953329821) (lf 12953329821)) (lf 12175328519692063621130) (lf 62129722695761) (lf 3219847)) (node (node (lf 11611185293) (lf 122056529248350) (lf 11611185293) (lf 11611185293)) (lf 134155184283858) (lf 16846250171) (lf 136348770959472))) (node (node (node (lf 1138699) (lf 1008923976355463220) (lf 1138699) (lf 1138699)) (node (lf 16711688377) (lf 8560226076996030562318) (lf 16711688377) (lf 16711688377)) (lf 9445746397716005126304) (lf 3326211)) (node (node (lf 85232590957988797898440714) (lf 135800021942298) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 11806492703664705601592) (lf 9150634525732254580904) (lf 3244363)) (node (node (lf 88255274378863047984037892) (lf 87970057371656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1941709) (lf 8389599349) (lf 1026904287253135384)) (node (node (lf 61026049777679) (lf 108861046964266) (lf 61026049777679) (lf 61026049777679)) (lf 1549304248285167640) (lf 141304224768189) (lf 6641611576436974796824)))) (node (node (node (node (lf 548899) (lf 1143997876692451352) (lf 548899) (lf 548899)) (node (lf 434227) (lf 1062958373106712646) (lf 434227) (lf 434227)) (lf 1810525) (lf 69827243663455)) (node (node (lf 1712271) (lf 1135030264285593664) (lf 1712271) (lf 1712271)) (node (lf 35738222026797) (lf 127554087092266) (lf 35738222026797) (lf 35738222026797)) (lf 128108474425509) (lf 3195163)) (node (node (lf 846764701413228684) (lf 127555362455656) (lf 846764701413228684) (lf 846764701413228684)) (lf 125358554284164) (lf 13429788191944845590572) (lf 3211615)) (node (node (lf 31338833158153) (lf 87970460827662) (lf 31338833158153) (lf 31338833158153)) (lf 13893165199) (lf 2089207) (lf 109963646165050))) (node (node (node (lf 303109) (lf 1117015864165466152) (lf 303109) (lf 303109)) (node (lf 1098981675319574692) (lf 1062977064804384872) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 9298167940976811344028) (lf 70927023841401)) (node (node (lf 3557007385) (lf 136352864600176) (lf 3557007385) (lf 3557007385)) (node (lf 139100906021037) (lf 1044956070567280732) (lf 139100906021037) (lf 139100906021037)) (lf 57731273252903) (lf 3244331)) (node (node (lf 122608365609119) (lf 127554087092275) (lf 122608365609119) (lf 122608365609119)) (lf 13490512009) (lf 1144045712696983758) (lf 3285391)) (node (node (lf 32438747504683) (lf 936833394284298266) (lf 32438747504683) (lf 32438747504683)) (lf 14430150867) (lf 8523849851) (lf 1026937272601968724))) (node (node (node (lf 11208351879) (lf 1116987273641852972) (lf 11208351879) (lf 11208351879)) (node (lf 4362543157) (lf 1062937482520002574) (lf 4362543157) (lf 4362543157)) (lf 9371954918371161194702) (lf 141304358772929)) (node (node (lf 1677910025) (lf 98415687041032) (lf 1677910025) (lf 1677910025)) (node (lf 4228341807) (lf 990900775847247914) (lf 4228341807) (lf 4228341807)) (lf 66528037642341) (lf 3408193)) (node (node (lf 15101075617) (lf 990868892963012616) (lf 15101075617) (lf 15101075617)) (lf 1679499) (lf 111830139851395718072385586) (lf 3359103)) (node (node (lf 15906218125) (lf 140748226920576) (lf 15906218125) (lf 15906218125)) (lf 6376054807) (lf 70926889607261) (lf 6862891440528599253016))) (node (node (node (lf 1155211) (lf 1135030263480287284) (lf 1155211) (lf 1155211)) (node (lf 34638710399019) (lf 8781713106670514438158) (lf 34638710399019) (lf 34638710399019)) (lf 106993846205060452603936802) (lf 3211529)) (node (node (lf 8043618172539944263818) (lf 16577200268) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 12953559225) (lf 7449976939) (lf 3178833)) (node (node (lf 6641602578041397330052) (lf 990879888079290376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15906480269) (lf 7852564533) (lf 85769423708188)) (node (node (lf 11745419407) (lf 127552744914986) (lf 11745419407) (lf 11745419407)) (lf 6376104027) (lf 141304224719085) (lf 1008905282778464280)))) (node (node (node (node (lf 1204357) (lf 864776897878818844) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 1044949472155336784) (lf 1466531) (lf 1466531)) (lf 1567320846287667228) (lf 141304358985951)) (node (node (lf 1319049) (lf 1144019866925006912) (lf 1319049) (lf 1319049)) (node (lf 33539064504349) (lf 936852087324147772) (lf 33539064504349) (lf 33539064504349)) (lf 134706081112293) (lf 3440927)) (node (node (lf 990895282651873420) (lf 130851279847475) (lf 990895282651873420) (lf 990895282651873420)) (lf 12027664488512300269574) (lf 1135037413930401964) (lf 3514795)) (node (node (lf 10920940896786378440740) (lf 891790800940744718) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 1712209) (lf 8121131113) (lf 102263910432826))) (node (node (node (lf 1155205) (lf 9297969755648862617644) (lf 1155205) (lf 1155205)) (node (lf 1515687) (lf 1153051256375214188) (lf 1515687) (lf 1515687)) (lf 1826911) (lf 70927023808577)) (node (node (lf 10182981059645284696068) (lf 1117015867252473942) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 139100905971885) (lf 1062971568588423262) (lf 139100905971885) (lf 139100905971885)) (lf 131407277777095) (lf 3440943)) (node (node (lf 7010483411371519295630) (lf 135805659250798) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1044949476249747592) (lf 1144045712428351662) (lf 3482023)) (node (node (lf 90068884532266470469812234) (lf 1071941383105658906) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 14430134419) (lf 8523833403) (lf 15033524336))) (node (node (node (lf 7305658333200028598407) (lf 7084387492795500675124) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362543129) (lf 8707601871202370748430) (lf 4362543129) (lf 4362543129)) (lf 123710025212113) (lf 1157564759124410560)) (node (node (lf 101165808427158) (lf 135800424562696) (lf 101165808427158) (lf 101165808427158)) (node (lf 12953575611) (lf 9445804952201567518828) (lf 12953575611) (lf 12953575611)) (lf 13282196226605860044900) (lf 3162439)) (node (node (lf 1017911383462019235) (lf 1071933686255829000) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 1925339) (lf 2007251) (lf 3473791)) (node (node (lf 130304812884109) (lf 936838891842437156) (lf 130304812884109) (lf 130304812884109)) (lf 1108007568553951382) (lf 70926889492541) (lf 6641584554839210524696))) (node (node (node (lf 7527046286980775231620) (lf 864793390553235514) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 67623924883483) (lf 90170691239972) (lf 67623924883483) (lf 67623924883483)) (lf 15772475619) (lf 3326217)) (node (node (lf 4093878299) (lf 12013633578) (lf 4093878299) (lf 4093878299)) (lf 141300197695649) (lf 16040960235) (lf 3293521)) (node (node (lf 8412526040113556504708) (lf 1071944681372106760) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5436465167) (lf 16712114357) (lf 837761898996252712)) (node (node (lf 16040452239) (lf 891816089708183612) (lf 16040452239) (lf 16040452239)) (lf 6376087635) (lf 141304224653501) (lf 954873082366558232))))))
set_option maxRecDepth 524288 in
private def p19671 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c35546938da61a4a344c6d30d1111de3a784768dd71d3c37540198e9e0062352c74f0d491c863aa87428e371d543a946cf8eaa1b3a38ac71b0ec91c1e39b87628e0b1cdc38346698e8e19a2379c7470e491bc63a387048dc71d1c37146c98e9a1b22377c74d0e29155e3a2855688ef1c8423b434f8de20d3a376c6ef069d1bae376834e8d971bcc1a746c98dd60d3a11cc6cb0471199e36482388033199c00c466f8cde0062335c66b003119a63348018972b01ec03c814095d70e140388aea966f00ec18a42838b2a0a0a598c077166d1f4e16e87d2961b0efc5984b098b2e2c32274c27109d113262cc84c88caf165c32b4b0180f62c22570c595160116d62ca85b4901f165440740f780f603da07cc07b01f103ee03d80fa8eb301e4570408d80f20232315c5970c550a4610e8290851f087414746338b2e18ca316c5970c5903d603d80f480ff01dc03f45b38b2a16ca2d7c5950b5d16b62ca85ac8c63165c31840b5844202d2119c21b0465132e2cc84ca898b166426244c78b32131a0afc21f02bd0f762cd83dc87bf166c1ef43e38b360f8a169c2d30eb11c6639b8718972701041b683cd172312b418c4b8f872a0d925bfc40716fd2e361ea834f063e1bb43a786e0831f07dc0c747398e361ce25c5c495094a15b25c4c36d067e0c525c3c6150a612e161ce81ff0a752e0e25a84de97030e64201846308b10d1e019834695e3036438080630cff1b4c33f434781b2018a0c0c5810c1905e611c855715e21b22076c347068603b2010c181004205e25bfc4050ad92d5e3308b570cc51a5e3a7869696fb169c3324b7b80662bd25bcc04106290a3610e828c96ef172c3174b758bc614525b9c9cd020626ba5b8c27915312dbe0828a1a96db0edc2b647438e86155a4b4c96904f2261a38fc02702f51a8638f86a096d70f1c20d4b6988362d9e38586f88e571cac3a786f896bf0db45af4b658cee1a2e3a7868a96c70d9c19d83b096bf2d7c2194b61879a0f2c5a84b5f879a0f2c5ad4b258b362c92346c7470d192d7606c8069806601a2145c21d05152cb62018b2c96b70d945a8c5070a0a15b2076cb5104f21ae434d80ec9687119c5a146298c52116a5acc6210a792d5e2bc861096ab171c1454b51868e0d145a84b538d661ca2385c74f0e150f862cd83e096a309e40de4b4f8806116a5a6c4030c42118422d4b4b86e200fc25383149693166c2cb845c968f166c2cb8456968b12fc29d45a98b5215b234dc7370d352d0e310845a8bf717bc2fd856c9683014c19b832c967f1cbc3884b3d8442087c0174b3b897e0cd41964b398e021c4c1d18343083512e6014801f06ee01fa0c2c18509711cbe38d872e966f0dc403f4b3580820c5a599c35b06be1162598c0cd07bd18be2cb862e8fa716dc2c786390a5618623d5c21b04d608ca144c07b043a0a2239fc73f0f561f4c32387ce965f018c340c6810e9a19d2596c46308711bd637a834e85130b9414445b18b2a16c233cc7470cf12cae3418b298e9e1caa579c59515e50a0e1398af284330864141477d848208f409f4759859e0b543bc8b110ef91d5e3ac8756964f100409280ea964b033c1db83e096471b8c3a3868496431c543a686f68d871d2c36146cd8eb21b3258fc07b00f201dc4e789af024a265a15ac07b056a2c1a58ec4930ad92c3e2ca8271161d13a62ca84e90b5d2c6e2ca8b0e8f87159c30747bf85d214ea3d1c7c30f4619243df4b17820a26e2588c2e7162d1f462cb85c10c551eb603d807716211e9e10d82bd04ce1614119473f8e7e191432187a68e7f1f4432487ac8d631cfc3584b1980f601e42288140962f01ec10e85cd05212c5636c87498e961d22589c5810c1d08de10d823685bf01ec10e82de828b086c133823282830504126814496232c443d0c101135d051e17581468dbb09e43d046718ce21b72588c07713990b7e16f8288828f01ec03c80cf028d1d062ca857f04da16ba339c6730e82155a264c47909911b1e33986c704711abe3a586ae961f15e42d7473d8e7e1cf222ac5c10ad9051e22a81468f071e0c0b281630f291e0e3c381670f0508c610d8230846b086c11a4b0d8b8218b2585c0cb01c114363f4880d0a1a202a0c7c15b031d1a3e39b868e9613102407a422f843608ba583c21d0b8e0a3a582c59b01960edc1ef4b03843a0a2241bc595106d2bb62c1861085eb0b4417a823915da1b52418c595106123362cc818b0902131a071c55b0ace0f3a06ec0e30482037241bc2710afa16ca419c899118a192446447279136233431d88ce8caf195c170862e8cdb19b439345b584de16d20d8c03f036107d60fa82390d7e1d2c365475f8b2a09c42da46c18ebe1cfc360480f84e216ca403c807101d20c613985b2901320dc41983e51061201e40483e5100d2c062bd85ac837701d40dd46b38e9a1aca387c7370e1d2bfe01a819b00c91aee33686ba95fb13fc1b246a98e361aa257dc40b0ad92be627f851c8d6b1d3c35a4ae595ca1ad257bc40f06c92bd6025806495e715e42d8408580e20212578c7550e851b7e3a686de95df1a943a7867695db1d643634aeb809e0212574c74d0d011a563a6869495cf1a5c572c74f0d051a9e3a386a695c712342894281843206dc14b8280851b0b9c2e6828c95c30e7404641b186e20c520d2c1b1034a095225cc4750971) (ReplayFast.packedGroup 6 0x20bc268882a908701145d6806489af213442584d7109d21061bd83a2907f087410d8cb8907717e45be42cb82260b2a404c809108e20fc14a88429013202442082a11075202614d82a9107103260cd8808818f0324063802e99770dfc0424b2f86fe01145978084886f044c30084369973044c17e860105911d2e34a8ae907121d2a249c49316fd32de0558994996b013c6434cb3819a00ba658c5e70e361d6a657c37f010d0ea61bd83a8995b0dfc1d248b586be0d4c28c425b8ae2096a269c4dd09a622d2655c5990b2e14da45fc04500c922ee02d832c9173011464348b195ce1692403c807115f22bc45f83e7117522be1f583e9117120a641488b1115e136c45b48b189b213744584829905a20bc26b882899530e441d84ca789ee0df43644ca582460f442254ca382461162650c3f706f61baa612c075184910f60278228886f10dc1a9843c993f18542244c9d82122c0264dc40f026611625d7c3fd175d32661e38bba992f13e40df452380960b5a28dc51b06aa148a64ac18d098d195e2e0844d0cad324e20780f6831300bc59e818904a917162e185c506c90c7e16e831e9923006c013817e86730ce40298746991f0db41b2480f8cc619842bc880e991b1704329860a991716fc10c45b78b6e0c7a644c2c10f55321e1bf83a50e020212642c4ff0a3d320e1b583b08deb01c409284010dea020a640c40307320d925c4c041171131fe1be8549074931f60258c7b968a152463ccc410c5131de0e7807e98eb152c1d04c738baa10ca638c4f50baa147a39bc73701e931be1af851c98db0424635c409086931a61af8434962b163c58a82ee98cf118422b4c57807e075c2508c6694c7315c531809b12e1319e03f83190862148a632c275153b102407c4a6398ae298c04d8a9c98c719e41a34c6180960d1a22bc39908ad2eb65d6867498bf0d3c387841898bb16542754bf18a4614742e18bf098af315c4a84c5b89422be262bc9ff14c72804531804b0066315c5004c598066315e06c8c5580c6314e33c86fb074531462198c4f8a0614041e68c4d879615b2625c15900312bc60198af08e031a243804c4981560ff43374731838e153c27c848d0a26310c355c6ab0e61311e37b83a0988b19fc3804c0d895630325c4c4ab1711298e1bf8a62988705640b74c418dc61bea61fcb67083d30f61fe86ea94c70de454e809514c530ee23e8479005e0cbc1968393161930e62308438986f0e4c5824a9f87260cb2500ca01153d30d627f853c8deb1a2437a4c31833630c25decbbd01dd30ce19f81b0986300d42468af5185f2bbc0b74be787062f9a616c4790ad930ae206840b182930a627c86c8984f013c1c280828ddb1b8c3764c2589f21baa5fdc33d17f5308e1ca8b5a85cb03e417280f484b7096c2c74c2183da2baa60ecc1d0175307e21c84350b06170c2b64c1d801a018a60dc3b7079d30660718508982f104c2088c15893212a42b64481973e2b94575418b831612040af4c138b0212ba608c3870d911c4e3498712827704ec09e8254981f0efc1f041bb86ca03e42e7828a80af13ec0dd405580aa015c12a4bcd86de2f325a2c383168930360e8802098172fcc1b24c0996a22bda603c039035201b2602c05d04a9300e27f8af780f62bda39bc43b01f20b961728736979b12ac5e64af583362bd23a3c3950e8d300635d866a9403026c5004bff86ee077401e807e97fb13fc5c74bdd8afe2f725fdc36f09422cda5fcc3d517e92fde234843897eb0e0c25a831c97e7140c5f8c5010ad92fbe0918b0097db08a40f184b10a752fae1ea82d6973f13ec0ac8b9e97d32dfc2b6850306c92f9e27d86ea97cb0dbc1b24be38b42192a5ecc36f17b12f8627f8b2697970e245e54bdf82ba12f42424bdd84da16c25edc02d02f52f662558b7897af09b41194bd584522c8c5754bd3882215b25e8c3730a322f3e3018b7f06c92f3627f81d10a392f2e092808297930dcc319c5fd0a31173602084ab06310b9e17385cd0c652c7624f8b1c978f11e42634bc58ca2183a5e1c38b03da1d4a5e0c35106b614725dfc3b707bd2ef634d834e97770fdc20d4bb9894614725dbc36f095214842c18318976b160c3074bb38dbe19d25d8c36f0942147222bc62108ad2ebe055810101d52eb65748082975705640dd4ba9897e0ca257bc39915ed2e9e2438314974b161c2574ba380a600ba5d0c35f0c3519be27c81590cde1bd23aac15d0ea92e7e0f681ba973b13042424b9b893a12b42b64b99881e186a5cbc6210cc12d561e3841e969b02ac0774b45896a08a2373c2290a5e1ce43734b43808a018a59dc3d50e892c9e1ca8b448ecb01140414763872a0caa3aac497097612123a9c04501091d3e1cb805901191d362e682e705151d2e09285a5001a020a3a3c4bf065906be02c87248347068c0d782548e8b013c16b474386da2cda314c3790749186e1cc8b428c330e6431445a580e62c9a0c2c591030906e603a81b8837f01d40df41c180ea07020dec0750379163e2c685a48643163c30d431f8b1e1862078c07301e103be03980ee863b0c0c18e422986060c82075c07301d5021e0388086842f085c114408980e20222041c07101050b5e181831e85030b5c1404737843a2d52392c39516751b4e1cc8b4c8aaf1d2c2ab42398e9608e2337c6d30cdd1af636986bc8d57)) (q (ReplayFast.packedGroup 6 0x1ac3ce807b01ca0a3c2ad8b03047a1e1c015801d029605ec11840e58f0e01ac3ce8b110f9a18d403c829305f61e9416a80e5056a1f2c0a5878104ba0bbc36a87570b6e14940a682e30f8e080c293818d0f89053607282fb0f0e08540a5c06b0f3a0ad43e58b110f9a345c1b1807706ba08243e3853d0f22143c2958a3c81cb01ac3ce8b110f9a0bec3d282d5052618d403d879504ae0bbc36a875701ca08243e387910fa61f2c2e382b90c020a443ba824d047a02dc3d6871d0edd03963d28b110f9a0b5431a879504ae0bbc36c86c300f61e043c182170aea1f2c2e3829105c60852035c06b0f4a0bec68b806b0f4a0394108878700560074109820b02f61f1c3c88267036e2b4a072c06b0f4a084403587a505f6342c105879080d7345c0a5806b0f2a1eec12d876f01ca05440a6425b8f76052c0358d1702aa03920a6c0b70ee903963c38d071a1901ae0a58787052e0b3c31a806b0f02097417786d50dae1b343ab871b0f760a5c167863500f601dc12d814d0ef603943ba815119ee1f2c2dd87c70bd2105c08c414d829a2c645ca8cf90f99096e645825b043101ae0a58787052e0b3c31a807700f21eec3d883af00d602941048151029a1e4417987750ef61b5407286cd0501096e3e685bb0ca61f2a0a5c7c71a2e052c18f825f0db21d24357825b0f9618d4107878104ba15bc3e486550f7515be2b784dd0b1d096e31a86510f92098436782bf0f2a096c26e820f0f011b3e03b81e102c2083c10387810f2213740c1819e863f0a6c3e586530f75097e167863505e1052e16786350f9a0c7c3b086710296097c3ba829905e1097e16786350f76097c3e5829b05e3083c177825d0f01097e161842f1a31052e31a87cd063e1d84338875b0d9e347c167829919160bc4072825f0ef6052c3b7431f863e081c3c84d1780f60d8c1ab85190bfe2c1c3ce85fd1a2e1e9468c8d1b1a3f1dd468ec1510f75346e68c807b00ee0a644d980e50ef605343dd4d1980f601dc08e87750532271a68bc36306ae084428e4d1580f62c0c147823d0ab616ca133c2670b0a08c2689c65b04de2bca688c2950f2a161414a82370f29343e3b783eb0f6d343603b802b003a05fc4e14d0b8f2a01dc3c381b7053a27b2569c7cb0a1e0a8c56945e98a1e191c2f44cf18f3a0a4c3ca807b00ee1f2c16485750b7633c2684ca49149609e45214d0780ee2714682c1c713a5340e0898cfa8b7f15e42d6431f8a5619042df831e9a0301ec03b8949129e09e44a84ce380f6338a174c2e90c6133fe171853c99fb00ac00e8bdd0ebe05f2624c02b003a05fc107817c856f01ec15b8b068f0b081c3c24695806e31220dec6b30d2a06f40dc834d002603ba67cc43f19f133ee300843899f316fc1904cf780f601dc160842f023933ce2bf8cf299eb10c40718aec99e709b42d94cf18232105c2f34cef84da15fc1184ced870a2fb2675c2390d7e07ca0a2c58b028933a62ff851e99cf1cac28a4ce58eae1ab2671c2e3160505260a4861a99c3182428f471d813e0382312c011010908ae312813708b506b6344871c807300e411581ad02ed336e08a8cda99bf043403f4cdd8c0e15b2631cc630d092a7e1c48a9e99b700f40ec807e99b331141d5406580960194314453380b21bfc2998739069a14b266bc04f168933561e383ec975b2d9c20e4063975a018a38fc01b0e3d2ece01388cd06592bd601a8af48e7714bc35ec6bd0e752d9603380b996ca02e234ecbb300cd0d2e1bf8045074a0196622806486930d2400a834b19a209e434e8cd38d7606fa668c279020603ba097c0b1025e03d2299c3970dfe1bdc39c86ef0892111409183d1011a0cc40f184b10a65333e0f68b2e98df0d4c637431780760c5a666c37d0a8e0e9a3a2c3850e892de61b38b78997b13fc1b98c8116ee0d92651c4a306ee077457c4bed809e2ba436f8bed010908b60bd802102ba08b42b6434f80e613e40e48279069e1b2c34d86bb01de004c64b4c6b874e3016395851295b30cf459b4ac986ce0ccc18847458dbe2ba4027874501060f446514229809608a2533c5d50a21262e24c84a910eb2dfc219486f8946146a436c36706660c4a40ec0b30785206e17b8214901717fc28d47f7866a2de202dc05b18091f861b88312885b043463543e18aa60eaa0b4c42d0b0a180c2c185810c0e0f841b684d3063232f45648031131603644c5816901ba02540518a6719822b620b4c7f7101605a40b387e9041e1f821f0c42d0bf2161430185830b0215e42af836d09a60c4465e8ccb13ce257411380d910da21d43fb83e50b4221bc51b833507c1206640d881d052a2062665c03f0631331e38083a699871bf41d1442d8b0616042168cbd085e160c2c28cc3085a180c2c08607198e05342698319003e00fc64e8a0912ba279c4de80d9044e03fc3ea4cc9808a0d1a663c42d063200fc4e94cc580b20e5c1954ba9872a2ea2661c603198a330a1f0c0cb07c10eb619583ad072611c2662c1550132274a661c15501b93306022837f18a932fe35981b8909f0db418c45f98c0617e42c18581109d32f601d831899730e143a24b7d86fe0e8a54fc1250ec9213e1b68319007e28fa426c36d0621212e21485830c15114622882eb0c61211e1ba811500fd20be1f08a9f07bd09962c68265018608e2415cb9b09a7010418c44d189a6) (q (ReplayFast.packedGroup 6 0x130c0c7475398c61d4a5c3c41506c91cc62ef873096e712fc5d488bb0a6e14ac1ef85670c5d2d6e1c486c8967717743984b35839a08523d5c5890f552cc6029832e80b7016c1ed83309643153c656454589ee15142884b1989ee150c2884063808a018a58ac597042d2c361fb84189613100c3a247318a8a1cc2311c5950b2e198a278c395097e13c445d862303492b7e27b85470a292b5627b85470a251d1e37a80fa8b571a14371867289e30e5425f874709e222ec02e85ab04aa188e0fe8623042d06f613c81bc8f0304243c0471b82ba00ba2f2c5e50e36199a567c37d159d2b4e1c3871c8177036408080ba8c33118c2018618959f13dc2974aa987a2048c29f4a6987a21172506c54706fa311a48fc3a91882052a3f0c72b07411f4e03a8c288f9b178c081841c8f971bec1d442e185c218c23e4c1c90a291f1e0f182168f8b173c14747bf89860cc23ddc1590f73089c0b5470f80ea1c3a3dbc40318711cc627b85148ba7189c2e9472380e61cc20c2c7210e4606123d8c62108c2198a3d6c21b043e05f23d2c6d3147d0d3e27c81c7175508061fe8103069d04f609e82010e9d1d7e1cb875e8f3b13e462186ab0a2d1e561ba8cde8f230dd43c3c10d081210ea3c1c10d0f03102407b471d80e61c723bdcc1f06c915be1ba856e8d9f13fc3674775803e2f6a3b7c2f905991d861a9835f0a3d1d7e2cc859b00b20cc23aec1d50eb7182428d47578b320cc23aac1d50ae1015e0ac80568ea30dcc5f4474986e614641af84328e7b13fc5ac473186f61c7620086c88e1f0fdc27d8c1081f3088410e80f88deb104c5e946db8df20ea236cc5a107e508ce648858504651b5e1638107052103ce16380f305991b562cc8c5c8d9f12fc5c246cd86e61824362c11316591b0e1c38b868ac3158461d46b187121bd2357c07517cd1a4e1be8c748d1f0ff4668434995c233f2115c4670455005e00b83488ce70e1459d467186ee315a32bc1d1177111de1838476887b0e1421e443788d210da329c1331731061626781848bd30dd466d42bb85760512133c2bd04cd179e01f87e08b9b0dc466545b78a0a1d522bdc59b161913a62bd84e88b1f13ec0df457595ce03c22b8c37319c115be2048b8e8aab102408484388a7f0fdc223453996421122295c7bf0a6d149e347867b068d137626e891e886b100c231843489cf129c59a44e58a9e0e9226ec09b127910b601f8b3088370cdc59b43e586f208a218fc409021e10ea179c133081e041c07a42f187260d92177c1910b3a13ca171c3d107e10b7e33987510bcd0b560ee852085a72ce433f86931839096e12d8a0c857f00d415f42d18afa16b2167c3cb08422d6a161c33b094e2de215fc19b0e610ade1bc8c52856b012c0a542998676320a144c41b06f61c3c661428386de1732140c03b066e0c4a12fc19b006a0d2a12ec3750859096e04d8aa884b313dc2a1851284af153c31442178a7e0d6c29c418386ee01fa0a6c07304f213ec5de414b87022faa072c0cb01bd02de5b989c680d70d8c1ab8077005600741ae806b016e1e1c07287c9029a1e0410982090f4a1f1c28e87910c92060c0db82170f3a052c588817f0f9a14f415a852b0f96143c56f418381ca1f240a6878104261e943e3864900d601dc4fe414d816e1e1c035836306ae01dc0a681830a3a27f410bc1c7147d060e0a680b7003a00ac0c8817b00d6052a0a6c0b706c60d5c28e87c701ca1f2403586490c8618f43d287cb0f761f3432b85c10f72212c1f287b681cb02dc035836306ae00ac00e8bdd02fe1f1c28e80e50f96344c2bc8af30f4a09c43c08783029619043e687bb16221704646860d085e0b120a5c07713d503961ab8363016e14743e3878700d60d7428780e502961e04109820909ce1e943c887c50a76191c2948ade8297039426680b70f0e1f1c287806b17ba1e542ba82b106ae0d8c28e802b003a05fc12c8783042e2b3c36286470d621e940cf820b03061e42072c0b70f0e1f1c287835706c61474015801d00d62f740bf875f0b6a1e043d287830c8e2b3a05bc06b04221e9407287cb056e1e7405b8293052a0a6468887950eea07445ee8585191233d468787c8816f08443d282070f220b44107878104ba1f1c03580b702961f2426e864905de053436c850b0d5e1b3a0a5c0b701ca1f2c10887a5041e1e0412e87c7040e1e440358077005600742bc8bdd0b5a05f426681e10a160534320814b0f990536168807905de2b5453486db03da1cf42aa40b781ca1f2c10887a5040e1e4416887c7041e1e0403582bf05861e543ba814d0f920a0c05b876e829b097426e85710c922c520a5c06b06c60d742bc8af30b5a08f4584853b09ca1ec2072c2110f4a081c3c882d1041e1e0412e87c700d60d8c1ab80770baa191c28c80e505de1b6436a86d70e921d5c38d856f0fa61f243e68bdd162231240f082c91a3a33c2072c36306ae175428c82110f4a083c3c0825d0f8e081c3c8806b05260a6c154879d0f2a2c445ee87cd0f921f4c67286ce80d701dc31a8d1700d61e7458887cd01ca0adc3e5820f0422081c3c087a50f221f1c32f825d03060b543e9875d0ec21abc33882f10526078468a8161099a067a072c06b0f3a039416f87a50f0e338c3c8807b160e1f2c156828905a62c443e6863502961e5412b82ef0f8e1b543ab87d28297) (ReplayFast.packedGroup 6 0x1c9c5d38bf6914318f432086391141234e32388d2974f192431f8ba697ef18f431b889c974f1914468456b849215ac1ef4859908a216431d885a95cf04945d78ae7184d1ba602582b50cff1ba433f83468a6b14d40c68774972f106c19b80530ac223fa5b0c3ab0df619e46644b59821a075c01f807e8ce70e8c6208672967b17f45fb4b378ec210e223dc03b166e0c4c2c3847b095d2cbe1db832a9513025405442f1881e01ec17849e593ca026c54442d3878e0b4a592cc4f191d26ce0998c9c9243119c5cb491b881610341af83990c42321428e85370bee30b248bc0770bce24465b0877e920b077c481c5ff190923fe20d8ba5050115f61be83a288eb15f460d41858b2211d40c248f991f2225432088c891f3192431e889891db280c08089b29073140424247f1982a106a3c9c40308ae2c94369477f86da32022d8c3730bfa32121b1c03d18ed091e2be85b0802701d434b86b500261baa122cc7907c908ee00d8ba6844301641cb832c81d71a5c075421d87322d6210dc1d10356128c01040f9821203e20b3c4ff06e63202070c279107101ae01980d9165d017e02f88dd0136246a02fc7f10102038412382490fea08843a9805f167a0d8c5d8820f0fea03843f8839f04421d4c25082470492020402f8b3d06c62ec40ea8a6300d601ec46e809b11f2091411d821d043623fc47682790f26059c3bf422191ba026c48b80e10fe21fd41bf8903008a23e457f867515d2021433b86a50336237404d803502c2091c122823b049223fc110815918521ee448248f991ba026c63588f89207237404d88d68feb027c46e475386de1d4a3f8c8dd012a237404d88e68ea7128419a831481c300fc66588e706fe0384020803b007e237448d88d7008a1d4c110c23b048e078c66d892109fe075417c8bb103660852070cccb008200ec01f803111ba091c122823b0492087410d822119a2246c47388f9120a0dfc11380d901c2018c3f88c6302460c2c3fa88ff078e09e44888c9d1205336e1238245047609240f688fe99a300ec01f88d69997025446e4cc386de128428c421f85520a6c43141dd807e077410f4c9f8542325a600cc01192d310e0ac80371885324608a8c8d83a610b2635c1d1043f087c10d84ab02fd237663588dd11e51cf61cc873c991703640198cc09253089c06c87f291bb24a41bf8077007e2cf4021809918b2237263ac39f014931ce0cd8b5c98d7023c479427b86de0cd413d4ba386e62ff2533c4b1132707fc1ce84ff0a751bf637e88408ffb087c1108ba28ff7043407c410f821e03e23ebc1df030503e620480f880fb01f43eb42c183aa06ac251886f058200823fcc37317e2180c28d41a7833601a2005c00b0022329a0d0c059072e1d7c0d081a7027631d23f7c33504d91f8e25884d505c60cc23eac2fb0cbd1dd623f84c684db129c136449f8eea03d2249c49f09251e9e36a8bf28db70d6421d40a9811e02a234ecca10db5179656a872f0dfe31fa294c6f9199909de0e48ade815302a44e5426d80820db418a40d383a212ac28d40a98152024c4a580d318fa2742134c36d172601044278487093a14445bf8c7281a7024c4a5804b11ee23cc18d852501a632244e9422f8a8e15244c940d3894e01040d5809303a20a0c606886f176205ec38f87750b161e9c06e850117e6056c10a84cb076e022c0694189867e2f62069c4eb01a609b40c440a98152270a102c48714cd02a613480a91395052e349872b167502a601a809301ba02a406c869d13a2322c4e984a1138a07144e3875b1016275c23985e48153024c06e803501b21a744e88c8b13a6128405481d510161fac2a589d6815300d406c869d13a20c6c29289c7045e089c0548121139a04143ea40a981b200d434e89d113a6089c3fd854b13ae12843fc87e3138a056403a836f11e223d40258303082e17f43fe85190ae614040a586e10d4a1ad400c816b0b1e02a40c9819704ed052e3fd854b13ae23dc479804b07ca052c29489cf0fde1184102883b18d5322e0258c89868e31146664c8382b22a4a63ac209011931ae5bf836d08c210cc33083cb0c3e15b2117c2370b1208ba2f2c54b101909a6049894a845f33bc11b822f04d213ac2ae823f099509ee250831084ef09dc13d85e48eb70754250875a98c70dbc3f982370952162c1884c5d838a09e42c746ed86060fdc37682b498af17742a2469d8096066c34e8b448d2b01d434a4c49820a178c20f4be797e62f9a5fcc1c709f212342a78c6a8f971f2c5fc473b888214b202bc4fb0e76015a26cc4d902d51f2e37187ca8c1b159c306458f82b2163a621c22702e5062603c81fb031130ee13c8886920723bc476825491ff240c47f8254987327bc0e289fe985323fc0e28904983f154c52040f3859a03cc08c49438aa60e823e1c55f0f8522de2fa8cdc905b16642cb82171285134626888b7116613544164c118eea069c0d08254961317f4234874881df08fc07741b58cee06d400c4203871e117c58440ef847a080a009c343068a03bc00981be97db075428d860517e1202e0ea880a97d70d7c21d4a7386fa29ca5f4c4cb09d52f9e30483730a412f6e57486f707452f4e1c58401024a327a398c7310e561a4a3e3c4b10f8d2ef61c2839917d907e60fc81fd04a929a60918a68977302cc2b64b998336310a0c7c0590342)))) (q (q (ReplayFast.packedGroup 6 0x2f2317cb7719c218ba5c6c30307ee2e320a1c14300a9332e2a78cf717aa32d40628cca8bcb12342f24ccb85b633aa653c2fd0cc9311e1bc8745188d31c6105865e97bf19cc5194bc58b8215e45e24b6393d207144fd45a78b2a165c32f42498b4e15b202dc24900b515860898560954b075467442d588c231c20eec1dd05a90ab60298ca685470ab415148d38c82234a080c10115490e3e1c78b62892f125c5ef47f7894e1fda585c2731615316e1b78c5a8cb715e432d405d872a01725b9c3851995246e1ca8b7286a70d4c48d405b8482016a550c37315411e4e23087929a33049406f46c78e9a2d3a356cced0ded067e36386ad033d2e9e2068ba68f3b071c3ce4c0b86de302a68bc1ed13e534564db8101143511ee1aa847a9a2301ec2048ba28c1b157c3064d0f87fa04045b54d0d878e03641f64c93820e04cc6494d0b89fe0e4429e4855883a1be2429c37b128506361c8818d099214da32dc65b17ad18f642888550c7a214a683c6d106de0c525d4c1fd04391b9e19a8ba887070e0c37341d983b210b2682c9c7020a2732544c097151113a6274851a811b100c21c405580aa0232123c26f048d063629b818d0a79340e1b784ab0a3933ee1b7831297cf13fc29b47fd892605d20edc1db17cd191646088c30c8a224a2b0c46919f50d861b6828107960f3420d8053066e00ec1ac8361080e0ca43fe85610ad9323657082d1109d248617e89208ef70f2c5bf877a8653166c2cc8328804f0db4202840717160c441e6835906be2dfc25e8485004e0cb22dbc0411726129c2db884f181f2dfc1e58b51191d15c630485708da330ac60746a189f2071c28942d987ee177420c410b8216323210cc2d9043204b435086d099fb0d9c18842c985220b22638c4031a05107638586eb18e210720c1c1d703052d6e1fb8b5a9503026c54040e9806e02ac074428987ee0a22240c1ed038e1202618c159186133e66278bc8964f33c45934cf7984e1c0412b4ce599ca27122bac125153e10042ba48b191622a7a521c0df01d72a7c0928401015603ac34144c3871e102c1b2405d80ba130c19643a196d20e824d7c39d0849259e1dc83ce81bf259c4d740c7818e037a136c33d04d9259e521809912cd304657883a496eb13e40e48b7494f301146444a4399ee290c6088c8b14f1097e2a7825e99ef023c4d74425885610942188b5e996713fc3aa42cf879a0b3a608c09d135d2ffe0cd8a8a816302c460844e189fe11b410e847287d301a41f484e096b701c45ad4bd784de16ba2bfc57f17ad03460688cb2905f0edc4174bf790561f4428f458f838a163a16acbff06ea12ac1418c4f08620b5259bc1df022a182459b48f386fe0df44d548e78602248246bc1ab00411fd602281ed190d02ee05580ba8cdf19bc3fa890b014623ca3fac09b013a109a337c8dd0136237404a87f511ae322c47340e980e2071c0ac866f01d219a434186b70106039c64b48a591422fdc452445f86d2117a67ac03300c92b965728cba8d2b0c0c1c2869499e31c9400d833517520d542838313062a0edc5c546c785b6030c36340e98d6a0564612801901d2325a605c4a9181515c65f585708f431e844e645638ac60f3a5a1c37f1685339668289c2962f0dbc18c46db86a21b6a3dfc05d072a1efa0adc15b02f523b658b88ec815302a44b94cad93aa02a44e44beb86aa2faa653cb3106560e544664c6f8b2a165c32e4c69894613ca58bc0ff162d02ee01983c7017531063a2867497ab18a46208cb8974f141c1b24b6388ca2d8a5ccc04b15e12e1e57884e4968b013c5a28549174d115e1c28cb919960f441af84568407080c33a4b71809e0e145ea4afd8b5a2b842bc8518897313fc1ba810d0812075c25c82e50a3d20ae2e4862a82ff2e6c415856d0b1605fa0bac079073a2bf20b6c35518d1001e0ba800702d911f623e815e90ef21dc14a889694f700d45cc46ed94122dc453d438187021bb2241c15f0ad215942418b86864f15ec017832701a20f8a62ac1251085302e6158c0a983b30ac6374c0f89fe0e645f24a0d994e28325d3cc4119592a9605583fd00662a925cbc04b18a92d665a8877e90cb1d141af8cec88bf117c42fc38f07611a560278694854f190446542a385620a8c42f4297852e0ab415388648e4f22843938ba7113d2cf601d8b968fe30dbc3f8406d80760cdc029806c9143184c450493386ee2d62482c373167915be03d856e9173153c45c46af86061aba30cc377120904de09b861890df0744437444f819e113a066c0cd181d109e46e8932859f109c16741bb80f606ea337c0750cdd14ce1c3853296cb00cc5b247ad80663072116c7ad045933862e483648cfb19b433e4aa5878e2dac38980ba941328245524cdf86e233741b14a098136282266ec0fd05a5336e2c383ce99a319d41a34ccb809e18841cc8bd58a7a14dc0f184b117a919ce1bf8672959f151c5674c79807e1d4a63bc4c110712a862fe876116792816502809b15412d0e1d28c45168513c619a84f0985f00d461788be98d71c9400d875298ab0de462a42d3806603641694c638ad212ba616c5370a562dda614c35b0a312bbe0338aef1731306e1ef824d051503ee06780fa977f0ca445dc8bb177d113e2278bbe96472c8c65c45438a8612d427b83830a5d2fde5d3872711a72e9c46948a19142) (ReplayFast.packedGroup 6 0x1944a58093132e02a45fd89d30ce6273c4e1804f067a00ec47b8379060623744e28ce509f21afc1b68743062612941e580e91812037a35fc673139e0e64038837906060e7c5be86f90dee1bac35f83f50c4211cc3a240a98f722fec032839f015210744ea89970e96274a3dcc065073e02a420e80a489df16642ca84ee869f13e41a78b530d911dee310846c8e971ac44e2438383da13ec1c14737838a2e7a371c4ff17791b262a78ae2899f310c267816a89b3136462146bf8d661b7c5d587c708791a0e5cf8b5315bd15ce2a783e4883b1074648809900ca023c4b18973083a25c42b9839f12de1a0c4be81c909f21afc4bd8c330a9e195412b46bf92de0c0c027837f11be01dc46e867312f2100c3bf868916a20f2c2e686af094e037c074896c8d5f0dd408680b30e6d1a261e684a50b991a0e4b7803f12e20dd40eb89330ce22f3427f8c850b62037c4bd896d176e2c1c4c082790aa6089c11b88628ae71074032809912e6023c4b1897f12de3084358868512fa1b8c3388cd712f51076032809912e6023c4b189770d1225bc0e9830306fe01c420e897d09f2042c21680df01fa0ff4364870916d510760e98303009e0dfc46f807711ba0ddc2b9897f15f2042c21686d101be03f420e89788ae7308434185730d5d1a2604c806512ee25cc047896312e21a244be86bf12fe25bc27c830306fe01c41f2855113022df437c86f7184a328457486df07ea25e46138cb9073218845344491844e00dc0ac81c906061be437b86a5184a030c36f816b07f60fe4248818508791afe4b8854712de30845958b748d130264032897712e60c0c047896306fe01c446f807711ba075c1bb803f085a03f4344897f15f21b4442a89788d13013c63d897b094225bc58b8c21078a1a22358cc210e023332333c4f900e20de418183a30df21bdc35a8c2519422ba436f81bf07f6309c65c80c5043119562438c048ca31be43858d0e8c531d2c37b459189fe2dca20ec3fd00e62f2c20e868287cb1f845ba4289820a0a22160c5d1051d080600b820085771a943dc426597260db41ce8079062a0c4c24e89af059e1dea0f0c227046e078441e41738b322c52032c06502e607ce01a85ba833f074c423419389fe0e744c98cab0976064a075c0df01fe03aa0c3c1c515c901fe0e28c4280cb05cc032807f033e27445cc825680ff01940c3807f179a274a03fc065033e05cc02589d118f62752032c1870082067c0b9804b0606018446e839f06e2073c047807f00ca199c0f9854f1272295454b84f919ba2adc3ca80df0d62099455e41f3830e01945e682bb03e62ae215dc18700ca2f340cf808f14ae24ec02081cf06e201fc07e806111ba0e7c3ca80df015622c455f8265867e245a0f9ccdf030d01a652487fd149501960cf817305760b04032854f0a8e2b0a032c173033e061c04782bb0582012c1bc83030c521be4594806518f624f452c83e5090e01a427c86510a262aec0e485e9154d01a645c8cf705b6091425b804b18f618a437d86790dfe19b42c88ccb03e6067435f806904ca138a328cb2916ea3094553857387fa042c06f43e5833e01841cf8c3280cb09142c880648583012c5608c7b15890aee0cf8ce9030d085e0f68a9480cb18a437b8ae9126e29545758065184d061e4e1819f13ca24bc496817306f20c0c030839f042e14940478a4705762a2c2a78257117233dc5ea82450df2061c1608ccb033a33d2160ca8b06e201dc61283f508862a1c1cc83650a0a30cc5d2833f0bcd0aee038803f06e201dc49888dd03ae2be40c186d101fa2a1c15d885515090aee01f818301fa24cc5214217809631ec546419f80c20e7c0cf82bb058202940b98bcd13a6129c0d5804b06f223744e2807509f2199c2a889d7042e12c433f83e4842f0e740ff80790daa2e14275821706be19543108651139e2d7c5c689cc8583067c030839f195a029215dc9c3033f05cc025837906e20b040cf81cf011e06ac253836311ae173407e82bb0ae608540f18a8f0a8e154459c8a4d14b72f6c65d4a4d82e6293452d86e90f26294a59cc06b14b12a3e0358a5680cb00cc0324a4d85a62942131c1ed00d5067e0258a8b0ae6151c2a88a8d151e023c523819f19a2012c57486df19761f1c1f2419f8c4219cc5434065848a061c0328b4304c6067a160c03f02e6075c33884a103062c5c0478c5b176203f41e28501149a06ac10d82c10afe056c5f44a4d94fe2a145238a8d18421a263448b38827715244e840558276015242ac3f710aa21023fec4f90392144a390c40318cd199e2b981728b7703645cb457380962bc4314448b86de2be4642807903fe0e744c981750da217142648c1504a208fc125841102850ed6622884082e705cc4e4419389fe0e7403c83730ffa2f420b9c08f1499030e27c815916521a9435a8517193e05ca00cc04506fe01c401a834b16860e946438193032e1be437b8b290d6a2ba404180c305b6199c11c86bf03e605640e384f9192e145428985bb0ae6122c390830500320ed46124ceb83ae316a526cc8b14992b960f68ae5173d2ebe0918139175e037a674c061073e0622656c39f195902a604980a912fd05ee0bd802102ba162c2b64ce18dd22872657c6e912a92dde0f68cae857710b415d85cc8b0f01ec2098c228183161c5b640bd878a0c5a002c0c1000a)) (q (ReplayFast.packedGroup 6 0x12ce2598c8b02b60c6c032805110aa2f3404f895c8967056c0288bcd0636019442a80951351128e1b98632812302444d2443d8c4e2dc2210c85512710f4e04889ac84af02444cd41f1934602444ab415b90aa056c18d806504ae0de40f883a286430ff43e641f190aa1bec33c8c6103e1056e0ad831b00ca2a241908245013e21544a386b1129d0c8642a8742850f041c14380f6856b0f2c1414257813e0626645895e82b7062402884a306360dbc02081d1043606ac32b815b0a02132c2758bdd101615fa122c0330b75062618d806500a20e7c04f8188819b140c3e34051819a215402883d313ce095c37b86df0dfe1c542a783790636019404f894d009631f4122852313d212c41e882b513c602544cc8cf7190e048c0f18b810a8227843098621064227aa1e9c31b07a60f7604a806487a70f4c42a805107ba278c1cc84ff019a26642c889eb0d5a0f821eec31b00ca0ad602888551276014442a88410dee1b7c15a43d380a2033442a89e918fa31ec4a6804f012626621cdc9f5140a0ade0ac88f680a3033402882b715e90c762d1859f02f102a61fd86be80a325cc054837907461bdc36f805110aa0dbc1cd895f063a2564601865112910c7642a837907aa19cc18e8a67128d0e6e066837907461bdc36f885519ae2a244a340a980a203342668855073e0c6c4b98957067e0e6c054895f07a625640b38591003a258464685a10f690f4e339839a8153033442a84b50a9202a44a7439b92e60c6c1cf80cd099a0cfc42a805112ae0dcc46d850b00be251c1cd81750d7a101c202895907ba0f544538421182a0c421cdc07912e60c6c1cf80cd099a0cfc42a805112ae257c25a85490f9625641cd840317ca140426288b285b70dcc2fe863308d212a424c830910e90146066885506f2164c028895d012626a40278c7b147a2df433986f714662ba436f8c2715d632e421e8123018a078c16d83d107a612c425985410c26188451f85a10aa6024c4d48b7d0dfe1c5432585db096d15061cc845d06be150225bc91d1232192c2eb85570d3e1944096419988ce2192028c593019a21542a78257091a1be437f86f7165219b436f86a10332014425b43218bba2f8a0f8c95f012626aa028c2570dee1b7c37f87390df22ca42a78379096a335c27b8c7b13022c6462b85430a5a01442ec82dd06421b040f84593819a21542c9895d1456024c4d485bd0a92154c51e8a3f17be1b4e369872102460f445918c268b7b215404989a90b7a28f442a804f123e28cc1cc84030636311c23180648b7b215404989a9009e31ec0664593819a16f4066854f091a095c37c8b290d421bfc33681990dee1b7c42a84b7935e2f5421e8593096e23f466549af819a153c24682570df22ca43508855129e03342a7848d04ae1be459486a110aa024c4cd41998332168c27145bd84ae1bfc33687390df22ca437b848d0a9e0de425a87cb09ee31ec12c8b190a862e0c296800b039616842cf85bd05ba32c4190498184ae1bdc36f86ff0e72153c1bc84b509ee31ec5fa852d0882002a32ecced19a10bfe1b785fd08d21d846378c510a3d07ce1e58c150c3a197433082ff0b6503360668c8b03e60c6c0328855012a266249dc673133121961cc88648e8b31041a341f383e6033218cc40905ca10a400f83188dc711a449d44918a8e152c51f44818dd226920b2c1651675033606688550636019404f894c84a702544a340cd8636019404a80cd10aa25cc4ae8947129e2df433986f704a62ba461086e312bd033618d8065012a0c6c032885506f20c0c4b98947009e19cc4ac848112ae0db44a7874501d2252403d80cc8903215446a837906062df437c894f038e120427c8383092125ce18d8967813e019249ec4090ac124ee250866f06022c245e48623189d24e63398958926f184c61a4931933602444a742b5856a02444a6492f97420872496c84b100902f624380bc922f00b422140cd936632042318133019a2cca333c3f7175a0ea2248c1590922199a47bc227038a05aa46ec4f9038e1b2245cc04f0cd219ae335834d19a522c601b866890c71b4457c48558636211e04d80648faf0414169411182221f5a2c4c5890b99194632883a2907b00dc62546998ca20e92334c0ff015601cc0ac82790cd21a645a6483983361ff60ac8c2e8fc30e645d347c7881a0d923a1c74313511ee628d85f717e1094e5188a3317f6256209fc253049e04fc5a446bd92ba251c03c81668c6713fc31945458d7a1b0a0b2c5dd02ca15123a5c5510bba339c1d3474592be12044a7474396fa1bdc5748c2113f112461bc849116f91afe27e86ea883b0e642e2841c8bbf12a44b344bb8dee0eaa221c4bb10710aee0ac82bb0ced10761cc8cab15f60d921c1c0731879019620e806513910cf61848cf88153013c1c1406581521074032833d0352024c1bc830313a2265c35f8071179a274c4e2854f04ae33dc27c8cb517aa1be437f81230dd6078c1e8871507ea110c4e7839908ba184c31089d70b42192c32785df05da2cd44e3433d80ca02a420e86bf13a21d0c049899709fe19cc5be833d139d1d0e4e982570df22ca44e989c3138a339427c86c88be707542f98c848d7f024c4ea89d1168a265a032c065083a252a19ec3990d5902a6054841d00ca252c0498997067a129c56c835106aa1ab45be433d883a) (q (ReplayFast.packedGroup 6 0x1bf21a4c6fb063719e463943118622120c18d834918d60ed664589a686930dbc1a489a5180604044ca4349833600d41bf8c53117d0c6e1fb837b090631ac1b78311006a0e5427f8cab0a16017c42086f90dee1c2c57486ef0636269c0228cc1153e02144dd81e304a614f428c86130baa11141f38b0c8637210437d86790df21a9421f836f006a13fc0cd83b5117e003c18d8aa5093e26b218dc99d11ee266a188c483016e251c1a4895906fe0e5427f8cab0a16017c1b78c6b1806256c4a4894b0622258457e8553063616844a887cf03aa218a18dc3fd02060c6a188cc0312920e5427f8ba90c420c4423388e71606253c29b89510bee09e4260879b08390d2605b8349128d12ce2fb856d098214ea1a4c0b7090631ac4ad836f087e13fc1a48961093f154c2d08afd08d623021a4cc6b12b60dbc1bf84ff154a25441a4894e8937075440d448387ba120a12bc3f706f607fc1da804310821d6412b86f6890702dc01e89531916267a1dac3b515fd02de04c80b68333287c2d08a24816f02dc0cc411d997e1a8a05bc099090602dc688809f01be142c02f8337093e0d8408b89c7174603fc3b840b78a16017c24f8483013e126c285805f072a014c27f836f00760a0420d833705e212643b18329016e04740608d070ee611cc27085eb040e321224dc483013e11b419b87af0935127e241839500a60dbc140841b066e12643b183290be6030224dc39509fe0dbc140841b0bbe2f92245cc3913b9120e01e809912ce283a0c6c18d082a0ef43df42cd84460b32211c85313d507ce25182db08d217f425481f319f510861fb8b6907510f8e37c870b16190e861fb810507410f4e2b380b486a713fc1cc835306c90d6636b876e869304141fb83c719320e8438886a902b20714113803709b10c6e2f08bad12850c462ff892085cb0d441ac82e50a3101be27f8109081201bc48b82e4809701d402540738c7e2092037c373021210241a48518809700dc0ac8279038a19a4055866a807b13fc028866f00e601dc04c808f06ee075c57c8c850b02012c651809b007a126c037819f083a12e45008311149d012e0398377011e026403b8051060613fc1e9806f01361d5464084b914020c4452e896514da2984522803500960c6a188c05106210f4e675807286371004334431181be25d45498aaf025f09e4055857480e72f3427f80730eaa01bc0ea8c5a80e70144039812f00de0dbc5fd8c0319c22552097c07300f613fc1b98c8106220f4c0288a1f143a277c204837314020c6c084812f120a28941f18afd08420f542d0822710e10c46039805106e613fc03d8c81143a2fec657423988120c54188801f08620b92039c051136e108c0288a010606277c4f88073143600dc04983fd04722552211c4ff06e6108c640807900a22804039c0730606277c4f889a1006e02ac13c8159038a22e2211c66f0636122c241814383fe0e7461a837302ea01e427f814309461464317842305d62c5c00d8758891719bc0c9848380a226840288a010606013c4ef8a1d13e210044584481820626da210c373046e162c301843a87a701444e543c1814e31921a4c6030be22ee41724171809e05c2130c3490f69095e3778245873a048c0458937089101be028806f1436026c55641718b562f2a037c05100de287c04d8ab080df19bc03784ff00a22f3412281710136277c4aa8af50cea33b41cc8ce082e30dbc02881711396075c57c8051139624d406f807715ce1b445574171979a0dbc02889cb03ae042c57c8a01090e01444ba8a8300662bd40cd82270cee1a946418170848b014404c8199813e272a037c50b00dd050e1ce81ff09fe32ac1b7899300f21b4412981990992094411f8095028507c61b78af8831b105424183c1005d01be02881f1048a07c40c681d7179a01ba11cc04b0cd106360f889a7031a08e44cc803704ae251c0cd8af50cee1a9403781d5133a1eec4cd425780a202844d0425380f6305c1b241f183e2025c028808f144107c60c68239011e0c6c04b809300a2255450f89f10066277c57a819b02b219dc352816b044e07c40ea8a00831b070c028831b047207c4122806f80a20dbc57c8c8500de026c04e8a4e80df13fc1b7866f00a20c0c18d89a111d6269c4cc80a1031a251c2e0804b15ea305433b848109fe300c2618cb700de20f44cd41f18cde023c0f88993012a1664245423980a22f341228bcd047109164d4809d14e108e604781f1812e28820ccc24b099214aa0adcb930cde12ac5c482b503a206ac3d38bb0825b137c23b831c818b07244cd4051848a0142048c0951335014618d8065013e215418d806500a202444ac846310aa0c6c032815b00a20244259895904a60e6420186d3096e311a048c6730636019442a8095013e251a028c31b00ca027c0288071096a12cc0ad831b00ca21541bc830311b223544a78957084213e41cc8b7d0df21bfc37b86eb07061c5457486df03320fd44a48aeb184e32e44b0813303ca07a41e880c50aa2177422e812d0c261a7c325864d04c208e2028c4b5096601440ad831b00ca21541bc830303e2094c04981a904ae024427c83a30df21c2c5948c2507060fd44ca81330ca60f4c1e385510bba107c288851501fa121c0e1849e896f15444b044b589660c6c032885506f20c0c33981f107ee210437c8c251261) (ReplayFast.packedGroup 6 0x19bc08d404998d6044401480b700de23840648111140202dc03780ad12ca238c4c188e1005201dc1bb8bfd03ae2be4024809b182e263c4c382c1028234644b481c5104d040e0228389117e1a04042406f822200a4037809b150501be014866f00de0326093810280df00d4014866f011e01dc1bb839503ae32142e28bfd022213fc024811d082a0ef41dc803f0136179c037832508da14ec29b8209178a032455783891a3222bc03140c9819229ba08ec0290cde0ddc0eb8af9072a13fc6558077182e2ff2088c1430052142c02f8111023701dc1bb8bfd072a059c27f81d7190a32ac2d88bcf098230b2088c02902360444014811b03be142c02f811d0205051e1e384208237046c0a1c847005104be2e8828a823704bc014842d072a07c41bb850b00be13fc04d8cab04a6046a097c1d70051049e01481df023b0ddc27f807707320d942058af91956302a088c03f02220192081c07706ee2ff41ca861903be13fc2f98c85195630b430284c10dea15b401f83b900de0c942f3404986ee13fc03b839906ca1f840eb8cab009102be1f18840815b023c014404986a60122037c3950319012628e8b130ec100a6014804913bd00a601e8049141e31ac014405b8c6a11aa014c049016e255402d8a1f033600d40148049134202dc68889b7121e2554485806f015e287202dc0290cde05d2014c395009202dc27f866f1956255450f803503360dbc05681c315f2126425481030da230ac01489f1038a280448185f303322bf42b687b507b2016a081c04909fe0e543378cab06de2be412989b7016e255450e8127134202be0928389108502b6024836f016e255450f819b006a286c1ca84ff195604bc1388af7134226dc05780ad117d02be1b7866f09fe07544818af903322bf43c586d0815b19dc35a86a50d2e19d40cd803512122434500810313e2056413c8a7b037a1a3c0b581bf091e12240f281e9015a02bc112811c825f012405b8955143e287409389a10712066c01a812f18aa26da097c36f006a0e5427f8cab0cde094c57c81d513e222fc15d8a00824f012404a89ca823b13f40bc405b86120f0a024c03d0092277463580b70092279447d82450a16017c0ba805b15d21bdc03789e302de108a02dc0b700922534285805f048a05d44cc80451a2226c45e58cbb13c6078c1d14049816e00f4024895300920914285805f016e04740c98947072a13fc25f85370a560f9c0118331028e00ac5888d11129232cc02d8d0112b204943bc411d809202dc285805f048a05d44a3837f196625444ad8d111292236c4a78159038a09e40378959024a100408e81e303721ae435d869b0d0e03c40068088823b34444a48cb312a2142c02f8395129e09e446d84ff0a7630d4260828d023a1de43cf8797172a154c16d8960823b0e541b984ff06222ff2037ccb309fe059c20181fd074600a4254849919c607e42f885d280930914285805f009204740c9803d1966267c1bf8907006a142c02f84ff024e284c66184a101b2018c092806500de26d2093c03d120e142c02f84ff02ce00740158410823b012401e8a15023a267c0cd8035117e19dc3528245196627bc24587bb13fd047602482450a16017c03c8167028501266358413023a091405b839509fe32ac659837b1a2200d4285805f0a4a04bc0cd816f03e6214c37c86fb0d2e1a9435a8679117e2bfc47488e5133a26544cd800f001a011c024840104f203c409381c502d606e411281f483e726b462a89c082df128c254849916fe2e8c00e81f3014904be4dd89a7140e04bc4fb411d8826091401a850b00be32cc20e819b023a0dfc0228035117e19dc33a86a515d202140f183a30735047668889a5133a26544cd81fd074605640e28279090e078c08e816e883b32cc688850b00be28c44dd8a0713ee059c1d181c504f2338c3c24413848a142c02f81748823330c25086030be2213c2218c4c87cf13fc655837306ca32f424984a2874707f40b38029072a13fc6558c350a76189c26084a903f107f60b3802b00520e5427f8cab06e6146430185f118ee07e6201856d07b20f2c1e1405b872a13fc6558be1097e07f45f3805b0662189c0d281f907b22c7427584430b5105d61ca84ff19560dcc03c899302ea1304188c4050ea212a45e84245816e09144a6824513c209141888c8b13310c4601e824513ba0f9c122803d13ba12d44f14271872a09c2175c37b0a720e8a138c1ff02ea1d3c2298c3484af09c424d4245890602dc12b8957048a268c1bf804506220bac513804506fe00d448983950a16017c27f819b15fe210c33a8679024a2ba437d89b9010a214c03d81e3145e2f941b78253116a104c20884b285d701141bf82eb062328a45f081e314b50bae022837f15fe19d433c8ae90df602140f1873d07c228ba122c2570906107405b825712ae066c188803509060dec21f8079072a13fc0ff874f186a0bac1b78be50c5e0fd4552824514061c5c4f986a5056d10763678a288623095c24184b5144d095e20e8256848b07fc122874e84af120c188825700f20e5427f81ff0d9e14f43a7849f146111161e8844484af0c4424184b700f20e5427f81ff012a095c3a7853d17ca114c4e744b789060c4405b841d12b212d603c839509fe07fc3a7853d093f114c5f2441d89060c441f3c3f706f607fc3a782450e32))))) (q (q (q (ReplayFast.packedGroup 6 0x2d6250850b00be0dbc31a87c3016a02b410982110daa0a7431e8bf1057a160c2e640b58c6a1f0c250850b00be0dbc2ca857917e2075c4ea4073805218d412384a10a3611c40b7406f80b618d4014806f00e6185423880b480e701bc02d80ef0c6a00a403987d108e2046c0a788c1015a08441098851106a0084133887302c616844f2402189560a0c0a28020829f180c31a85ac82371754285805f0c6a046c05682110426214414e883504ce21cc0b18acb159a0abc333411b83e61f0c2ca87410af2196c2b688731126171c4428295154d01ce014805b00de18d42388635016a053c309819304de08cc151406f80b600a42a585531585016e077850b00be0dbc31a802900e618542a5806f17f6128412388c50236016c301842f0852209418c828304f62c1c11b8a63111a0a7c43d411b805218d412384a106de21bc661851b06be11ac1068cc306be23445fd836f0b2a33bc627887b04f6054c44f82a914c501be039861501de01ba05ac635118a0b843e8817480df152c31a802902da01bc3e88155102e016c30184290b5a22f41f588ce80df00a42a5816d013e0dbc31a8157031201bc31882e710560b843158bf708a20934125823d0a321cfc2b3855b0b96070c0e8878108fa2f1c0d98231012a054408d843b061e0c2405a802f09a2010c4f28ad115ca29920c4c2d115fa05445f541578052016c0b6406f82ae01ba0b6c635042a0a84119414f8c6a06fa039c09b0c6a00a40288073099a091c0a78189051a05b402d428d8136095a0c4c073099a053c0148635048e0624285805f03be0acc02d41df8422077a039c07303a2026c014829b13d20f8404f86fb0636257a119c635042206fe0ef8175851a05d2039c189013603bc285805f06de18d40148bf7029e0b6c1a6860304660ba421785ad02ae06fc0398a0b0556168444d42e981360ba21a6c02901de026c0c4836f0c6a2fdc16d829d08d60ba615e885085b7146c25582bd10a2055c42c42bd96c6282a159c4a106de330c1af82b3041b01bc10682db02a50ace1af836f0b2a313c0a8843a854f05bc12bc257048701446898a19066a090a0c4c0290311091e41587d1198506262a98189048d095e10880ac83132fec04d8095031226aa0b7c21102de0a9c44b414f80a2026c014814f00b60a6c250851b02db10a4159414f86de18d40148bf701de142c02f825705362ec425082bd015a053c109816d05b71b5462742bd80a2026c285805f0b2a313c159c27b14310a6e014824684af014404d8635048e2ec425085030a362ed4307829d04f615e4245863c848f026c51c40ef8c6a00a40ea825701de091c30a84710429091e077825706de18d401481d517ee0a6c238824685370144077825706de18d401481d517ee11bc3de87c105362ec427a869d15ba0ac619a88a885370754428863505360bdc105821310ba20d41518193057a0acc4398c0d110a058c0db8ac685472f5c58d84a90a350a6e31a81df015a09c45878741106a21cc0b18a8c837f18d414d82da81df06fc01482a306de18d40ea8bf708d6075425080ef0a3506fe01482a306de18d40ea8bf7037e11ac077c2f90c6a03bc05642578c6a00a42a585530562095c3ad834d1471095e15885530a9600a412b810b013201445618c7915ba29f4080898c84af152c12b42b18a9600a4151809b04af00a44ea836f0c6a00a40ea8bf704ae191c320846b05f218d405680ef1195095e31a846b05f20dbc31a802903aa2fdc056816f112e03be04a8af301de095a123c1d50c121d841b986350866064c12381de842b18d415888c505da1f44174817509d208521a7c75f12890d362388373166d0c9604789d486230e5c02c861506f61bdc18885330dde078c258874f194a0cc2188c39700b2152c1c386150dfe1bdc29987390dde12c43618331069a111216dcbf710b50aee27d81ed0a8a1cda158c8c505c2224a152c045030d0a8e31a86090eaa044c0ea82f90ede20ac5ee806e85431f4446241ad953e06b45e941bf86de075417c851b17ee147c254806f0a0616bc3a0823d037d0a761418d030b862ed214dc8570c7e211214bc821110a0a7c43940f7820e03da121c8a9111e190445642338c12074425582830796027c5e087f9171207a61218233024d01ce4118073103d054e21981530875046e08d81e8825f04bc581807b06c90a36318862b047a156c2d7427185a20a0a122c351185105e63e28178815301d4054422580ea20f210fc4050d5d08260e38682826b04d45d7416f8c8e05ba088c597022103062cd80c083fb071c1a741438a0e050a0bfc04102fd009e19a802683f300ac0be41f38aba159430741f180ca2aaa0f4c89d103e0a9443f41939182064c46141df918a230c31d8892837f0be41ac41bd847a16ca0dcc6650ef6197a0c9c637118906365b78a0082f31d3467f8b0282eb19140ba88c70c92225a0bac6470c8622520b7c6391131050e20685d2824f166c3ab411d823a21dc444411d823a0aa4150887c823b218414d88668237087c43c8295111503d607a8a008223160c22a40f58902286a064c6f501e902de31084670cc502b647c8833118218fc449403d807a20241518869053a2202037c8a1114a1c9c4698643114501264358849056222aa01ec2ed052e2022014cbcd022200f4024802901362aaa024c0290092) (ReplayFast.packedGroup 6 0x333437d86f10dfe1ce42a384f7072e0df409c840f0e9e078c298861303a61172079c66f033a00c404580950a4a105c1cf89d303aa0024079857d0df21a5c09a40f3872e01643af80790e9e07ec0d5408b806202540458ccd0dee1bec33c89cf07ee03260058346811719bc0ce8031012a037404a808b01b20e7c20b846d101a152456083351001022e04a84170012022c3d081190275022e20b8009012a0e7c236839700b21d7c03c837d0a4a0324091808b0afa1bdc37789cf02da07cc1e88331119a03cc01780b3032903ce0ea841706160c3440588070b6a33cc2df80f2819307541cb80590ebe01e43a781f7032a15a464a8221066215a42af857b076e03243a382830572057c28d830d005d06561b7819517d9074e1e88d0c832b0dbc254819483570dbc60e8be5035614d4239833107b2302c3dc41ab86de033422c8be508b60f645f9862d181617dc28d41a5812a105c68282d2825f0a2c2e7812e8277105c1cf846d02762082018c031034a074c13741a58062322c04d87d71495065e60c82f0820f1cac28840bf9532061c54540af93ca2a5c0c38aa2806302fc018854706fa322c057899c806302fc0ce8031191626a44d3899d18fe1be438586a51336041c4cc8105050605961e2841f0baa034a083c03503360ada018c335191626a44ce827b0ea612845ec83c50062266c4cc810502b2071411380d9000a1a4434586a90e0605ac17783f281af04cc0d240bf873e02940ce837d0cde099c27b854701ae322c4d38c7f0df21c2c345899b05f201d45fc8999039a00cc1e380d9048e041c00a89a50726040200ac69d161a00542ea82cd017d052e0f689f681af099c0ce866f0296266c3378417033a06ac19a82f902ca01142a3890111fa276401a8c8706962d0c44881ef032e035c17a41658d261be4594854713b200d40b2834a82970cd42a3837d082e06ac1428999074e071c37b814b135a1ecc454870f08ce2692142c5470fe9099e1338c8b1335099e1338285050e092c63f86fb0cf21bc414e82a198e6266214ec28309560f14405829b935a036436c428784c6269a142ca370a921fd44d44267833a105c337800913f2098c4d44009866a0dbc13d875309420754004801b17822cbc5f6425b87061b820cec3dd033907d62b989ee833b0194028809b133e098c4f7419597e6094a006c00d012a0c94006809504b60a140ff808f0e9e06544e7813904cd06560d78059011e27442a788f111ea07fc3a78123073a020420b839f087e0dec1fb884105d61be437f86f70df619b4377867903e60f44198846d09620f5c1f4819d032a2714612878f05ba07d2142c3dd0019096e1cf8029012a023c4e9422b97fe2b020f9c37b0a7d0036645800c83571fdc1aa8497094e06ac19a84ef09ce0d440e688d70e3e038c195858b16d906962338393066a103c64d822b08b60f6c1ec81a50c3e2e2c27981f309d9088e1cf825b004228120b7c223072a0cd4194816e84470e6419a86e7097e0ca41ed83d919e214dc2958627034a2e2c27641018266103c1798b4901ef0a1c0598b9b0163073420780f701620bca006c29b020200344d5839f005226a2006c9ab0cde00320b7c33509e205ba006c051133e23ac1ca800d134e0a1419a86e7097e13c46788551115214dc226891a815f0f944cd400d8a9e0eac37c870b0d161bec33c86f10066343c169834716ba03641e3899501fa0414006819b017e1b644ce8999044626b40e6876f0ca6175405789a48537322c0808996850b23ac4d384f11359040604d8101050a322c1cf829594ae00a452c428d866a06c424a85e706e201dc37380ef0fc20302142c28519162922144c3710fee2a5a142c0df0fae042c337826f039e2a0415f8207105a01945538b27154509be66e842c802f0ff427d807518ba071435d80170d95099e08080de84af01140f68cba849b071c57242018392080210dc1ab18d215fc10d424b97861c0463f419183222cd2124c11308062cb42318399168e22da123c6991329090e1b682d484670db449e423180a228420aec33700a62d04598882f02b908961e38288843f0dfc6638088842b0dfc1f241df86f6077a109c051142908361bf837b134907ce25e824880df01bc19e88a882c70dbc01d8bfb066e0a0420d805309520f3c1db816306ba0caa0efc37f14e506fe2cc832e83670d7423c8b4083270f1c1d0418980a2267a076c1e3024603b20bec56f0a0a0dc41ca840900ee17a45c98c23181e087a004c5590ac5000e00180090d3905d65208469145905be678891a82db3314554874e82c7014c1dd83b7055a00ba0aec351050102d623486230169055e332866119e61874164415588d2180465341538abe318a07bc131050a03da0a8c6b502b208941e08c96829f1ba40f84145808a304208dc36d107e158417e8623004d001e355800681df0cd425f839511761b9a05ac601172601041b682fd0ac210dc2348407080a2dfc3328b9b02ba33cc41b817c815b18445768b9080e719bc0e88b9306de12ac15a8bf080df0dbc4c5874880b7009c13d839716490086285805f0c6a00a4077805b00de2fec250824708e20084462861500a201cc05a8671014a0d3c12b88510ff20ad415e407383be146a010c63500b601bc2388029048e03bc039854b016a19c41538243015a18f410980210579)) (q (ReplayFast.packedGroup 6 0x1b8c4fe411b81e615240a5806a804328b413189f28013000c337800900420624021c05114f22862010c18900860e7c0288a1702b62774032811b03aa1d6c17f8021028d046e0288a19008a27fc0c389ee8087014456d805114d62b7442086f715d22f0c56b4009800619bc004839f0cde047c0ce811b014a26944d5854707521bdc37786ff0e7213dc0ef82f9022606944d686150a5a12c40b283351912010c008832f0e460f442bd899517de112a0b2c9ab07521bfc39c89ad0d86078c37d8679134e035c0c88b5c8237047c0ce8045023628d42a38192823705940cb85470aa2153c0ba8a41023628e20cec1df073e19bc0ce89ab134a26740d589ad034a02920d5c0c50e6106962a384690562151c1d486f71912002c06c86fb0de219e437f87390df22ca427b88eb134e03cc5ae8269078a0fcc1f684d50e7506760ef804518b1065e0228af10751064e64381ed13e9059653c89d4823f268c08eca2d008a151c68b8c86803f0db415a8b9303a20a0c255827117e614843e884291191002600f811d023e00220a6c59b037d047e1cf811f029a057e2488a3c829b0e7c08f860105f6169c1b68a3d0a9228dc013856113a5047e0ea87550eba0d6c0af857102260292004ca2b0012047a08ec01f023a053209dca770a9229d2069c1d1095601cc0698bc103d104761b6811d141228f42a48491146e0cd43fb89e7044e274c1808469107608dc435411d86da047419a827b09421fdc09d83cd079610a421885fd047208dc1118b0703260594441829f10d5064e5e083290ff1047601085fd01a606540228197038606740c9830108d2198433282e719de04720cec9db13da2b945054197804217f406982ff032506564d385491355057e0af8c4e832727540228549015d00860108549183d00861cf8a31004228ea0a6c14d145505961088818829b0dbc0a687f7023f28b42a48a28803f007c083811f073e02943ad81d502262a840a3c14701e60ad45c984ab03b6064c477411f8012047a09aca9504962aea08fc9a3145a27cc1258a28803f007c4d48a3d0fea27e200fc11f003e0e7c052836f026a09ec3fb86e304460f3411b813b160e10c421482968277128413d8335198609141948c4e826b0eac37b8ae9026a05941e280f303a20bfc09d419391d6249448a81ad124d05b621d86db024e2dfa00fc01f18e9059614180f282771bec33c86f10275047e08f8ae90975057e1848328806302ac07f822716c9007e1b781470ea612843fb801f029a04245808a9d006204c4097414d9406268c51689e1054a27ca0a3c3ab0dee1bec57486790de2047c084840901e6241414183c5026a04ee664829a826b27dc51c8257134d047e4d18a2d04ae27ca083cb61135103ce1d586fb0cf2035c66489a681af0d1c02282a0810733244d4404d973608b2006c1070755000e0068003108e005e028895280070034001808f001a000c00ac0951295000e33780170006026c4b1809b002a01340b780830216035c1bf80f281b717540dc408386fe026c00a804d02de020c06bc54f12f5020e1d386f9165225c45ba896e809b0e7c014809b12f9005604d897e80070e7c052866f002e013408c866f002e035c026895f128e25741ca816f06fe256c0018959129e2fe44a681010d322522001c66f02de0ea437b8ae90df21a2c38583f706fe01c446a88d905f2051c07e811f0386253c27c87d3000600440418cbb025207941e3801505b2036c17a87a8823f256c1fb894f0fa62fe43c481cd1299035e06b804d0233257c0b7895d0a9e256a06bc04d128e25441bf895d07ca253a026c39f0052257a00bc04d002e026c08580d7023e0df407940d78136042c1be8c7901ae03ce1d386f90e16343c06f40d78a9225ea00bc04d06e20df406b80f3013604642a3822f141225ac3fb8016823325f44b883a70df21c2c08c40f3809a035c0798417013604ec09a83710a4a08bc19a81b10bce12540cb413b820a25c209ac97106fa0e9c37c870b12fa178c5aa41198642037a00bc985002e2622079c09b06fa03cc19a85e7078a046408fc54712f904661d386f90e160462079c37d045e03ca08cc971020a108420f85e3132103ce4b8819312f1035e04d8c7912f615244b1809b007e060c07e837d074e035c37c82830e16059206bc37d074e25b44b886f90d6a022e39b896e809b251c038866f011601344ae80d712920ff46668a0d0dee00445748cbb03da253a06bc39f0cde022c4a38119014a01344ae854701e625641c988db0202035c4a7894d12c2177410441198cde022c4a3804d12ba151c079895912b6252c1c9837d020202a64a78bf912990136149837d082e0dbc004895b0a9203cc4ac8b7d0df21bdc34c86b515d2252417884f5129e07b45bb8085001e004402681c101520862079c37d07521bdc4a780c995d207b4312870e811703241be89511292022c4ae80f30a92256c19a821b129e005c4a640f392a2105c476894907fa02ac08f837d0eee05344a740c9873e02944a38951020a03244ae85e3078e30fc66640c992a204141be83c7044a25644a780c9074e1be438586b5083e1cdc2ea80d31299032646d854b0a92258406b895a811725246668b67064100c61ad82e4801b0034018808f001a00c40d2808b033a00c404a80f3199a1bdc37d86790232037c1fe80c88233) (q (ReplayFast.packedGroup 6 0x2b4c0088c88805b00fc0cf809b066a2d2c344823701ba00fc0cf809b1916291c4948a4a8043026c5288a79157500063378001004201dc1c98403191e13d401f819f013600940168a59001a2b0a016c54706e20d8c07e8ccd0df21bec594868b0cf229e406c87ad078a17342438068804b001c53c8a8d04be2b0a003ca471496295411381cb0d9212340cd80068043026c55b813514a100060108335013601dc1c98403191e06c419485e707962e2c2e185cf0002179c1b8810d0f0602343db8a9d089e00941d6400180ee0e4c2018c8f066a06c419485e707962e2c2e485cf0b8600fc0cf84a5169608dc04d8001199a2df452c40018362121c37c86f70df62ba433c803d038600b40008346807b179c216842b169e220c02481231a122a9c5bb8a90805b2ca456a8a8d154e030c54d4021866a2d2c04d8a5115762a14022824d1529006617c80b480272e4c201839508c62d1c1b68113086a2cb41e589110bea22dc5a88b9b00562e72006c04515e22c82004c0090006004c00c83dd012a0e7c01489d30cde00340d780950ebe01641ce807901ba2744010804104ca2e4c2a7836d139e27141bd884109f2036437c86f70df619e4378834716ba1f8c0088c250e460fd406f8c23079620741918812804302540a3400d812a0e7c01489d300f21dfc28284f506da07fc3a781390ebe244409e81af012a01641ce89d10a9e051c5c9818f0342134c02a8487001a17540b6811705ee2cd2009c01319160622009cc750cde00840b7839f005201bc17c8113002628dc0838553147e11a411984370c0205540ab83cd0379004e0378013041a05bc1ca836d076a153c1d286f90dee1bec57486790de2035c5c981cd007a01ec2048233191e141c282802d193a048c3b288eb135a308c60785a101b20b8c40e402d804a00b4059812702fd01be009820d02de0db41cf802900e628dc4d48a33020e00cc06c855300c628fc091812508d226f42aa85f900dd01ce009820d02de0e541b683b50a9e0e9437c86fb0cf2035c5c9803d00f61024084806f026206ec01280b3024e308a037c40900f60e543c08c9d025e02cc1278c22807b0834664899b132a26941a3807509f2100400886ea80270e541b6840308c62d1c0098113165a10d430383cb122209245a880230056130424283090659004e0b7803d06da0e5409b812f0236004a01ec39f005228dc4d4837f01060364019867900c61bec09183e10f49004e00980330079004e0b7834106860d141bf8091134e26744ca82bf018a03fc13c89990026016c37c83e1135900f61ca836d026e04bc231816f007a153c1d286fb0cf2035c020805b191a01bc1a38073008a2652039c3470b420114443809104f22672037ccc91359016e5c980410806118c1ca8b4702de239c18087210c4217b43d883d9101e2e6c67981f916b100f64d380d900d6018c5a181e3024615444978a3a804308c44d1804506fe0e7c014816f14522e1c5154009801200841ee402780a2285a010c00900060064010866f0ebe00f404a8073004e0c944e8854907561bec33c8c731385010e2fe846900dd00f604a89d2804f0db43af839700f20cd43f7802700b608846628c8f097a010c28485670ab617142e783df0482033c11a874f0416081c163803d1411011e2bd80fb07bd010e03c875f066a016c04a80d901ba2004230815f1005008600c866f0042047c0218095064a142c04a836d072e016427b8547139e23c447a89c513a20ea437c86ff0dee1bec18887390cda19e437889d702960cc42588acf0a6607ac0f38617068e03645ae800f008e002c1ff8441023a04b20a5c04117260db43af839700b201e42bd871b16fe323c28485670b8a17241ef8241019e16cc638874e828f270c4e282bf13a1047e04a8325008601041cb80790806323c2858059023e0cc446685350eea11fc017874f04a2142409c83d2823f02544e88043138a0e5c03c805907a223d44788403191e13d41b68ccd0df21bdc37d8b290cf21bc41a380d916ba003c005811d04b22c640e485b907da0fc43f183c90766168423b82de823b121c26d84d3078a0fba021c09500860c92079ccd9034d010e04a8ccd13860d244e84021812a0cd406e83250a8e03644014019812a2732004c003001208c40c4804300a201141cf8a19142e27bc0ad825713ba1a14572867909162bfc3ad8a14801300240018018803b100c2318b4700e500661cf866f003a00644d180a5135600843f789a701b2118c2a384f708060db44758ccd0df21bec594868b0cf21bc413483c50f5a1b644cd80fd135a10e412185d504ee2672010c39f014a26644cd836d0a52071c59486b515be047c2ea86c513390066337801d008a23cc08e80190fde29e45c38a38803304742858a7909ba248c4f4825f003228e42a889d5066a29040ba89fb04860c0441d81c703c2282a00ec3930042268c47589a9080600740ca8073072623ac20180f3003b0db43a9827b003a313c1b2411f8b1e317413a8995023704cc3c040218042046c08f8a3d124a01ca08fc39f014a1fbc201839308c62d1c0398a370a92041a08dc8f3023628f44ea89e9072627ec0ac80350806011423186cd14160af406c8347044e018c33b81230d4a116c0b5874d03361e0451c89bf066a012c13c879882370e7c052811b00d62d840f6854b13f2) (ReplayFast.packedGroup 6 0x5c1b6803b066e014c140841b0132121c04f801d005a06a4603803700621eac0bb81c313a60df427b85470a261cbc37f84e513a100764e9854709ee0004136836d0836121c04989971386007428987290d662e7c4e2401d800209b400e4031839a00c201bcbb3186e0ab2018c03106ba0e4c58282ad0072031a018c05306562ecc01c80e4805b0db420d8b3d036623fa00bc017004b006403240238132000200bc0010132006400b816313a5008611f80c68033027c0004017802e000404c89cc802f005c000809913a9005e0008017003202640ef8ccd0dee273c4cb80c91389007604c8ce4802f000400b801d13a9007e19b805307260cac1ec814d00760c5c071817a803b0df427b854700020e4c5a084b1002e333437f87390a5e006400889968033024c0004017866e014c1c9832b07b206c466d85e6802b0e542018b5916be0f64390860c80271b9c2b58006802307b44e2400b8e561a82004c19b044e1f7a003c36d0e4a1b9c19a801b0046166c189891101dd000e08984348003000c4238001002e000e0008003073e19bc003800b01360024014897d013600fc0cf8395011e05bc1b8801106c601dc46f897112f6258c4b784250a9e0dfc27c81c90b9a19541d2401182de00fc0cf809b12da25c44bd848d002225ba004c007007e000c000800b033e026c009800901a625f2004c013007e073c3ca808f013625fc4b180df001225ba009c03f033e00b404d837100ee25fc4b68971044e004c4be808f03ae31e4499818312c625ec06f80fd0a9200944bc8393019a25bc14781c501c1004e0e58013066a17944bd4013839613dc2a3808f0362258c24385130e521acc045401191ba1aac03f400b813625da003c001000619bc0038015001631d2007c0b31845002e4a38957073e00a44ae816f12b6149408c88db06da002c5c9894f09f2003c4ac83a90df22ca4008894900f604242048c23171e0f2c5f5820509a500464ad839f005225741d486f70dde1be434b894f09f2010446a88d906fe049405584010e3a16940788447060e004418280ff04fa09fc1eb821f12a207940db8019039a0c74646878c801f253c020816f12b60e541b68463026e016c009812f12c232344a8811b0b4230ec4a4400b873e00a44ae837f0151001e0008007002a251a003c66f0002000c4ab80070016020463a400b86fe236c4ae895f0016256c2a4894f09f607b40078959008625842d086150d86007c3998735129a1ad4383815905762e7c0e0864b0c9e25440e182750baa0bb4165400f83da0e4c00e86cd129a254401b8159038a1cdc11380570d6e1a9c267400b91b60db43f7875b094209ec371894d12a20f34627851912c2089c11b84290a9621ca003c081073e00040018957014a0db4337895f09ee151c0038959129e07b4007895b18fe1be437f86f716521ce4361896108d2002c4a48555046617543e4895080172ba41bf8401024a002c044400f83da151c27b837f0fde25340e38209173e175435a87330a621b0c309896108d20c04330400792be0e4c231894f03da001c4ad81fd129a003c4a4813302360404363400f92be00260f6854709ee0dfc6668c870df21bdc00786b515d2002c0e080e7010d001e0f6854706fe0db419a87ef129a071c5cf80570d6612c4394832d04762b52000c009108e00040048003000d003603e87e4800f0e541cf802900ee19bc1b8816f000e003404d80dd00420124204856f021a14141b18031128200f2024c03f01360e7c014819f06e2023c29280771516073c0348295073e00a4022807101b22a6437680df006602ac1a387e50ed606d40354021872a00fc0cf809b02de0dc4047839f0052149403b8161004210242b7810d0f2a14141038173006200f62578c0f0b9900c61e68169087500861cf829502c2011402a80de801b0e7c0148020800f19bc0b7803f06e2023c018809b033e00f406e80490ade043427a8363001a001a024c66f0136023c0248a47039e0162034c2c10f8a2e3a02cc03f033e026c0b7808f1496295452480d90a9e07243f5404982de00341bf803f033e026c0b7804901be073c1ca82891546072413c80d902f21f92006c00d13c901262a78144807b00fc0cf809b02de023c0b0802d01ba00f40cf804504be0124086879503862a8c54b822701b20d1c3b381510ced012612f804506fe037c5518a9701d2089c06c8766807b295415f8a488063026c0b78a51001a2ada000c009011e0002016c237079a1622000c009108e00240018001005a026c01880dd009200f449581dd14ad00f601f809b033e00f40c1893301fa29545258a4701be00cc06c8227015602e40d3403d8276036452f80f314e900c6022803f033e026c1b8803d021a037c06e804900b224fc5618ac5154e03640ee8a8d033600c202cc03f013604341bf819f00b201a406980d9157e00cc68c806280d3026c1c98403027e077406c8033199e2a6202cc045015e15241d586f70df62ba433c825715fe29fa02aca0901b208ac0188a8a809300fc0cf809b0ce20cd45a58689141203645458237044e1fca01ec18306c62b1405f8a08805b00f4016809b14a100f604d8aba805b026c10b806a804b18a41d5402181362ae2000c001004200b404d802519162962012c03f0136067c27b8025039e1e5406f8ccd0dee1bec33c8cc914a6)))) (q (q (ReplayFast.packedGroup 6 0x1a2c5dd80bb0072037c1cc810b0126019c0e485e30fd9002600880130012003604e805a8013004c03b83750012320428283990fc2059c01f809d084e012401780af12220364030804501ba003414685b703e2009c18180b9033e012a006c5cd005e010c20180c5018e037c03387c504f2072407f800c8013032c06484270102032406c803900c2037400980790012053a03cc03f033e019c0758038801300fc0cf8067009202943ca8079004e083c00440c98192032e04e8012819302bc009c01300222752040c0310072001c0a740138192252c067801301be03240408141139e3464065805712960ccc06e80d90fb9004e064894b0026033e02b804508be0ccc1a382031391004e064894b139e015c1b48391019a13fc00986e91391033603d840906c9032e0b889c88193028402b406f80520e4427f833b18b6128414c8cc3041e13cc32c806e810f0e2457486ef010e11240f186130121031e1ba81150bd2304c21d40c58b9a043412e879108c2304c0ec818081730dd403b87e1007e067c3ca820702e624442e6825d0f2211840c0404787aa02e2009c013018a0e4403d836908120d94283866f06660ec419482cf10da2b2400d804102a60cac60d8046818b043c1c8807b06d210241b2850506660ca4045831f10da213445b804102a5030e27c80528033153400c40938b8a024a059c46501650306283843c816702cc02080c1075e14343f484ad0a1e182c40840c186ce217c18987e71096143c40240bf833612340e387fc817b19bc0b740b985ae1b9438283f0816b04141138527000902ce40183af101902c60908d050fb20ebc3ed40af813200aa056c017167e2dd2055c3c701761c4c20f40a9891a00d40cd879c8023020400840a58ff605f2049c041015901ce19980728123342c014407d80fa300a046c58d0639022e1e68c0e80eb01d4600408986de094a041c2d115c2134a03fc40f01ee0bca037c06f1762330c07181d5176901f61b5802880f30dd411b85850b161e1a039c38d065a2efc00d886c80df0cec2508cfc803300d400c404b80ce012c06f4001800203d2036c001031901ae000819880d3000468a406780022802032c0011211017e0008a2280bb0004510405b80022ad202cc00112a9015e00089ca80ab00044db4053800227c2028c00114490126000893480870004559403d8002286a01dc001143900e60008aae806f0004556403180022ac2017c001152500b60008a0e805700044ba402780022a0a012c00113bd008e0008a1e80430004487401f8002293a00ec0011341004600e801f013a265c050894b008a0e2c1a380110ce9007e051801d800200744e58001149e00041c5809912ea01141a3867515d202140f68a92803b026c00089a10716027c4aa8045068e19d4574808503da27c200cc5a103361234033867d09c5004657480110109005e1e38c488017121c0584001873e005c01480010132002c00c89d28017000433780170016027c00e400b8032002c000809913a1002e011800b0042073400081a9002e0264015866f012600ec2a7802511d6266c03a84f900a2267c19b80530ec601b43d983d101aa1a741d589a50df21bec1ec801f16521bc40268487095a0fc43138511106216842ea87d5135900962a7837f002e00040108025074e014c19b8763035201b406a83d10086008e00080210352005c0058099005600641cf80931452268c11889f30a9e2df419b80530ec601b427c86f90df60f4406a8b290de20fb41f883c50b3a168418b8a2f090e0bec06d8510804300040058099005600641cf866f0126005c014803b00420cdc029839500ba1d8c23d814d168212c426088ff06ae00dc0c580d1005e0c9c1df802313ca269c4fb81c706fe13e43a58a3b05f62ea42fd81a304aa06e4139806c8047000404c80170126153c01189991336123446e81fd0e5a078c379821d0062137a011c37f138a2fe44e1402180020264049821300460dfc028802113b9008e01e899e8017000400580990352005c015839f012600a40118a2b1352009c19b80530ec601b41e880d50091008e00c866f002e0074000800b013200ac00b81a90126008c016833700a61d8c03683d101aa00e44ce804996fa010e37d86f119a900e600080930056006400581a9013200e4011402d805a01444ff402d80a2267c0168a148047005c0008a291346280c4f982310a9e2df427c81c9066e014c3b1806d0df21bec1e880d516521bc428980bd07d9002e011800a807b26644cd837917f1002e1cf8017005200644e98019002e19bc005801d82de0192005c39f002e00a40008093007a276c4f6801d140e26745be848d001500f600080930056006401b803993a2265c4e2854f042900de51489a313c227cc1bf8bf8805b0dfc0fa402b800219bc049801700760db40168b930352009419b805306c20a0420d839500da1d8c194809f079612740608b0501ca308c2c38627047a09ac3be802b08b605dc21481cd025e050a016c39f002e00a40008025067200b2018c5a1135900865fc89ee803b28242a78a06802f000404c801913aa0074012850b00be000400b836d066e014c140814d189e0f2c3f885f1083612641408bfb013e0084036820f0a3d008619b803b006e008407280cb047e131c0ae402180a62cc41958bc706ba008200ec0250002) (ReplayFast.packedGroup 5 0x19bc0e685ef05220134162840b0291000e0098009000e01141cc840308c62d1c1b6866f00c2008c029803301b2003c012804100060cfc18989110f2601ac1304003972601041cc840308c62d1c006805500a604dc337802700a201ac646800300ce2c0c36e80148007010464683990806118c5a3836d0cde0be400187a31221009e1cc840308c62d1c006866f04860c0439088e700ce2c1c00a80b7161609e43b440078036001c02e400d81f2009a003c0090146001c004866f00e200ec006816f013e00b402c80c307010036003803b0046003402c805301b20f1c019804507ee0e24032807109f20d1c03186770cea19ec094812b0e161bac574870508320c1c182808507e617640f2808c801f12340cd81c715dd001e00480a30cde00ec01e800d00b2003c00386e90059003e0068059005e008c0358045007601441b683890042002433780d9006600640128b93008e00b40318123024a015403d8409001e3272017c03b001a016400484690cde0e24010800901b200cc3748063005a04941ca8055004f0db403d8c6d019a1414045401b81460022009c059001b027c004c0090022003400889d50013004c04e801b004e002403789d0804f00bc0188027008a006c27f801307221972018c9c90012004c00d8027006e066c0228aff0cee27343458675006a19bc0188367072213fc65580730982273c1fb80870206346458f81e301122f940488ac90a320ee408840378026006c1998bd91385009e017803e803700bc4e980090026009c00d803712960d9c1c88071139a27244e889c5067632a427c8039071e03044eb85dd01ba0f1c06c892d0ffd00de4e9801b006e339401f89c9138a30c44e1403f804e252a01bc0130586274400d8027006e252c4e9802701ba004c16183671392036401f808313ae16842a68814807f0114232867f08ad00de01b89c51296274c03884f9007327241c089ce8037004c04e801b017a274200dc013013a004c19983670722002401c8cfd16f20c54672801b065611d4414820f09ad00e601c8ce5090e009c4e289c31072252a01cc013066601044368037138a274c27c8027129601144e9801306ce0e441d8800901c6037406c834701621db433a81cd16b602cc4e7403780122732018c07d0176037a017c09d002500ae2ee854d0a21009e0508013884e00c402b802f051a07c40148043001200dc04c802b009e004c013803900ce0f1c06c80b48073042c34a80de8027015c0178099002500c6017803100ae00a402180990056004c05f8026802700ac022805706e200240e7836301fa00ac1b88077006e00a402180dd078e0d1c06c86770e16)) (q (ReplayFast.packedGroup 3 0xfec005806700da072400b87110e121c3439786df0cf21a3428b822916f600142bb81848017008400582f319260094053827502b2071c03a400f870a0c0c233865300a6115c02a84f904b5000e00980bd005a01141cc80090806118c3a2400180260114004800700060002005c1330cde01fa000c023007a000402885dd0016003602a803d00d202aa005c54d004219bc06c83c700321b6402980250e0613e40568b2900ce002c0154001807a008c010830108ce194c473862100a601542ea80a9004a0034033800116ae07241008507081a0874076861a801b01044738301016e15e42d9823d19e61884233880f0ca6) (q (ReplayFast.packedGroup 2 0x28c0008996800f000400f400580020072001c0010006001404d801e800b0074001c08f012a015a000c0030036004402f8001003600a2000c0010007026c00440018012028c02e8001000e004c02280bd00120044038802d070a000c01e800f00a21774006803d0606019401980d9078e014c27c8c5f07f2) (ReplayFast.packedGroup 0 0x18007000a0002003c09d0001000e04b8002800b026c0034001800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19671 : (runProg 6 (evenMask 217) (s19671,get4 s19671 0) p19671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h16 h24 h36 h38 h44 h48 h72 h74 h85 h88 h98 h108 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s19671 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5014 u36 36) u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1194,(R Z6984 u6 6),Z1194,Z1194⟩,(R u37 Z2291 37),Z3200⟩,⟨⟨Z300,Z5661,Z300,Z300⟩,⟨Z1468,(R Z7400 u16 16),Z1468,Z1468⟩,(R u121 Z2529 121),Z3382⟩,⟨⟨(R u10 Z678 10),(R (R Z6051 u6 6) u85 85),(R u10 Z678 10),(R u10 Z678 10)⟩,(R u88 Z1652 88),(R u101 Z2732 101),Z3696⟩,⟨⟨Z935,(R Z6792 u16 16),Z935,Z935⟩,(R u37 Z1969 37),(R u121 Z2977 121),Z4290⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z5174 u48 48) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7013 u6 6),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2356,Z3245⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z5750,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1507,(R Z7439 u16 16),Z1507,Z1507⟩,(R u98 Z2579 98),Z3465⟩,⟨⟨(R Z723 u74 74),(R Z6094 u6 6),(R Z723 u74 74),(R Z723 u74 74)⟩,(R Z1788 u36 36),Z2804,Z3767⟩,⟨⟨(R u88 Z1016 88),(R Z6893 u6 6),(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R (R (R Z2032 u36 36) u38 38) u48 48),(R u44 Z3069 44),Z4502⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5443,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u91 Z1381 91),(R Z7036 u6 6),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2394,Z3273⟩,⟨⟨(R u10 Z485 10),(R (R Z5847 u48 48) u120 120),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1545,(R Z7483 u16 16),Z1545,Z1545⟩,Z2632,Z3540⟩,⟨⟨Z772,Z6392,Z772,Z772⟩,(R u37 Z1878 37),Z2858,Z3833⟩,⟨⟨Z1068,(R Z6931 u6 6),Z1068,Z1068⟩,(R u121 Z2109 121),(R u121 Z3132 121),(R (R Z4659 u48 48) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5591 u48 48),Z141,Z141⟩,⟨(R u27 Z1401 27),(R Z7099 u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2464,(R Z3314 u120 120)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5998,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,(R u91 Z1586 91),(R Z2672 u36 36),Z3644⟩,⟨⟨Z883,(R Z6730 u6 6),Z883,Z883⟩,(R u101 Z1902 101),(R u121 Z2936 121),Z3886⟩,⟨⟨(R Z1146 u85 85),(R Z6953 u6 6),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R Z2220 u108 108),Z3174,(R Z4945 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5029 u48 48),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R Z6989 u6 6),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,(R u101 Z2311 101),Z3204⟩,⟨⟨Z326,(R Z5691 u48 48),Z326,Z326⟩,⟨(R Z1494 u85 85),(R Z7407 u16 16),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2545,Z3390⟩,⟨⟨Z701,(R Z6069 u6 6),Z701,Z701⟩,(R u98 Z1752 98),(R Z2748 u85 85),Z3742⟩,⟨⟨(R u91 Z973 91),(R Z6815 u85 85),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u37 Z1973 37),(R u121 Z2981 121),(R Z4355 u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5376 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1329,(R Z7023 u6 6),Z1329,Z1329⟩,Z2367,Z3257⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R (R Z5770 u36 36) u48 48) u120 120),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1513,(R Z7443 u16 16),Z1513,Z1513⟩,(R u98 Z2584 98),Z3495⟩,⟨⟨Z742,(R Z6110 u16 16),Z742,Z742⟩,(R Z1812 u97 97),Z2813,Z3810⟩,⟨⟨(R u88 Z1027 88),(R Z6898 u6 6),(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R (R (R Z2036 u8 8) u36 36) u48 48),Z3093,(R Z4539 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5466 u36 36) u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1385 91),(R (R Z7069 u16 16) u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2406 u48 48),Z3282⟩,⟨⟨(R u91 Z546 91),(R Z5851 u48 48),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1549,Z7519,Z1549,Z1549⟩,Z2644,Z3574⟩,⟨⟨(R u72 Z805 72),(R Z6715 u6 6),(R u72 Z805 72),(R u72 Z805 72)⟩,(R u37 Z1882 37),Z2865,Z3860⟩,⟨⟨Z1104,(R (R Z6937 u6 6) u16 16),Z1104,Z1104⟩,(R u44 (R u10 Z2133 10) 44),(R u121 Z3142 121),Z4682⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5606,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1422 91),Z7127,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2477,Z3321⟩,⟨⟨Z637,(R Z6031 u6 6),Z637,Z637⟩,(R u91 Z1597 91),Z2688,Z3651⟩,⟨⟨Z901,Z6771,Z901,Z901⟩,(R u101 Z1933 101),(R u121 Z2942 121),Z4074⟩,⟨⟨Z1162,(R Z6957 u6 6),Z1162,Z1162⟩,(R u44 Z2233 44),Z3182,(R Z4959 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5040 u48 48),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z7003 u6 6),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,(R u101 Z2320 101),Z3209⟩,⟨⟨(R u72 Z384 72),(R (R Z5713 u36 36) u120 120),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R Z1499 u85 85),(R (R Z7412 u16 16) u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2559,Z3418⟩,⟨⟨Z711,(R Z6078 u6 6),Z711,Z711⟩,(R u98 (R Z1759 u97 97) 98),(R Z2774 u38 38),Z3747⟩,⟨⟨Z989,Z6875,Z989,Z989⟩,(R u101 Z1987 101),(R u57 (R u27 Z3014 27) 57),Z4398⟩⟩,⟨⟨⟨Z35,(R Z5383 u48 48),Z35,Z35⟩,⟨Z1355,(R Z7027 u6 6),Z1355,Z1355⟩,Z2374,Z3262⟩,⟨⟨(R u65 Z443 65),(R Z5776 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1518,(R Z7464 u16 16),Z1518,Z1518⟩,Z2594,Z3512⟩,⟨⟨Z753,(R Z6296 u16 16),Z753,Z753⟩,(R Z1817 u97 97),Z2830,Z3817⟩,⟨⟨(R u88 Z1033 88),(R Z6918 u6 6),(R u88 Z1033 88),(R u88 Z1033 88)⟩,(R Z2058 u120 120),(R Z3101 u108 108),(R Z4566 u36 36)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5490 u48 48) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z1390 91),(R Z7076 u16 16),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2418,Z3291⟩,⟨⟨(R u91 Z558 91),(R Z5871 u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1558 27),(R Z7584 u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2652,Z3595⟩,⟨⟨(R u72 Z818 72),(R Z6720 u6 6),(R u72 Z818 72),(R u72 Z818 72)⟩,(R u101 Z1889 101),Z2873,Z3873⟩,⟨⟨(R u88 Z1134 88),(R (R Z6942 u6 6) u16 16),(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2170,(R u121 Z3150 121),(R Z4714 u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5629,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1429 91),Z7149,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2486 u108 108),Z3339⟩,⟨⟨Z644,(R (R Z6041 u6 6) u16 16),Z644,Z644⟩,(R Z1629 u16 16),(R Z2698 u120 120),Z3666⟩,⟨⟨Z907,(R Z6782 u16 16),Z907,Z907⟩,(R u101 (R u98 Z1938 98) 101),(R u57 Z2950 57),(R Z4150 u36 36)⟩,⟨⟨(R Z1169 u24 24),(R (R Z6963 u6 6) u85 85),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R (R u44 (R Z2248 u36 36) 44) u48 48),Z3192,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5120 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7007 u6 6),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R (R Z2350 u38 38) u48 48),Z3233⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z5737 u48 48),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1503,(R (R Z7420 u16 16) u85 85),Z1503,Z1503⟩,(R u98 Z2573 98),Z3445⟩,⟨⟨(R Z719 u74 74),(R Z6089 u6 6),(R Z719 u74 74),(R Z719 u74 74)⟩,(R u98 (R Z1763 u97 97) 98),(R Z2800 u120 120),Z3754⟩,⟨⟨Z1004,(R Z6887 u6 6),Z1004,Z1004⟩,(R u101 Z1998 101),(R u121 (R u91 Z3040 91) 121),(R Z4475 u36 36)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5431,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z1377 27),(R Z7032 u6 6),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2379,Z3266⟩,⟨⟨(R u10 Z480 10),(R Z5789 u48 48),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1536,(R Z7476 u16 16),Z1536,Z1536⟩,Z2616,Z3522⟩,⟨⟨Z765,(R Z6336 u16 16),Z765,Z765⟩,Z1854,(R Z2854 u120 120),Z3824⟩,⟨⟨Z1063,(R Z6926 u6 6),Z1063,Z1063⟩,(R u121 Z2096 121),(R u57 Z3111 57),Z4626⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5504 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1396 27),(R Z7080 u16 16),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2430,Z3302⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z5955 u6 6),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u27 Z1565 27),Z7709,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2660,Z3616⟩,⟨⟨(R u1 Z836 1),(R Z6726 u6 6),(R u1 Z836 1),(R u1 Z836 1)⟩,(R u101 Z1895 101),(R u121 Z2930 121),Z3881⟩,⟨⟨Z1138,(R (R Z6946 u6 6) u85 85),Z1138,Z1138⟩,Z2207,Z3166,(R Z4911 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5648 u120 120),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1455,(R Z7299 u16 16),Z1455,Z1455⟩,(R u121 Z2516 121),Z3353⟩,⟨⟨Z669,(R Z6046 u6 6),Z669,Z669⟩,(R u88 Z1646 88),(R u37 Z2710 37),Z3690⟩,⟨⟨Z931,(R Z6788 u16 16),Z931,Z931⟩,(R u37 Z1959 37),(R u121 Z2973 121),Z4206⟩,⟨⟨(R u88 Z1181 88),(R (R Z6968 u6 6) u85 85),(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u37 Z2281 37),Z3196,Z4985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5017 u36 36) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1200 u85 85),(R Z6986 u6 6),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u101 Z2304 101),Z3201⟩,⟨⟨(R Z322 u8 8),(R (R Z5665 u36 36) u48 48),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1470,(R Z7403 u16 16),Z1470,Z1470⟩,(R u121 Z2532 121),Z3384⟩,⟨⟨Z681,(R (R Z6052 u6 6) u85 85),Z681,Z681⟩,(R u37 (R u1 Z1672 1) 37),(R u101 Z2734 101),Z3726⟩,⟨⟨(R u27 Z941 27),Z6798,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u37 Z1970 37),(R u121 Z2978 121),Z4318⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z5187 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1307,(R Z7014 u6 6),Z1307,Z1307⟩,Z2361,Z3246⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z5751,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1509,(R Z7440 u16 16),Z1509,Z1509⟩,Z2580,Z3488⟩,⟨⟨Z724,(R Z6095 u6 6),Z724,Z724⟩,Z1799,(R Z2805 u120 120),Z3786⟩,⟨⟨(R u88 Z1021 88),(R Z6895 u6 6),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R u44 Z3072 44),(R Z4526 u48 48)⟩⟩,⟨⟨⟨Z88,Z5452,Z88,Z88⟩,⟨(R u91 Z1382 91),(R Z7053 u16 16),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2395,Z3275⟩,⟨⟨(R u27 Z518 27),(R (R Z5848 u48 48) u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1546,(R Z7484 u16 16),Z1546,Z1546⟩,Z2639,Z3566⟩,⟨⟨Z773,Z6528,Z773,Z773⟩,(R u37 Z1879 37),Z2860,Z3835⟩,⟨⟨Z1095,(R (R Z6932 u6 6) u16 16),Z1095,Z1095⟩,(R Z2112 u97 97),(R u121 Z3136 121),(R Z4662 u48 48)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z5594 u120 120),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z1402 27),Z7119,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2465,(R Z3315 u120 120)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z6000,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,(R u91 Z1590 91),(R Z2673 u36 36),Z3645⟩,⟨⟨Z894,(R Z6733 u16 16),Z894,Z894⟩,(R u101 Z1903 101),(R u121 Z2937 121),Z3890⟩,⟨⟨Z1148,(R Z6954 u6 6),Z1148,Z1148⟩,(R Z2221 u108 108),Z3178,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5036 u48 48),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R Z6990 u6 6),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,(R u101 Z2313 101),Z3205⟩,⟨⟨(R u72 Z334 72),(R Z5703 u120 120),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1495 u85 85),(R Z7408 u16 16),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2548,Z3413⟩,⟨⟨Z705,(R Z6070 u6 6),Z705,Z705⟩,(R u98 Z1753 98),Z2753,Z3743⟩,⟨⟨(R u91 Z977 91),Z6836,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 Z1974 37),(R u121 Z2982 121),Z4358⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5377 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1344,(R Z7024 u6 6),Z1344,Z1344⟩,Z2368,Z3258⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z5772 u36 36) u48 48),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1514,(R Z7453 u16 16),Z1514,Z1514⟩,(R u98 Z2586 98),Z3496⟩,⟨⟨Z744,(R Z6112 u16 16),Z744,Z744⟩,(R Z1813 u97 97),Z2815,Z3811⟩,⟨⟨(R u88 Z1028 88),(R Z6899 u6 6),(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48),Z3096,Z4542⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5467 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1387 91),(R Z7071 u16 16),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2407 u48 48),(R Z3285 u48 48)⟩,⟨⟨(R u91 Z548 91),(R Z5852 u48 48),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1550,Z7520,Z1550,Z1550⟩,Z2646,Z3575⟩,⟨⟨(R u72 Z808 72),(R (R Z6716 u6 6) u16 16),(R u72 Z808 72),(R u72 Z808 72)⟩,(R u37 Z1883 37),Z2867,Z3861⟩,⟨⟨Z1113,(R (R Z6938 u6 6) u16 16),Z1113,Z1113⟩,(R u98 Z2148 98),(R u121 Z3143 121),Z4686⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z5610 u36 36) u48 48),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1423 91),Z7139,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2482 u108 108),Z3325⟩,⟨⟨Z640,(R Z6032 u6 6),Z640,Z640⟩,(R u91 Z1598 91),(R Z2695 u120 120),Z3661⟩,⟨⟨Z904,Z6776,Z904,Z904⟩,(R u101 Z1934 101),(R u121 Z2944 121),Z4075⟩,⟨⟨Z1163,(R Z6958 u6 6),Z1163,Z1163⟩,(R u44 Z2239 44),Z3186,(R Z4962 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5047 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z7004 u6 6),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,(R u101 Z2322 101),Z3211⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R Z5734 u48 48) u120 120),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1500,(R (R Z7415 u16 16) u85 85),Z1500,Z1500⟩,Z2568,Z3420⟩,⟨⟨Z713,(R Z6080 u6 6),Z713,Z713⟩,(R u98 (R Z1760 u97 97) 98),(R Z2776 u38 38),Z3749⟩,⟨⟨Z992,Z6878,Z992,Z992⟩,(R u101 Z1995 101),(R u57 (R u27 Z3015 27) 57),Z4422⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z5390 u48 48),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z1356 u74 74),(R Z7028 u6 6),(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2376,Z3263⟩,⟨⟨(R u65 Z450 65),(R (R Z5779 u36 36) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1530,(R Z7465 u16 16),Z1530,Z1530⟩,Z2597,Z3517⟩,⟨⟨Z754,(R Z6318 u16 16),Z754,Z754⟩,(R u98 Z1845 98),Z2831,Z3820⟩,⟨⟨Z1039,(R Z6921 u6 6),Z1039,Z1039⟩,(R u57 Z2070 57),(R Z3102 u108 108),(R (R Z4575 u36 36) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5491 u48 48),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1392 91),(R Z7077 u16 16),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2424,Z3293⟩,⟨⟨Z560,Z5872,Z560,Z560⟩,⟨(R u27 Z1559 27),(R Z7585 u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2654,Z3613⟩,⟨⟨Z819,(R Z6722 u6 6),Z819,Z819⟩,(R u101 Z1891 101),Z2876,Z3874⟩,⟨⟨(R u88 Z1135 88),(R (R Z6943 u6 6) u16 16),(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R u44 Z2172 44),Z3155,Z4722⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z5634 u48 48) u120 120),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1430 91),Z7165,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2487 u108 108),Z3341⟩,⟨⟨Z647,(R (R Z6042 u6 6) u16 16),Z647,Z647⟩,(R (R Z1630 u16 16) u24 24),(R Z2699 u120 120),Z3668⟩,⟨⟨Z908,(R Z6784 u16 16),Z908,Z908⟩,(R u101 Z1939 101),(R u57 Z2951 57),(R Z4162 u48 48)⟩,⟨⟨(R Z1170 u24 24),(R (R Z6965 u6 6) u85 85),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R (R u44 (R Z2249 u36 36) 44) u48 48),Z3193,(R Z4981 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5131 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7010 u6 6),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R (R Z2351 u38 38) u48 48),Z3234⟩,⟨⟨(R u88 (R u72 Z393 72) 88),(R Z5747 u120 120),(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1504,(R (R Z7421 u16 16) u85 85),Z1504,Z1504⟩,Z2574,Z3446⟩,⟨⟨(R Z720 u74 74),(R Z6090 u6 6),(R Z720 u74 74),(R Z720 u74 74)⟩,Z1765,(R Z2801 u120 120),Z3756⟩,⟨⟨Z1005,(R (R Z6888 u6 6) u85 85),Z1005,Z1005⟩,(R u101 Z1999 101),(R u121 (R u91 Z3041 91) 121),(R Z4486 u48 48)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5432,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u91 Z1378 91),(R Z7033 u6 6),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2380,Z3268⟩,⟨⟨(R u10 Z481 10),(R Z5799 u48 48),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1538,(R Z7477 u16 16),Z1538,Z1538⟩,Z2621,Z3524⟩,⟨⟨Z768,(R Z6340 u16 16),Z768,Z768⟩,(R u98 Z1856 98),(R Z2855 u120 120),Z3825⟩,⟨⟨Z1065,(R Z6928 u6 6),Z1065,Z1065⟩,(R u121 Z2100 121),(R u57 Z3112 57),(R Z4650 u48 48)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5505 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1398 27),(R Z7081 u16 16),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2432,Z3303⟩,⟨⟨(R u44 (R u10 Z581 10) 44),(R Z5956 u6 6),(R u44 (R u10 Z581 10) 44),(R u44 (R u10 Z581 10) 44)⟩,⟨(R u27 Z1570 27),Z7782,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2662,Z3617⟩,⟨⟨(R u65 Z859 65),(R Z6727 u6 6),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u101 Z1896 101),(R u121 Z2931 121),Z3882⟩,⟨⟨Z1139,(R Z6948 u6 6),Z1139,Z1139⟩,Z2214,Z3170,(R Z4914 u48 48)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5649 u120 120),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1456,(R Z7304 u16 16),Z1456,Z1456⟩,(R u121 Z2519 121),Z3355⟩,⟨⟨Z670,(R Z6048 u6 6),Z670,Z670⟩,(R u88 Z1647 88),(R u37 Z2716 37),Z3691⟩,⟨⟨Z932,(R Z6789 u16 16),Z932,Z932⟩,(R u37 Z1960 37),(R u121 Z2974 121),Z4230⟩,⟨⟨(R u88 Z1182 88),(R (R Z6969 u6 6) u85 85),(R u88 Z1182 88),(R u88 Z1182 88)⟩,(R u37 Z2284 37),Z3197,(R Z4987 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5019 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1229 88),(R Z6987 u6 6),(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R u101 Z2307 101),Z3202⟩,⟨⟨(R Z323 u8 8),(R (R Z5689 u48 48) u120 120),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1476,(R Z7405 u16 16),Z1476,Z1476⟩,(R Z2537 u97 97),Z3385⟩,⟨⟨(R u10 Z690 10),(R Z6058 u6 6),(R u10 Z690 10),(R u10 Z690 10)⟩,(R u37 (R u1 Z1677 1) 37),(R u101 Z2738 101),Z3727⟩,⟨⟨(R u27 Z945 27),Z6803,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u37 Z1971 37),(R u121 Z2979 121),Z4322⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5189 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1318,(R Z7015 u6 6),Z1318,Z1318⟩,Z2362,Z3247⟩,⟨⟨(R u72 Z401 72),Z5752,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1510,(R Z7441 u16 16),Z1510,Z1510⟩,(R u98 Z2581 98),Z3489⟩,⟨⟨Z739,(R Z6096 u6 6),Z739,Z739⟩,Z1801,Z2806,Z3795⟩,⟨⟨(R u88 Z1022 88),(R Z6896 u6 6),(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R (R (R Z2034 u8 8) u36 36) u38 38),Z3074,Z4530⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5460 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1383 91),Z7060,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2403 u48 48),Z3277⟩,⟨⟨(R u27 Z531 27),(R (R Z5849 u48 48) u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1547,(R Z7486 u16 16),Z1547,Z1547⟩,Z2641,Z3568⟩,⟨⟨Z774,Z6596,Z774,Z774⟩,(R u37 Z1880 37),Z2861,Z3837⟩,⟨⟨Z1100,(R (R (R Z6933 u6 6) u16 16) u85 85),Z1100,Z1100⟩,Z2117,(R u121 Z3137 121),Z4674⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5596,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1404 27),Z7124,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2469,(R Z3316 u120 120)⟩,⟨⟨Z621,(R Z6029 u6 6),Z621,Z621⟩,(R u91 Z1591 91),Z2681,Z3647⟩,⟨⟨Z896,Z6740,Z896,Z896⟩,(R u101 (R Z1904 u97 97) 101),(R u121 Z2939 121),Z3891⟩,⟨⟨Z1160,(R Z6955 u6 6),Z1160,Z1160⟩,(R u44 Z2226 44),Z3179,Z4954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5038 u48 48) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1238 88),(R Z6991 u6 6),(R u88 Z1238 88),(R u88 Z1238 88)⟩,(R u101 Z2316 101),Z3206⟩,⟨⟨Z352,(R Z5704 u120 120),Z352,Z352⟩,⟨Z1496,(R Z7409 u16 16),Z1496,Z1496⟩,Z2554,Z3415⟩,⟨⟨Z706,(R Z6071 u6 6),Z706,Z706⟩,(R u98 Z1754 98),Z2766,Z3745⟩,⟨⟨(R u91 Z980 91),Z6854,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1985 101),(R u57 (R u27 Z3003 27) 57),Z4359⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5378 u36 36) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1351,(R Z7025 u6 6),Z1351,Z1351⟩,Z2369,Z3259⟩,⟨⟨(R u1 Z417 1),(R (R Z5773 u36 36) u48 48),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1515,(R Z7462 u16 16),Z1515,Z1515⟩,(R u98 Z2587 98),Z3508⟩,⟨⟨(R Z747 u16 16),(R Z6293 u16 16),(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z1814 u97 97),Z2827,Z3813⟩,⟨⟨Z1029,(R Z6900 u6 6),Z1029,Z1029⟩,(R u72 Z2046 72),(R Z3099 u108 108),Z4546⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5469 u36 36) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1388 91),(R Z7073 u16 16),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2414,(R Z3288 u48 48)⟩,⟨⟨(R u91 Z554 91),(R Z5869 u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1552,Z7555,Z1552,Z1552⟩,Z2647,Z3589⟩,⟨⟨(R u72 Z812 72),(R Z6717 u6 6),(R u72 Z812 72),(R u72 Z812 72)⟩,(R u37 Z1885 37),Z2870,Z3866⟩,⟨⟨(R u88 Z1132 88),(R (R Z6940 u6 6) u16 16),(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u98 Z2160 98),(R u121 Z3144 121),Z4690⟩⟩,⟨⟨⟨Z191,(R Z5618 u48 48),Z191,Z191⟩,⟨(R u91 Z1424 91),Z7147,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2483 u108 108),Z3326⟩,⟨⟨Z642,(R Z6038 u6 6),Z642,Z642⟩,Z1606,(R Z2696 u120 120),Z3663⟩,⟨⟨Z905,(R Z6779 u16 16),Z905,Z905⟩,(R u101 (R u98 Z1936 98) 101),(R u121 Z2945 121),(R Z4083 u36 36)⟩,⟨⟨Z1164,(R (R Z6960 u6 6) u85 85),Z1164,Z1164⟩,(R (R u44 (R Z2245 u36 36) 44) u48 48),Z3187,Z4964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5051 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u88 Z1249 88) u120 120),(R Z7005 u6 6),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,Z2325,Z3219⟩,⟨⟨(R u88 (R u72 Z387 72) 88),(R Z5735 u48 48),(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1501,(R (R Z7417 u16 16) u85 85),Z1501,Z1501⟩,(R u98 Z2570 98),Z3441⟩,⟨⟨Z717,(R Z6084 u6 6),Z717,Z717⟩,(R u98 (R Z1761 u97 97) 98),(R Z2777 u38 38),Z3750⟩,⟨⟨Z999,(R Z6885 u6 6),Z999,Z999⟩,(R u101 Z1996 101),(R u121 (R u91 Z3029 91) 121),Z4446⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5399 u48 48) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1357 u74 74),(R Z7029 u6 6),(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2377,Z3264⟩,⟨⟨(R Z455 u74 74),(R Z5780 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1533,(R Z7466 u16 16),Z1533,Z1533⟩,Z2600,Z3519⟩,⟨⟨Z759,(R Z6320 u16 16),Z759,Z759⟩,(R u98 Z1847 98),Z2845,Z3822⟩,⟨⟨Z1043,(R Z6923 u6 6),Z1043,Z1043⟩,(R u57 Z2083 57),(R Z3103 u108 108),(R Z4578 u36 36)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5493 u48 48),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1393 91),(R Z7078 u16 16),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2427,Z3296⟩,⟨⟨Z565,(R Z5953 u6 6),Z565,Z565⟩,⟨(R u27 Z1560 27),(R Z7587 u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2656,Z3614⟩,⟨⟨(R u72 Z821 72),(R Z6723 u6 6),(R u72 Z821 72),(R u72 Z821 72)⟩,(R u101 Z1892 101),(R Z2881 u24 24),Z3875⟩,⟨⟨(R u88 Z1136 88),(R (R Z6944 u6 6) u16 16),(R u88 Z1136 88),(R u88 Z1136 88)⟩,(R u44 Z2175 44),Z3158,Z4908⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R Z5635 u48 48),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1447,Z7167,Z1447,Z1447⟩,(R u57 Z2490 57),Z3351⟩,⟨⟨Z666,(R (R Z6043 u6 6) u16 16),Z666,Z666⟩,(R (R Z1631 u16 16) u24 24),Z2700,Z3670⟩,⟨⟨Z909,(R Z6785 u16 16),Z909,Z909⟩,(R u101 Z1940 101),(R u57 Z2953 57),Z4166⟩,⟨⟨(R Z1173 u24 24),(R (R Z6966 u6 6) u85 85),(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z2276,Z3194,Z4982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5141 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7011 u6 6),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R (R Z2353 u38 38) u48 48),Z3239⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z5748 u120 120),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1505,(R Z7435 u16 16),Z1505,Z1505⟩,(R u98 Z2577 98),Z3447⟩,⟨⟨Z721,(R Z6091 u6 6),Z721,Z721⟩,(R Z1786 u36 36),(R Z2802 u120 120),Z3757⟩,⟨⟨Z1009,(R Z6890 u6 6),Z1009,Z1009⟩,(R u101 Z2000 101),Z3052,Z4490⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5433 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1379 91),(R Z7034 u6 6),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2381,Z3269⟩,⟨⟨(R u10 Z482 10),(R Z5813 u120 120),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1539,(R Z7479 u16 16),Z1539,Z1539⟩,Z2623,Z3525⟩,⟨⟨Z770,(R Z6341 u16 16),Z770,Z770⟩,(R u98 Z1860 98),(R Z2856 u120 120),Z3829⟩,⟨⟨Z1066,(R Z6929 u6 6),Z1066,Z1066⟩,(R u121 Z2102 121),(R u57 Z3117 57),(R (R Z4657 u48 48) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5568 u48 48) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1399 27),Z7087,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2434,(R Z3311 u120 120)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z5970 u16 16),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u27 Z1571 27),Z7785,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2665,Z3619⟩,⟨⟨(R u65 Z866 65),(R Z6728 u6 6),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z1897 101),(R u121 Z2932 121),Z3883⟩,⟨⟨Z1140,(R Z6950 u6 6),Z1140,Z1140⟩,(R Z2217 u108 108),Z3172,(R Z4927 u36 36)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z5656 u48 48),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1461,Z7368,Z1461,Z1461⟩,(R u121 Z2523 121),Z3357⟩,⟨⟨Z671,(R (R Z6049 u6 6) u85 85),Z671,Z671⟩,Z1648,(R u37 Z2720 37),Z3692⟩,⟨⟨Z933,(R Z6790 u16 16),Z933,Z933⟩,(R u37 Z1961 37),(R u121 Z2975 121),Z4250⟩,⟨⟨(R u88 Z1183 88),(R (R Z6970 u6 6) u85 85),(R u88 Z1183 88),(R u88 Z1183 88)⟩,(R u37 Z2285 37),Z3198,Z4989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5022 u48 48),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R Z6988 u6 6),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,(R u101 Z2310 101),Z3203⟩,⟨⟨(R Z324 u8 8),(R Z5690 u48 48),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1483,(R Z7406 u16 16),Z1483,Z1483⟩,Z2541,Z3388⟩,⟨⟨Z700,(R Z6068 u6 6),Z700,Z700⟩,(R u37 (R u1 Z1678 1) 37),(R u101 Z2740 101),Z3729⟩,⟨⟨(R u27 Z954 27),(R Z6810 u85 85),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z1972 37),(R u121 Z2980 121),Z4346⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5210,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u10 Z1324 10),(R Z7022 u6 6),(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2366,Z3251⟩,⟨⟨Z406,(R (R Z5761 u36 36) u48 48),Z406,Z406⟩,⟨Z1511,(R Z7442 u16 16),Z1511,Z1511⟩,(R u98 Z2583 98),Z3491⟩,⟨⟨Z740,(R Z6100 u6 6),Z740,Z740⟩,Z1811,Z2811,Z3799⟩,⟨⟨(R u88 Z1026 88),(R Z6897 u6 6),(R u88 Z1026 88),(R u88 Z1026 88)⟩,(R (R (R Z2035 u8 8) u38 38) u48 48),Z3089,(R Z4538 u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5462,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1384 91),(R Z7068 u16 16),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2404 u48 48),Z3279⟩,⟨⟨(R u91 Z541 91),(R Z5850 u48 48),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1548,(R Z7499 u85 85),Z1548,Z1548⟩,Z2642,Z3572⟩,⟨⟨Z776,(R Z6713 u6 6),Z776,Z776⟩,(R u37 Z1881 37),Z2862,Z3854⟩,⟨⟨Z1102,(R (R Z6935 u6 6) u16 16),Z1102,Z1102⟩,(R u44 (R u10 Z2130 10) 44),(R u121 Z3138 121),(R Z4678 u120 120)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z5601 u48 48),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u91 Z1421 91),Z7125,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2471,Z3319⟩,⟨⟨Z634,(R Z6030 u6 6),Z634,Z634⟩,(R u91 Z1592 91),Z2682,Z3649⟩,⟨⟨Z898,(R Z6764 u16 16),Z898,Z898⟩,(R u101 (R u98 Z1932 98) 101),(R u121 Z2940 121),Z4071⟩,⟨⟨Z1161,(R Z6956 u6 6),Z1161,Z1161⟩,(R u44 Z2227 44),Z3181,(R Z4956 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5039 u48 48),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z7001 u6 6),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,(R u101 Z2317 101),Z3207⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z5710 u36 36) u48 48),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R Z1498 u85 85),(R Z7410 u16 16),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2556,Z3417⟩,⟨⟨Z707,(R Z6072 u6 6),Z707,Z707⟩,(R u98 Z1758 98),Z2768,Z3746⟩,⟨⟨Z985,Z6858,Z985,Z985⟩,(R u101 Z1986 101),(R u57 (R u27 Z3012 27) 57),(R Z4395 u48 48)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z5379 u36 36),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1354 u74 74),(R Z7026 u6 6),(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2371,Z3260⟩,⟨⟨(R u1 Z424 1),(R (R Z5775 u36 36) u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1517,(R Z7463 u16 16),Z1517,Z1517⟩,Z2589,Z3510⟩,⟨⟨Z751,(R Z6295 u16 16),Z751,Z751⟩,(R Z1815 u97 97),Z2829,Z3816⟩,⟨⟨(R u88 Z1032 88),(R (R Z6917 u6 6) u16 16),(R u88 Z1032 88),(R u88 Z1032 88)⟩,(R u72 Z2055 72),Z3100,(R (R Z4562 u36 36) u48 48)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5470 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1389 91),(R Z7074 u16 16),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2415,(R Z3289 u48 48)⟩,⟨⟨(R u91 Z557 91),(R Z5870 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1554 27),Z7565,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2651,Z3591⟩,⟨⟨(R u72 Z817 72),(R (R Z6718 u6 6) u85 85),(R u72 Z817 72),(R u72 Z817 72)⟩,(R (R u37 Z1888 37) u38 38),Z2871,Z3868⟩,⟨⟨(R u88 Z1133 88),(R (R Z6941 u6 6) u16 16),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R (R Z2166 u74 74) u108 108),(R u121 Z3149 121),(R Z4710 u120 120)⟩⟩,⟨⟨⟨Z194,(R Z5625 u48 48),Z194,Z194⟩,⟨(R u91 Z1427 91),Z7148,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2485,Z3327⟩,⟨⟨Z643,(R Z6040 u6 6),Z643,Z643⟩,(R Z1628 u24 24),Z2697,Z3665⟩,⟨⟨Z906,(R (R Z6780 u16 16) u85 85),Z906,Z906⟩,(R u101 (R u98 Z1937 98) 101),(R u57 Z2947 57),Z4098⟩,⟨⟨Z1167,(R (R Z6962 u6 6) u85 85),Z1167,Z1167⟩,(R u44 (R Z2247 u36 36) 44),Z3188,Z4966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5053 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7006 u6 6),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2329,Z3225⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z5736 u48 48),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1502,(R (R Z7419 u16 16) u85 85),Z1502,Z1502⟩,Z2571,Z3443⟩,⟨⟨(R Z718 u74 74),(R Z6086 u6 6),(R Z718 u74 74),(R Z718 u74 74)⟩,(R u98 (R Z1762 u97 97) 98),(R Z2778 u38 38),Z3752⟩,⟨⟨Z1003,(R (R Z6886 u6 6) u16 16),Z1003,Z1003⟩,(R u101 Z1997 101),(R u121 (R u91 Z3038 91) 121),(R Z4474 u36 36)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z5400 u48 48),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z1358 u74 74),(R Z7031 u6 6),(R Z1358 u74 74),(R Z1358 u74 74)⟩,Z2378,Z3265⟩,⟨⟨(R u10 Z471 10),(R (R Z5783 u36 36) u120 120),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1535,(R Z7475 u16 16),Z1535,Z1535⟩,Z2604,Z3521⟩,⟨⟨Z760,(R Z6333 u16 16),Z760,Z760⟩,(R u98 Z1848 98),(R Z2853 u120 120),Z3823⟩,⟨⟨Z1044,(R Z6924 u6 6),Z1044,Z1044⟩,(R u121 Z2093 121),(R u57 Z3106 57),Z4598⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5503 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1395 27),(R Z7079 u16 16),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2429,Z3300⟩,⟨⟨(R u44 Z574 44),(R Z5954 u6 6),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1564 27),(R Z7599 u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2658,Z3615⟩,⟨⟨(R u72 Z823 72),(R Z6725 u6 6),(R u72 Z823 72),(R u72 Z823 72)⟩,(R u101 Z1893 101),(R u57 Z2929 57),Z3880⟩,⟨⟨(R u88 Z1137 88),(R (R Z6945 u6 6) u16 16),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u44 Z2177 44),Z3161,Z4909⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5636 u48 48),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1449,Z7170,Z1449,Z1449⟩,Z2511,Z3352⟩,⟨⟨Z668,(R (R Z6044 u6 6) u16 16),Z668,Z668⟩,(R u88 Z1643 88),(R u37 Z2703 37),Z3689⟩,⟨⟨Z930,(R Z6787 u16 16),Z930,Z930⟩,(R u101 Z1941 101),(R u57 Z2955 57),(R Z4175 u120 120)⟩,⟨⟨(R u88 Z1180 88),(R (R Z6967 u6 6) u85 85),(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u37 Z2278 37),Z3195,(R Z4984 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5144 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7012 u6 6),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R (R Z2355 u38 38) u48 48),Z3240⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R Z5749 u120 120),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1506,(R Z7436 u16 16),Z1506,Z1506⟩,Z2578,Z3463⟩,⟨⟨(R Z722 u74 74),(R Z6093 u6 6),(R Z722 u74 74),(R Z722 u74 74)⟩,(R Z1787 u36 36),(R Z2803 u120 120),Z3763⟩,⟨⟨(R Z1011 u24 24),(R Z6892 u6 6),(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z2011,(R u44 Z3066 44),(R Z4498 u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5441,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u91 Z1380 91),(R Z7035 u6 6),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2382,Z3271⟩,⟨⟨(R u10 Z483 10),(R Z5820 u48 48),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1544,(R Z7480 u16 16),Z1544,Z1544⟩,Z2626,Z3539⟩,⟨⟨Z771,(R Z6344 u16 16),Z771,Z771⟩,(R Z1869 u108 108),(R Z2857 u120 120),Z3830⟩,⟨⟨Z1067,(R Z6930 u6 6),Z1067,Z1067⟩,(R u121 Z2106 121),(R u57 Z3118 57),(R (R Z4658 u48 48) u120 120)⟩⟩,⟨⟨⟨Z139,Z5587,Z139,Z139⟩,⟨(R u27 Z1400 27),Z7092,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2463,(R Z3312 u120 120)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z5972 u16 16),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1580 91),Z7852,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2668 u36 36),Z3642⟩,⟨⟨(R Z878 u85 85),(R Z6729 u6 6),(R Z878 u85 85),(R Z878 u85 85)⟩,(R u101 Z1901 101),(R u121 Z2933 121),Z3884⟩,⟨⟨Z1141,(R Z6951 u6 6),Z1141,Z1141⟩,(R Z2219 u108 108),Z3173,Z4939⟩⟩,⟨⟨⟨Z298,(R Z5659 u120 120),Z298,Z298⟩,⟨Z1467,(R (R Z7398 u16 16) u85 85),Z1467,Z1467⟩,(R u121 Z2525 121),Z3359⟩,⟨⟨(R u10 Z677 10),(R (R Z6050 u6 6) u85 85),(R u10 Z677 10),(R u10 Z677 10)⟩,Z1651,(R u101 Z2729 101),Z3694⟩,⟨⟨Z934,(R Z6791 u16 16),Z934,Z934⟩,(R u37 Z1962 37),(R u121 Z2976 121),Z4266⟩,⟨⟨(R u88 Z1184 88),(R Z6983 u6 6),(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u37 Z2287 37),Z3199,(R Z5012 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19671 ok19671)
