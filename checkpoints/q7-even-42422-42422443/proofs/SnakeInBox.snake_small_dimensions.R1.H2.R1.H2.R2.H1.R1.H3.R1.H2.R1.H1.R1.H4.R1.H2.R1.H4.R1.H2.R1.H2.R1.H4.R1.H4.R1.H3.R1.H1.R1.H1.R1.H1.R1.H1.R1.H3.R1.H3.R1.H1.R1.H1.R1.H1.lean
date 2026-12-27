import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s31210 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 57349) (lf 57349)) (node (lf 88521357631641) (lf 105563585773596) (lf 88521357631641) (lf 88521357631641)) (node (lf 1053962173398139018) (lf 7674512142180183867400) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 69826572574827) (lf 8560289133987883630618) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 900812294652502148) (lf 3539315) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11812577420) (lf 126456320278586) (lf 11812577420) (lf 11812577420)) (node (lf 1794139) (lf 5903597691702104670220) (lf 1794139) (lf 1794139)) (node (lf 16980582645) (lf 122059079008326) (lf 16980582645) (lf 16980582645))) (node (node (lf 1237015) (lf 878294296783290396) (lf 1237015) (lf 1237015)) (node (lf 1564839) (lf 8412426952121298173980) (lf 1564839) (lf 1564839)) (node (lf 9371954918371161194654) (lf 8117261024846317568014) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 14093889002893577404478) (lf 130856782774366) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 2214830093) (lf 1144021520219095098) (lf 2214830093) (lf 2214830093)) (node (lf 17114325151) (lf 1035920280788975656) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777063) (lf 122055723565076) (lf 131407277777063) (lf 131407277777063)) (lf 3211529))) (node (node (node (lf 1335435) (lf 3211601) (lf 1335435) (lf 1335435)) (node (lf 15235080355) (lf 136350046027806) (lf 15235080355) (lf 15235080355)) (node (lf 14966972615) (lf 8781343808202534502408) (lf 14966972615) (lf 14966972615)) (node (lf 1076488969238724782) (lf 140748226822176) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1215997190170861574) (lf 3441023) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 91277957943850287122137102) (lf 15302459492) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698569883) (lf 8191048000041778364428) (lf 14698569883) (lf 14698569883)) (node (lf 136905641238713) (lf 2097280) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 18143619751945) (lf 864777999202385950) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622837) (lf 837755300114546716) (lf 16711622837) (lf 16711622837)) (node (lf 12987084341976316379168) (lf 1163278) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 1148555359906676926) (lf 9445804952201567518828) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 121506572181645) (lf 136352865214584) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197630113) (lf 1026937274816561236) (lf 141300197630113) (lf 141300197630113)) (node (lf 66528037642341) (lf 130851816718356) (lf 66528037642341) (lf 66528037642341)) (lf 3391763))) (node (node (node (lf 81373256810629) (lf 3162463) (lf 81373256810629) (lf 81373256810629)) (node (lf 11745419399) (lf 12483657786) (lf 11745419399) (lf 11745419399)) (node (lf 14027440328) (lf 1114120) (lf 14027440328) (lf 14027440328)) (node (lf 70926084186193) (lf 9445732852826087604256) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5570256915) (lf 13087703092) (lf 5570256915) (lf 5570256915)) (node (lf 62125695688745) (lf 15301738596) (lf 62125695688745) (lf 62125695688745)) (node (lf 1135030266232520916) (lf 114358605185036) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980599019) (lf 114362497499206) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 107214062059566) (lf 1269787) (lf 1269787)) (node (lf 4362559517) (lf 9150611967044938924060) (lf 4362559517) (lf 4362559517)) (node (lf 1153045214430625952) (lf 130851414065166) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 70926889525313)) (node (node (lf 86441664369572614550798358) (lf 1135032463510175844) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12027736546106338197510) (lf 1116998268758130752) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1049465172316979368) (lf 96767358402586) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3178785))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 101716705222793) (lf 139649654702126) (lf 101716705222793) (lf 101716705222793)) (node (lf 12544308438262509879316) (lf 127552476479496) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056437) (lf 8781587024572645507120) (lf 2056437) (lf 2056437))) (node (node (lf 99516071190675) (lf 15436636262) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 94568201453592) (lf 1482805) (lf 1482805)) (node (lf 105785658228184424664121374) (lf 8560280119092047478796) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672658419804) (lf 9445795924111591833670) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8043618171440365453450) (lf 107214061568046) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592287) (lf 810740299420041256) (lf 4362592287) (lf 4362592287)) (node (lf 134706081112293) (lf 8781343814799604269076) (lf 134706081112293) (lf 134706081112293)) (lf 1157564759124410592)) (node (node (lf 8191075032088930599054) (lf 11543969816) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 127557309112456) (lf 1135043453861691504) (lf 127557309112456) (lf 127557309112456)) (node (lf 68727060930667) (lf 140747824168986) (lf 68727060930667) (lf 68727060930667)) (lf 3326251)))) (node (node (node (node (lf 548883) (lf 3162439) (lf 548883) (lf 548883)) (node (lf 123705863954585) (lf 125354795368476) (lf 123705863954585) (lf 123705863954585)) (node (lf 7449747535) (lf 8559955857719852957704) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833839) (lf 9445777885523826507802) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 15839109260) (lf 139650460008506) (lf 15839109260) (lf 15839109260)) (node (lf 6241869851) (lf 8781289767206029213708) (lf 6241869851) (lf 6241869851)) (node (lf 16980549861) (lf 140750776959046) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893331) (lf 837755297094647836) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 6862945485923151052828) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 9445426598155821203470) (lf 1843297) (lf 1843297)) (node (lf 141304358985951) (lf 130857722298476) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 51129237020685) (lf 1008913531800387648) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362543137) (lf 95669055258670) (lf 4362543137) (lf 4362543137)) (node (lf 1071984270166999238) (lf 140747421515796) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3326217))) (node (node (node (lf 1597603) (lf 3342673) (lf 1597603) (lf 1597603)) (node (lf 160535408869380) (lf 95668786282536) (lf 160535408869380) (lf 160535408869380)) (node (lf 14966972559) (lf 87970057289736) (lf 14966972559) (lf 14966972559)) (node (lf 70926084202605) (lf 8191291205416773091360) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 9961593105864873598982) (lf 13087473688) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 131404458762415) (lf 17047289982) (lf 131404458762415) (lf 131404458762415)) (node (lf 68725987057749) (lf 6493974566855176880140) (lf 68725987057749) (lf 68725987057749)) (node (lf 140754200461496) (lf 130856648556636) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 84122774184073) (lf 810740296400142376) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416524441) (lf 7822284264148849655836) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490641) (lf 129751902421006) (lf 141302345490641) (lf 141302345490641)) (lf 70927023841377)) (node (node (lf 990878240020267148) (lf 116561319690324) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231053472) (lf 1144037462198173792) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 136904835916005) (lf 8707863083279293595668) (lf 136904835916005) (lf 136904835916005)) (lf 3277077))) (node (node (node (lf 1543626759) (lf 3342687) (lf 1543626759) (lf 1543626759)) (node (lf 1384489) (lf 1409136) (lf 1384489) (lf 1384489)) (node (lf 6107619411) (lf 129751499767816) (lf 6107619411) (lf 6107619411)) (node (lf 70926084153393) (lf 120958090969136) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14161191059) (lf 12886040640) (lf 14161191059) (lf 14161191059)) (node (lf 1369155862660497448) (lf 139653412798566) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1135030266232471708) (lf 127552744914956) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17114816731) (lf 122059079008326) (lf 17114816731) (lf 17114816731))) (node (node (lf 10404224882845128286226) (lf 107215270019136) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8389091357) (lf 1116978477548830748) (lf 8389091357) (lf 8389091357)) (node (lf 15772459235) (lf 8707863079980758712334) (lf 15772459235) (lf 15772459235)) (lf 70926084087873)) (node (node (lf 122606352326811) (lf 136348770959472) (lf 122606352326811) (lf 122606352326811)) (node (lf 8486466157489772093634) (lf 1117018065336205412) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449976939) (lf 8117360110635189665818) (lf 7449976939) (lf 7449976939)) (lf 3195173))) (node (node (node (lf 1188972292462395396) (lf 3162479) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 828759099802173576) (lf 123157382692916) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 120960574963860) (lf 8191345235418162102280) (lf 120960574963860) (lf 120960574963860)) (node (lf 2056403) (lf 129754184122416) (lf 2056403) (lf 2056403))) (node (node (lf 99516339658901) (lf 16644137080) (lf 99516339658901) (lf 99516339658901)) (node (lf 12349513876) (lf 900818891721572376) (lf 12349513876) (lf 12349513876)) (node (lf 140202833862875) (lf 81373390077966) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224719085) (lf 140751448047696) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 18143888236557) (lf 878307492533633076) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523341883) (lf 864783494948585512) (lf 8523341883) (lf 8523341883)) (node (lf 134155989721314) (lf 8117288049742616723476) (lf 134155989721314) (lf 134155989721314)) (lf 1157563659344150720)) (node (node (lf 8191210140077751713934) (lf 105563317338136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 876611) (lf 76974940848136) (lf 876611) (lf 876611)) (node (lf 1639378441600868458) (lf 8707755000186771390490) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3309873)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (node (lf 123708011454621) (lf 139648446742556) (lf 123708011454621) (lf 123708011454621)) (node (lf 5302181903) (lf 6493947543058389352456) (lf 5302181903) (lf 5302181903)) (node (lf 110621361578709332567638062) (lf 108862389141536) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 147336437276676) (lf 3539321) (lf 147336437276676) (lf 147336437276676)) (node (lf 7449485359) (lf 123158187999296) (lf 7449485359) (lf 7449485359)) (node (lf 104576584825608357357961242) (lf 81373255860236) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16443547829) (lf 127557308317776) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546515) (lf 963877533110681628) (lf 10671546515) (lf 10671546515)) (node (lf 4362543129) (lf 6641611578635998052380) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329681) (lf 7305703364793423233038) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358756543) (lf 9445732885811436437596) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88521223397517) (lf 1116999922857476160) (lf 88521223397517) (lf 88521223397517)) (node (lf 70922862469153) (lf 864793394579767354) (lf 70922862469153) (lf 70922862469153)) (node (lf 1071983720075411622) (lf 9445624759837960749076) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3260685))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 6912548903) (lf 13423149096) (lf 6912548903) (lf 6912548903)) (node (lf 1513271053890756686) (lf 7674638242969750470664) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856913489) (lf 127554087092256) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 927828394254614662) (lf 13087522846) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 855780697969049742) (lf 123159664394326) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12839366271999406669852) (lf 8191075021639542636556) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8523849851) (lf 130856782774366) (lf 8523849851) (lf 8523849851))) (node (node (lf 101715094446217) (lf 109964250382376) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 8265105201110486532124) (lf 1531963) (lf 1531963)) (node (lf 123709890896033) (lf 8560181040999756775438) (lf 123709890896033) (lf 123709890896033)) (lf 70927023808577)) (node (node (lf 18144022454287) (lf 123158389456992) (lf 18144022454287) (lf 18144022454287)) (node (lf 581699) (lf 1144050656337707128) (lf 581699) (lf 581699)) (node (lf 136904835915945) (lf 6493974574551758274586) (lf 136904835915945) (lf 136904835915945)) (lf 3522841))) (node (node (node (lf 10134560903) (lf 3375461) (lf 10134560903) (lf 10134560903)) (node (lf 7046832169) (lf 98967723868206) (lf 7046832169) (lf 7046832169)) (node (lf 14698586323) (lf 8117459179931387346952) (lf 14698586323) (lf 14698586323)) (node (lf 111225898279995991730552880) (lf 130853695766576) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 138555109113976) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332690001951) (lf 114358605185036) (lf 53332690001951) (lf 53332690001951)) (node (lf 9372081034554964132026) (lf 140750776959046) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10404369013426501148690) (lf 126456924831846) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8389042205) (lf 9372062967922403770396) (lf 8389042205) (lf 8389042205)) (node (lf 15772442787) (lf 9445795893325266255886) (lf 15772442787) (lf 15772442787)) (lf 141304359002305)) (node (node (lf 122606352326799) (lf 139651063988336) (lf 122606352326799) (lf 122606352326799)) (node (lf 128107132035271) (lf 138551887888496) (lf 128107132035271) (lf 128107132035271)) (node (lf 876643) (lf 108861986488346) (lf 876643) (lf 876643)) (lf 3326245))) (node (node (node (lf 110511187370119) (lf 3342703) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560118009301034123400) (lf 136351522422836) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1540282755446358038) (lf 8560289124092278980616) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 8389599349) (lf 8560280138883256778800) (lf 8389599349) (lf 8389599349))) (node (node (lf 99516339626117) (lf 17046790270) (lf 99516339626117) (lf 99516339626117)) (node (lf 16376045716) (lf 7822284261949826400280) (lf 16376045716) (lf 16376045716)) (node (lf 140202833862863) (lf 8191020979543525720078) (lf 140202833862863) (lf 140202833862863)) (node (lf 1153060609606975724) (lf 9445732879214366670928) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1946378261) (lf 1135014320561684532) (lf 1946378261) (lf 1946378261)) (node (lf 12953575599) (lf 109962437984296) (lf 12953575599) (lf 12953575599)) (node (lf 61029942616135) (lf 96766955749396) (lf 61029942616135) (lf 61029942616135)) (lf 3252619)) (node (node (lf 35736342749209) (lf 10201464856) (lf 35736342749209) (lf 35736342749209)) (node (lf 1794255) (lf 7305550239107557474312) (lf 1794255) (lf 1794255)) (node (lf 139104127639725) (lf 120956614574106) (lf 139104127639725) (lf 139104127639725)) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624773784) (lf 117658348077086) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14027448519) (lf 84671522357256) (lf 14027448519) (lf 14027448519)) (node (lf 140203773452463) (lf 122056528871456) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 94567463469188) (lf 3416479) (lf 94567463469188) (lf 94567463469188)) (node (lf 7449600047) (lf 136352327729216) (lf 7449600047) (lf 7449600047)) (node (lf 14832853147) (lf 6493947545257412608012) (lf 14832853147) (lf 14832853147)) (node (lf 13872528070710125199416) (lf 1818718) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14429642887) (lf 107212853608476) (lf 14429642887) (lf 14429642887)) (node (lf 8120639513) (lf 810733702350274588) (lf 8120639513) (lf 8120639513)) (node (lf 53332555735073) (lf 8560081961807954444302) (lf 53332555735073) (lf 53332555735073)) (node (lf 1153061709118554334) (lf 9445795937305731367006) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 121506572230797) (lf 125357748936804) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197744801) (lf 125357748748388) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731273498665) (lf 120956211920916) (lf 57731273498665) (lf 57731273498665)) (lf 3211535))) (node (node (node (lf 172037) (lf 3195229) (lf 172037) (lf 172037)) (node (lf 11342766215) (lf 136350717116456) (lf 11342766215) (lf 11342766215)) (node (lf 184725470445649) (lf 8560081958509419560968) (lf 184725470445649) (lf 184725470445649)) (node (lf 62129856716849) (lf 8191345248612301635616) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 1409091) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715618958) (lf 15033303136) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 139103322218709) (lf 96766418878476) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523833403) (lf 140753058660456) (lf 8523833403) (lf 8523833403))) (node (node (lf 828750302635278484) (lf 107213658914856) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 137451705688218) (lf 9150593952646429409308) (lf 137451705688218) (lf 137451705688218)) (node (lf 1013431976714698912) (lf 120955809267726) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 70926889590897)) (node (node (lf 34636831121423) (lf 1144037463741677664) (lf 34636831121423) (lf 34636831121423)) (node (lf 1859779) (lf 1008908578629353530) (lf 1859779) (lf 1859779)) (node (lf 128108474212521) (lf 8560009910810986151962) (lf 128108474212521) (lf 128108474212521)) (lf 3277083))) (node (node (node (lf 11208351879) (lf 3424615) (lf 11208351879) (lf 11208351879)) (node (lf 89464347826477860678582280) (lf 126455514972206) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14698569875) (lf 114358336749576) (lf 14698569875) (lf 14698569875)) (node (lf 958547) (lf 8191246178216592326704) (lf 958547) (lf 958547))) (node (node (lf 46732801155093) (lf 15033172035) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318457409704) (lf 7084252369413516525592) (lf 97318457409704) (lf 97318457409704)) (node (lf 69825364451359) (lf 129751768203276) (lf 69825364451359) (lf 69825364451359)) (node (lf 8658067565) (lf 8560289158177139441734) (lf 8658067565) (lf 8658067565))) (node (node (lf 120409073885339) (lf 878300895061114926) (lf 120409073885339) (lf 120409073885339)) (node (lf 1423205656265392156) (lf 837764099294576670) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 7315726437) (lf 84672327663636) (lf 7315726437) (lf 7315726437)) (lf 141304224751841)) (node (node (lf 122606218076303) (lf 1144052856904466556) (lf 122606218076303) (lf 122606218076303)) (node (lf 127557309112518) (lf 9150621013826612281444) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040943843) (lf 122056126218266) (lf 16040943843) (lf 16040943843)) (lf 3195179))) (node (node (node (lf 756688309476966532) (lf 3482023) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 163834346553390) (lf 13423296570) (lf 163834346553390) (lf 163834346553390)) (node (lf 122060220809366) (lf 9445777875628221857800) (lf 122060220809366) (lf 122060220809366)) (node (lf 8389566565) (lf 8707908134668730171440) (lf 8389566565) (lf 8389566565))) (node (node (lf 7822230220957885309074) (lf 1008913529116033048) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1396149973103722518) (lf 1143997876692451352) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 140202699612319) (lf 9445399576558056931342) (lf 140202699612319) (lf 140202699612319)) (node (lf 1153060609204256988) (lf 130856648556636) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 6241361947) (lf 954870335869190202) (lf 6241361947) (lf 6241361947)) (node (lf 12819325087) (lf 954855487496159272) (lf 12819325087) (lf 12819325087)) (node (lf 13208364209916567142438) (lf 108861583835156) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 3514795)) (node (node (lf 10625612834976808796184) (lf 92369446043676) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1925315) (lf 8559928836122088685576) (lf 1925315) (lf 1925315)) (node (lf 138554371817644) (lf 130852219371546) (lf 138554371817644) (lf 138554371817644)) (lf 3277117))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 155653) (lf 155653)) (node (lf 106113677910173) (lf 13423050780) (lf 106113677910173) (lf 106113677910173)) (node (lf 1695823) (lf 81372987424776) (lf 1695823) (lf 1695823)) (node (lf 69826572574823) (lf 8707863086577828479002) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1155211) (lf 3252619) (lf 1155211) (lf 1155211)) (node (lf 15839133869) (lf 12483166266) (lf 15839133869) (lf 15839133869)) (node (lf 6376104027) (lf 6493893502061884063756) (lf 6376104027) (lf 6376104027)) (node (lf 16712114405) (lf 127556637229126) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080579607) (lf 107213927710748) (lf 2080579607) (lf 2080579607)) (node (lf 1564823) (lf 9297870667660967264284) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161129118) (lf 8191048001141289992206) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 14093889002893577273406) (lf 140752387571806) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 51129505521677) (lf 954870336271843392) (lf 51129505521677) (lf 51129505521677)) (node (lf 9371810785588751483038) (lf 9150620980841263448104) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108608413863) (lf 127553281785876) (lf 128108608413863) (lf 128108608413863)) (lf 3227913))) (node (node (node (lf 1597579) (lf 3244369) (lf 1597579) (lf 1597579)) (node (lf 15167963299) (lf 138549069316126) (lf 15167963299) (lf 15167963299)) (node (lf 16040714439) (lf 9445426594857286320136) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712696787118) (lf 108862389141536) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1216014782356905990) (lf 3473791) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 97318524477583) (lf 15436677222) (lf 97318524477583) (lf 97318524477583)) (node (lf 16846119067) (lf 8559982881516640485388) (lf 16846119067) (lf 16846119067)) (node (lf 141303956185273) (lf 122060555403356) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 31338296188937) (lf 1008913529518686238) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953526441) (lf 9150422815860589019164) (lf 12953526441) (lf 12953526441)) (node (lf 123710025212113) (lf 120955809267726) (lf 123710025212113) (lf 123710025212113)) (lf 2105473)) (node (node (lf 720662262378037388) (lf 138551888470140) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 869299194036617376) (lf 1026943871886327904) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 62129454227497) (lf 140747421515796) (lf 62129454227497) (lf 62129454227497)) (lf 3522835))) (node (node (node (lf 1105927) (lf 3211615) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 12886310976) (lf 15503581351) (lf 15503581351)) (node (lf 15034097870) (lf 120955406614536) (lf 15034097870) (lf 15034097870)) (node (lf 70926084186161) (lf 108863462883376) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10109185061857406386195) (lf 12483387450) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 62126769446959) (lf 136354743648356) (lf 62126769446959) (lf 62126769446959)) (node (lf 1008927827197329564) (lf 1146892) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16980599003) (lf 8191291226307494019142) (lf 16980599003) (lf 16980599003))) (node (node (lf 32437673631771) (lf 107214464712756) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389140539) (lf 9298185919634883772444) (lf 8389140539) (lf 8389140539)) (node (lf 6913040483) (lf 140747018862606) (lf 6913040483) (lf 6913040483)) (lf 70926621089889)) (node (node (lf 88521357615255) (lf 1144039662764933220) (lf 88521357615255) (lf 88521357615255)) (node (lf 127008023060679) (lf 9298276011418640646208) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129196200) (lf 7305703371390492999706) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3211553))) (node (node (node (lf 22541666164743) (lf 3260781) (lf 22541666164743) (lf 22541666164743)) (node (lf 128105521225897) (lf 102266661453876) (lf 128105521225897) (lf 128105521225897)) (node (lf 121510330785941) (lf 129751499767816) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007267) (lf 120958090969136) (lf 2007267) (lf 2007267))) (node (node (lf 99516339626131) (lf 1138800) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825639445) (lf 1135001674298916888) (lf 3825639445) (lf 3825639445)) (node (lf 105785658228184424395685918) (lf 8781650055176219508748) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224768237) (lf 120960238452816) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 8043618172539877081226) (lf 1116999921649516590) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523358271) (lf 7084387486198430908456) (lf 8523358271) (lf 8523358271)) (node (lf 1099008067021611234) (lf 9445426601454356086804) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 1157564759124410560)) (node (node (lf 8191210140627843104918) (lf 95667712540696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 745551) (lf 1144050653250650224) (lf 745551) (lf 745551)) (node (lf 68727060930661) (lf 108861986488346) (lf 68727060930661) (lf 68727060930661)) (lf 3440943)))) (node (node (node (node (lf 1161964988953313284) (lf 3211591) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 123708011454623) (lf 10469900316) (lf 123708011454623) (lf 123708011454623)) (node (lf 5436465167) (lf 8707529810309797806088) (lf 5436465167) (lf 5436465167)) (node (lf 69826438291503) (lf 8781713113267584204826) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 147336437276676) (lf 3449251) (lf 147336437276676) (lf 147336437276676)) (node (lf 129754184654988) (lf 13423345728) (lf 129754184654988) (lf 129754184654988)) (node (lf 6376087579) (lf 5682263784414951669772) (lf 6376087579) (lf 6376087579)) (node (lf 16980549845) (lf 1704016) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671562903) (lf 864776899690758172) (lf 10671562903) (lf 10671562903)) (node (lf 3825639465) (lf 900812294920142876) (lf 3825639465) (lf 3825639465)) (node (lf 53332690051153) (lf 87970459942926) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358985919) (lf 140753327095916) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 6241361941) (lf 1026927930309902400) (lf 6241361941) (lf 6241361941)) (node (lf 4362477601) (lf 837768498280611892) (lf 4362477601) (lf 4362477601)) (node (lf 1071984270166999206) (lf 108861583835156) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3178765))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 160535408967684) (lf 98967321215016) (lf 160535408967684) (lf 160535408967684)) (node (lf 16040714383) (lf 8560009900915381501960) (lf 16040714383) (lf 16040714383)) (node (lf 62129856946257) (lf 9445669802431304302624) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 96217938911367) (lf 10470121500) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221903) (lf 123159530176596) (lf 131403519221903) (lf 131403519221903)) (node (lf 53332555767837) (lf 87970325725196) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905574121656) (lf 140752253354076) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 88520954929289) (lf 878300894658461736) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622825) (lf 954873082634993692) (lf 16711622825) (lf 16711622825)) (node (lf 123710025113761) (lf 130851414065166) (lf 123710025113761) (lf 123710025113761)) (lf 70927023841345)) (node (node (lf 990879889489035404) (lf 1144030866671910996) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 9445602264933327044768) (lf 1135032461966671972) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608659657) (lf 8781650059574266019860) (lf 128108608659657) (lf 128108608659657)) (lf 3293461))) (node (node (node (lf 2617368583) (lf 3440993) (lf 2617368583) (lf 2617368583)) (node (lf 2751782921) (lf 16644407416) (lf 2751782921) (lf 2751782921)) (node (lf 5839151123) (lf 130851011411976) (lf 5839151123) (lf 5839151123)) (node (lf 62129454063665) (lf 122057602613296) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403111059) (lf 13087801408) (lf 10403111059) (lf 10403111059)) (node (lf 1369155863667154990) (lf 16643981424) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1826911) (lf 130851279847436) (lf 1826911) (lf 1826911)) (node (lf 17114816699) (lf 127556637229126) (lf 17114816699) (lf 17114816699))) (node (node (lf 10404368998033204142098) (lf 123156845822019) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362510365) (lf 1134992876326748188) (lf 4362510365) (lf 4362510365)) (node (lf 15369789603) (lf 8781650056275731136526) (lf 15369789603) (lf 15369789603)) (lf 116061638501487749844697152)) (node (node (lf 88521357582479) (lf 136352529055856) (lf 88521357582479) (lf 88521357582479)) (node (lf 7896134315035445444742) (lf 126457259884646) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255283307) (lf 8191147086930162090010) (lf 8255283307) (lf 8255283307)) (lf 3227941))) (node (node (node (lf 9740061028098481635332) (lf 3211631) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1044936280432255142) (lf 125356405981236) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 134154714497172) (lf 8560280116893024223240) (lf 134154714497172) (lf 134154714497172)) (node (lf 1859795) (lf 130853695766576) (lf 1859795) (lf 1859795))) (node (node (lf 117108525703317) (lf 16644595832) (lf 117108525703317) (lf 117108525703317)) (node (lf 16376070325) (lf 810731503327019032) (lf 16376070325) (lf 16376070325)) (node (lf 123710025195679) (lf 7305577264003856629774) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224719069) (lf 8191345275000580702288) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 2214830107) (lf 1008913530995081268) (lf 2214830107) (lf 2214830107)) (node (lf 4228243487) (lf 954873083440300072) (lf 4228243487) (lf 4228243487)) (node (lf 134156258156770) (lf 8191075026037589147668) (lf 134156258156770) (lf 134156258156770)) (lf 3162371)) (node (node (lf 1318945) (lf 13423018008) (lf 1318945) (lf 1318945)) (node (lf 876635) (lf 5460875831733246869512) (lf 876635) (lf 876635)) (node (lf 1639378441399517284) (lf 114359544709146) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3326257)))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (node (lf 123708011454617) (lf 95668115193886) (lf 123708011454617) (lf 123708011454617)) (node (lf 7449862223) (lf 84671522357256) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332299202606) (lf 114359947362336) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 95118293049477) (lf 3187075) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026184060943) (lf 125357211287616) (lf 61026184060943) (lf 61026184060943)) (node (lf 14967087323) (lf 8117234002149041668108) (lf 14967087323) (lf 14967087323)) (node (lf 16443416757) (lf 129756331606096) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429642899) (lf 1008913529384468508) (lf 14429642899) (lf 14429642899)) (node (lf 8120705081) (lf 9297942725255005323292) (lf 8120705081) (lf 8120705081)) (node (lf 53332689952801) (lf 7674638246268285353998) (lf 53332689952801) (lf 53332689952801)) (node (lf 140204578824415) (lf 9445777921807710224476) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 121506840682651) (lf 1135014321366990912) (lf 121506840682651) (lf 121506840682651)) (node (lf 96718788228421268019740704) (lf 1008908582655885370) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1908841) (lf 114359142055956) (lf 1908841) (lf 1908841)) (lf 3293453))) (node (node (node (lf 73733) (lf 3539287) (lf 73733) (lf 73733)) (node (lf 6912598055) (lf 123156577386536) (lf 6912598055) (lf 6912598055)) (node (lf 184724396580942) (lf 96766150443016) (lf 184724396580942) (lf 184724396580942)) (node (lf 62129856913457) (lf 129753110380576) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 927837190347636870) (lf 11275427880) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1071961176731410598) (lf 138552827412566) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12839492374438441861148) (lf 8560009903114404757516) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389615707) (lf 140752387571806) (lf 8389615707) (lf 8389615707))) (node (node (lf 101715631349897) (lf 1008913530189774888) (lf 101715631349897) (lf 101715631349897)) (node (lf 483355) (lf 9371909845535072895004) (lf 483355) (lf 483355)) (node (lf 141302345474209) (lf 9445624756539425865742) (lf 141302345474209) (lf 141302345474209)) (lf 70927023743073)) (node (node (lf 34636831121435) (lf 1117015865977405536) (lf 34636831121435) (lf 34636831121435)) (node (lf 680003) (lf 1035937877135769646) (lf 680003) (lf 680003)) (node (lf 128108608430249) (lf 87971265249306) (lf 128108608430249) (lf 128108608430249)) (lf 3162395))) (node (node (node (lf 11208302727) (lf 3457381) (lf 11208302727) (lf 11208302727)) (node (lf 3825541129) (lf 102266258800686) (lf 3825541129) (lf 3825541129)) (node (lf 14295916691) (lf 8191246156226359771144) (lf 14295916691) (lf 14295916691)) (node (lf 111225898279994892218925104) (lf 140749300564016) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 29138736029715) (lf 14362435670) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751783081) (lf 139654620758136) (lf 106114751783081) (lf 106114751783081)) (node (lf 69825498701855) (lf 120955675049996) (lf 69825498701855) (lf 69825498701855)) (node (lf 2072701) (lf 8191345269503022563398) (lf 2072701) (lf 2072701))) (node (node (lf 87421711769747) (lf 13087637616) (lf 87421711769747) (lf 87421711769747)) (node (lf 1423172670513905692) (lf 9372080982320913285148) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 8634112179769926238370) (lf 5903651739295679725588) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304358969569)) (node (node (lf 122608365609119) (lf 1135043458626453624) (lf 122608365609119) (lf 122608365609119)) (node (lf 114912455614601) (lf 1135030259722092640) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 114359544709146) (lf 16040960235) (lf 16040960235)) (lf 3424553))) (node (node (node (lf 110512261111943) (lf 3375473) (lf 110512261111943) (lf 110512261111943)) (node (lf 1044936280432255112) (lf 138550545711156) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 122609976631495) (lf 8707863076682223829000) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131109) (lf 8781641067768174051376) (lf 8121131109) (lf 8121131109))) (node (node (lf 117110136348821) (lf 17047249022) (lf 117110136348821) (lf 117110136348821)) (node (lf 466983) (lf 864774698855563288) (lf 466983) (lf 466983)) (node (lf 140202833862815) (lf 8559955861018387841038) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153060609606975708) (lf 122060555403356) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51129237069845) (lf 1144021519816441908) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953575583) (lf 1117002670025932840) (lf 12953575583) (lf 12953575583)) (node (lf 61029808365639) (lf 8117360107336654782484) (lf 61029808365639) (lf 61029808365639)) (lf 3293443)) (node (node (lf 53328528793625) (lf 138548666662936) (lf 53328528793625) (lf 53328528793625)) (node (lf 1925327) (lf 7674485120582419595272) (lf 1925327) (lf 1925327)) (node (lf 139104127590573) (lf 122056126218266) (lf 139104127590573) (lf 139104127590573)) (lf 3522871)))) (node (node (node (node (lf 1335431) (lf 3293515) (lf 1335431) (lf 1335431)) (node (lf 1008911880453079196) (lf 123155906297886) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14966989007) (lf 8117261021547782684680) (lf 14966989007) (lf 14966989007)) (node (lf 140203773255855) (lf 127554087092256) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 94568470126730) (lf 3539325) (lf 94568470126730) (lf 94568470126730)) (node (lf 7449468943) (lf 138551351017536) (lf 7449468943) (lf 7449468943)) (node (lf 14967070931) (lf 84671790792716) (lf 14967070931) (lf 14967070931)) (node (lf 1693423836756607032) (lf 1900648) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 7895918115861830975622) (lf 1116999920441557020) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 9371756723147742019612) (lf 12953526453) (lf 12953526453)) (node (lf 70925010313249) (lf 8781442890692871716878) (lf 70925010313249) (lf 70925010313249)) (node (lf 1153061709118554302) (lf 8781713156148537688168) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 88521223348365) (lf 126457260564582) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288670369) (lf 126457260376166) (lf 106115288670369) (lf 106115288670369)) (node (lf 66528037642343) (lf 122055723565076) (lf 66528037642343) (lf 66528037642343)) (lf 3244303))) (node (node (node (lf 9463472261) (lf 3277149) (lf 9463472261) (lf 9463472261)) (node (lf 15503532199) (lf 138549740404776) (lf 15503532199) (lf 15503532199)) (node (lf 123709085573321) (lf 8781442887394336833544) (lf 123709085573321) (lf 123709085573321)) (node (lf 70926084186217) (lf 8560280130087163756576) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1543675923) (lf 1597612) (lf 1543675923) (lf 1543675923)) (node (lf 1071961176664227982) (lf 136354475212896) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123709890928797) (lf 8191147079233580695564) (lf 123709890928797) (lf 123709890928797)) (node (lf 8255266875) (lf 130857722298476) (lf 8255266875) (lf 8255266875))) (node (node (lf 828746454143238280) (lf 1116999921246863400) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16778748058) (lf 9298167905236374257692) (lf 16778748058) (lf 16778748058)) (node (lf 1153045214564941984) (lf 122055320911886) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70926889590881)) (node (node (lf 52229017165839) (lf 1035953271707844708) (lf 52229017165839) (lf 52229017165839)) (node (lf 1630279) (lf 109964048597056) (lf 1630279) (lf 1630279)) (node (lf 136904835670185) (lf 8707583863400931000346) (lf 136904835670185) (lf 136904835670185)) (lf 3293467))) (node (node (node (lf 13355835527) (lf 3539303) (lf 13355835527) (lf 13355835527)) (node (lf 97318121824393) (lf 11677859886) (lf 97318121824393) (lf 97318121824393)) (node (lf 8043744303020015894674) (lf 8191291192222633558024) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007715) (lf 8560181059691454447664) (lf 1007715) (lf 1007715))) (node (node (lf 46732801187861) (lf 15033983072) (lf 46732801187861) (lf 46732801187861)) (node (lf 105564995961004) (lf 900805697581842456) (lf 105564995961004) (lf 105564995961004)) (node (lf 69825364418591) (lf 130851279847436) (lf 69825364418591) (lf 69825364418591)) (node (lf 8658067549) (lf 8707863110767084290118) (lf 8658067549) (lf 8658067549))) (node (node (lf 6862900449933387776138) (lf 878304193596047406) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564735) (lf 837764099965665320) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 8117261028144852451348) (lf 7852630117) (lf 7852630117)) (lf 141304224751809)) (node (node (lf 122606218043535) (lf 85772107743256) (lf 122606218043535) (lf 122606218043535)) (node (lf 114362699792520) (lf 1117018059967430756) (lf 114362699792520) (lf 114362699792520)) (node (lf 16846282987) (lf 127553684439066) (lf 16846282987) (lf 16846282987)) (lf 3244331))) (node (node (node (lf 900803497552822404) (lf 3391859) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 19999309882) (lf 116560715481146) (lf 19999309882) (lf 19999309882)) (node (lf 118211594469526) (lf 8781713103371979554824) (lf 118211594469526) (lf 118211594469526)) (node (lf 8389566549) (lf 114362497499206) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822230218758660702340) (lf 107212585173016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564857) (lf 6862900449926877265948) (lf 1564857) (lf 1564857)) (node (lf 140202699579551) (lf 84671925010446) (lf 140202699579551) (lf 140202699579551)) (node (lf 2089087) (lf 140752253354076) (lf 2089087) (lf 2089087))) (node (node (lf 18143888187405) (lf 1035935129162006586) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325179) (lf 8486529186987256873000) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777123) (lf 114359142055956) (lf 131407277777123) (lf 131407277777123)) (lf 3547567)) (node (node (lf 10625756950164884652056) (lf 95667980976156) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1925339) (lf 8707502788712033533960) (lf 1925339) (lf 1925339)) (node (lf 138554371768492) (lf 140747824168986) (lf 138554371768492) (lf 138554371768492)) (lf 3309885))))) (node (node (node (node (node (lf 155655) (lf 3522881) (lf 155655) (lf 155655)) (node (lf 123705863954589) (lf 116558702215196) (lf 123705863954589) (lf 123705863954589)) (node (lf 5436465223) (lf 8117233999950018412552) (lf 5436465223) (lf 5436465223)) (node (lf 62129856897071) (lf 8781650062872800903194) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1171595) (lf 3375481) (lf 1171595) (lf 1171595)) (node (lf 129754184654988) (lf 136351925076026) (lf 129754184654988) (lf 129754184654988)) (node (lf 6241869907) (lf 78074720927756) (lf 6241869907) (lf 6241869907)) (node (lf 16712114389) (lf 129755660517446) (lf 16712114389) (lf 16712114389))) (node (node (lf 5838675991) (lf 810733699330375708) (lf 5838675991) (lf 5838675991)) (node (lf 1368215) (lf 9371657643955939688476) (lf 1368215) (lf 1368215)) (node (lf 9371954918370892693662) (lf 8559982882616152113166) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 14093889002892771967038) (lf 130857453863016) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 6241394717) (lf 963877535526600768) (lf 6241394717) (lf 6241394717)) (node (lf 1581121) (lf 1116985074618597416) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 129752305074196) (lf 131407143526599) (lf 131407143526599)) (lf 3260681))) (node (node (node (lf 1335443) (lf 3260753) (lf 1335443) (lf 1335443)) (node (lf 6778429481) (lf 139648580960286) (lf 6778429481) (lf 6778429481)) (node (lf 13893165199) (lf 87970057289736) (lf 13893165199) (lf 13893165199)) (node (lf 1144045712428351662) (lf 114359947362336) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1216014783430647814) (lf 3309953) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 131403519221927) (lf 1638512) (lf 131403519221927) (lf 131403519221927)) (node (lf 9224371956933029675162) (lf 8707556834106585333772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140754200461544) (lf 127558113624156) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10330428900450345598996) (lf 107212987826206) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953526425) (lf 9297996768450533867548) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490653) (lf 122055320911886) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841401)) (node (node (lf 990879889489084564) (lf 139651400097918) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1153027620231119024) (lf 123156845953120) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66527500738601) (lf 8707854076080038838292) (lf 66527500738601) (lf 66527500738601)) (lf 3195157))) (node (node (node (lf 1006706695) (lf 3277151) (lf 1006706695) (lf 1006706695)) (node (lf 15503515783) (lf 1638572) (lf 15503515783) (lf 15503515783)) (node (lf 15034097864) (lf 122054918258696) (lf 15034097864) (lf 15034097864)) (node (lf 62129722499121) (lf 114361021104176) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10134659219) (lf 12482797626) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446953) (lf 138553766936676) (lf 62126769446953) (lf 62126769446953)) (node (lf 1135030266232520860) (lf 120955675049996) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980598971) (lf 8781587036667273412678) (lf 16980598971) (lf 16980598971))) (node (node (lf 50031738740763) (lf 102266125246522) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959857181) (lf 9371972895929856196636) (lf 3959857181) (lf 3959857181)) (node (lf 7181492323) (lf 8191345238716696985614) (lf 7181492323) (lf 7181492323)) (lf 70926621089857)) (node (node (lf 88521357615247) (lf 126456924340326) (lf 88521357615247) (lf 88521357615247)) (node (lf 127007083520135) (lf 123158725001312) (lf 127007083520135) (lf 127007083520135)) (node (lf 1117020815994978472) (lf 7674638252865355120666) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3277089))) (node (node (node (lf 9740061028098481635332) (lf 3309933) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128104984289417) (lf 105565196386356) (lf 128104984289417) (lf 128104984289417)) (node (lf 134705007206549) (lf 130851011411976) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007251) (lf 122057602613296) (lf 2007251) (lf 2007251))) (node (node (lf 117108525670547) (lf 917571) (lf 117108525670547) (lf 117108525670547)) (node (lf 434197) (lf 9371729699350954491928) (lf 434197) (lf 434197)) (node (lf 105785658223678075989245982) (lf 5682263785514463297550) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 141304224768221) (lf 122059750096976) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1286173) (lf 1135014320159031342) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 900822191330246696) (lf 4228341807) (lf 4228341807)) (node (lf 1099008067021611234) (lf 87970862596116) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 1157564759124213952)) (node (node (lf 8191210140627843104910) (lf 98966247473176) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 876623) (lf 1144052852273938544) (lf 876623) (lf 876623)) (node (lf 13429788193594314408036) (lf 8191246166121964421146) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178801)))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 1106053) (lf 1106053)) (node (lf 106113677893785) (lf 136349911810076) (lf 106113677893785) (lf 106113677893785)) (node (lf 6375989319) (lf 8781316786604770230280) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332567834702) (lf 96767761055776) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 17985282052) (lf 3473785) (lf 17985282052) (lf 17985282052)) (node (lf 1433647) (lf 116561118134336) (lf 1433647) (lf 1433647)) (node (lf 6107586587) (lf 5903624713299868942348) (lf 6107586587) (lf 6107586587)) (node (lf 16980549813) (lf 120960238452816) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893319) (lf 878307490923020316) (lf 10268893319) (lf 10268893319)) (node (lf 8120639541) (lf 8264898035527627112476) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329693) (lf 87970459942926) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358887647) (lf 140753461313646) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6241361933) (lf 1035935129564659776) (lf 6241361933) (lf 6241361933)) (node (lf 8657575985) (lf 864790096044884020) (lf 8657575985) (lf 8657575985)) (node (lf 1044962122311188646) (lf 8191246162823429537812) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3195149))) (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 102265856147496) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125265038) (lf 96766150443016) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946225) (lf 120957017227296) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 113811198828687) (lf 13087506460) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403384938639) (lf 14227996756) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725987057693) (lf 87970325725196) (lf 68725987057693) (lf 68725987057693)) (node (lf 140754200363192) (lf 127558247841886) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 88520954912905) (lf 878304193193394216) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622809) (lf 8412670146501176623132) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490593) (lf 108861181181966) (lf 141302345490593) (lf 141302345490593)) (lf 70927023808625)) (node (node (lf 1302559) (lf 117660831318102) (lf 1302559) (lf 1302559)) (node (lf 1153027619828400288) (lf 136350985551984) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 128108608659625) (lf 8707908119275567382548) (lf 128108608659625) (lf 128108608659625)) (lf 3375385))) (node (node (node (lf 4764852231) (lf 3490145) (lf 4764852231) (lf 4764852231)) (node (lf 26940786663433) (lf 16912842876) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107586579) (lf 140746616209416) (lf 6107586579) (lf 6107586579)) (node (lf 70926083956785) (lf 127555160834096) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 14161240211) (lf 1638595) (lf 14161240211) (lf 14161240211)) (node (lf 1369155863667154984) (lf 16912449648) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 53332690034775) (lf 108861046964236) (lf 53332690034775) (lf 53332690034775)) (node (lf 16846250171) (lf 129755660517446) (lf 16846250171) (lf 16846250171))) (node (node (lf 10404369013426501156891) (lf 123158389948512) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8389140533) (lf 1144000075715706908) (lf 8389140533) (lf 8389140533)) (node (lf 15772475619) (lf 8707908115977032499214) (lf 15772475619) (lf 15772475619)) (lf 141304359002361)) (node (node (lf 122606352326807) (lf 138551552344176) (lf 122606352326807) (lf 122606352326807)) (node (lf 8486430125394151096454) (lf 1144040762612105318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893035) (lf 8560081968405024210970) (lf 893035) (lf 893035)) (lf 3260709))) (node (node (node (lf 1188972293469052934) (lf 3285391) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1044931881915957384) (lf 126455917625396) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 134155184283796) (lf 8707854069482969071624) (lf 134155184283796) (lf 134155184283796)) (node (lf 137455329886418) (lf 140749300564016) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 99516071190661) (lf 16912572540) (lf 99516071190661) (lf 99516071190661)) (node (lf 134152768102548) (lf 9297969744653746339864) (lf 134152768102548) (lf 134152768102548)) (node (lf 140202833862871) (lf 81373390077966) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224653533) (lf 9445723872015111913552) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51129505521691) (lf 107214464221236) (lf 51129505521691) (lf 51129505521691)) (node (lf 8523341871) (lf 1008916278968844328) (lf 8523341871) (lf 8523341871)) (node (lf 134156258181349) (lf 96766955749396) (lf 134156258181349) (lf 134156258181349)) (lf 3195139)) (node (node (lf 18144022470681) (lf 116558433779736) (lf 18144022470681) (lf 18144022470681)) (node (lf 1486246157188972610) (lf 5682236760618164142088) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1639378441600868452) (lf 8117504225823265783834) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (node (lf 864779649745649816) (lf 105563719991326) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 6375989263) (lf 7305604282303086018568) (lf 6375989263) (lf 6375989263)) (node (lf 131407411994799) (lf 1310752) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 774704907278172292) (lf 3219847) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3154436111) (lf 126456722931776) (lf 3154436111) (lf 3154436111)) (node (lf 14832853203) (lf 8191020978444014092300) (lf 14832853203) (lf 14832853203)) (node (lf 2039929) (lf 130855843250256) (lf 2039929) (lf 2039929))) (node (node (lf 10671546503) (lf 1026927927893983260) (lf 10671546503) (lf 10671546503)) (node (lf 3825541145) (lf 7084360458003596869660) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329633) (lf 96766553096206) (lf 70925010329633) (lf 70925010329633)) (node (lf 140204578824383) (lf 8781713149551467921500) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 86322065875085) (lf 1144021520621748288) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691323553) (lf 1135009372222488634) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129454243941) (lf 8117504222524730900500) (lf 62129454243941) (lf 62129454243941)) (lf 3326221))) (node (node (node (lf 1409392645) (lf 3490139) (lf 1409392645) (lf 1409392645)) (node (lf 11342766243) (lf 125355600674856) (lf 11342766243) (lf 11342766243)) (node (lf 184725470322766) (lf 8117360100739585015816) (lf 184725470322766) (lf 184725470322766)) (node (lf 70926084202577) (lf 130852622024736) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 927837191354310794) (lf 13087604776) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1071953480082833550) (lf 139652339056726) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 139103322218715) (lf 8707583855704349605900) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615675) (lf 129757942218856) (lf 8389615675) (lf 8389615675))) (node (node (lf 6789122479188201341064) (lf 1026927928699289640) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12752216218) (lf 8412724189696705167388) (lf 12752216218) (lf 12752216218)) (node (lf 141302345375905) (lf 114358739402766) (lf 141302345375905) (lf 141302345375905)) (lf 70927023743041)) (node (node (lf 52229017165851) (lf 1135030264486920288) (lf 52229017165851) (lf 52229017165851)) (node (lf 1630403) (lf 7822284277342989189172) (lf 1630403) (lf 1630403)) (node (lf 136904835899593) (lf 87971265249306) (lf 136904835899593) (lf 136904835899593)) (lf 3195163))) (node (node (node (lf 13355786375) (lf 3359079) (lf 13355786375) (lf 13355786375)) (node (lf 7046766601) (lf 105564793733166) (lf 7046766601) (lf 7046766601)) (node (lf 14698602707) (lf 8560181037701221892104) (lf 14698602707) (lf 14698602707)) (node (lf 1007733) (lf 108863462883376) (lf 1007733) (lf 1007733))) (node (node (lf 29139004497941) (lf 14362894422) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766697) (lf 139654889193596) (lf 106114751766697) (lf 106114751766697)) (node (lf 69825364451415) (lf 122055186694156) (lf 69825364451415) (lf 69825364451415)) (node (lf 8389615709) (lf 8707854103567829532742) (lf 8389615709) (lf 8389615709))) (node (node (lf 102815008792731) (lf 136352529481848) (lf 102815008792731) (lf 102815008792731)) (node (lf 1423205656265441308) (lf 6862945487022662680606) (lf 1423205656265441308) (lf 1423205656265441308)) (node (lf 1876069) (lf 6493947549655459119124) (lf 1876069) (lf 1876069)) (lf 141304358969537)) (node (node (lf 87421577519247) (lf 1144050654123114616) (lf 87421577519247) (lf 87421577519247)) (node (lf 128106595147913) (lf 1144037459111051360) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726115) (lf 1261594) (lf 15906726115) (lf 15906726115)) (lf 3457321))) (node (node (node (lf 110512261111941) (lf 3441009) (lf 110512261111941) (lf 110512261111941)) (node (lf 19998916654) (lf 139650057355316) (lf 19998916654) (lf 19998916654)) (node (lf 122609976533143) (lf 8781650052977196253192) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131093) (lf 8560289146082511536176) (lf 8121131093) (lf 8121131093))) (node (node (lf 6641530511650192507012) (lf 702645109250031640) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516135) (lf 9150620972045170425880) (lf 516135) (lf 516135)) (node (lf 140202699612375) (lf 8707529813608332689422) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153060609606910172) (lf 127558113624156) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1946378253) (lf 878307492936286266) (lf 1946378253) (lf 1946378253)) (node (lf 17114341567) (lf 1135017068535447592) (lf 17114341567) (lf 17114341567)) (node (lf 61029808136231) (lf 8191147083631627206676) (lf 61029808136231) (lf 61029808136231)) (lf 3318163)) (node (node (lf 53330676293663) (lf 139648178307096) (lf 53330676293663) (lf 53330676293663)) (node (lf 1695883) (lf 78074452492296) (lf 1695883) (lf 1695883)) (node (lf 138554371817700) (lf 127553684439066) (lf 138554371817700) (lf 138554371817700)) (lf 3178813)))) (node (node (node (node (lf 1597575) (lf 3342667) (lf 1597575) (lf 1597575)) (node (lf 1008911880453079192) (lf 125354929586206) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 16040730831) (lf 8191047997842755108872) (lf 16040730831) (lf 16040730831)) (node (lf 1144045712696983758) (lf 129753110380576) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 774704907278172292) (lf 3359103) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026049777679) (lf 139650862661696) (lf 61026049777679) (lf 61026049777679)) (node (lf 16846151899) (lf 84671790792716) (lf 16846151899) (lf 16846151899)) (node (lf 1693419988130267192) (lf 1933420) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 1253401) (lf 1134992876326379548) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 8264979100320919928860) (lf 12416622761) (lf 12416622761)) (node (lf 70925010214945) (lf 108861181181966) (lf 70925010214945) (lf 70925010214945)) (node (lf 1153061709118423230) (lf 9445795942803289505896) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 121506840682645) (lf 13423370352) (lf 121506840682645) (lf 121506840682645)) (node (lf 141300197695665) (lf 13423181936) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129454243881) (lf 127553281785876) (lf 62129454243881) (lf 62129454243881)) (lf 3260687))) (node (node (node (lf 10000343173) (lf 3293533) (lf 10000343173) (lf 10000343173)) (node (lf 11745419427) (lf 139649252048936) (lf 11745419427) (lf 11745419427)) (node (lf 123159329751240) (lf 108860778528776) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129722695761) (lf 9445723845626832846880) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1812111379) (lf 11678081070) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 138553498501216) (lf 1450033) (lf 1450033)) (node (lf 139103322218653) (lf 8560081960708442816524) (lf 139103322218653) (lf 139103322218653)) (node (lf 8255135803) (lf 140753327095916) (lf 8255135803) (lf 8255135803))) (node (node (lf 828750302635278472) (lf 1135014319756378152) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 137451705688218) (lf 9371954881531346681884) (lf 137451705688218) (lf 137451705688218)) (node (lf 9445746397716005126304) (lf 127552879132686) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 70926889590849)) (node (node (lf 52231030448159) (lf 125357412712548) (lf 52231030448159) (lf 52231030448159)) (node (lf 12027736550504854511682) (lf 1008911877164236864) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1117020816129425608) (lf 8781370839695903424538) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3326235))) (node (node (node (lf 13355901063) (lf 3178861) (lf 13355901063) (lf 13355901063)) (node (lf 128104984289447) (lf 136351119769646) (lf 128104984289447) (lf 128104984289447)) (node (lf 1744981) (lf 120955406614536) (lf 1744981) (lf 1744981)) (node (lf 811091) (lf 8191291214212866113584) (lf 811091) (lf 811091))) (node (node (lf 83417800140907063963435012) (lf 15302418532) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105564995961000) (lf 7084261376612771282968) (lf 105564995961000) (lf 105564995961000)) (node (lf 105785658228184424664186958) (lf 140746884644876) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8389566557) (lf 8781650087062056714310) (lf 8389566557) (lf 8389566557))) (node (node (lf 8043492070650799079562) (lf 878307492130979886) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592315) (lf 6862972514117985091624) (lf 4362592315) (lf 4362592315)) (node (lf 13134604257418583777378) (lf 8191048004439824875540) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 141304224555201)) (node (node (lf 122608365592719) (lf 86871619387416) (lf 122608365592719) (lf 122608365592719)) (node (lf 1044949476249747592) (lf 1135032458745348196) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1126030764565946594) (lf 129752707727386) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3260715))) (node (node (node (lf 900812293645844612) (lf 3473779) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 163834346553390) (lf 123157785346106) (lf 163834346553390) (lf 163834346553390)) (node (lf 122060220711062) (lf 9445795890026731372552) (lf 122060220711062) (lf 122060220711062)) (node (lf 7852564565) (lf 1622086) (lf 7852564565) (lf 7852564565))) (node (node (lf 7822230220957683957892) (lf 878288799225069596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515687) (lf 7895918118056491204636) (lf 1515687) (lf 1515687)) (node (lf 9371954918371161194702) (lf 7305604285601620901902) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023726687) (lf 127558247841886) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 2214830101) (lf 107214866874426) (lf 2214830101) (lf 2214830101)) (node (lf 12819226783) (lf 1026913081534218280) (lf 12819226783) (lf 12819226783)) (node (lf 128108608643271) (lf 1212436) (lf 128108608643271) (lf 128108608643271)) (lf 3383707)) (node (node (lf 10625756967207516225564) (lf 98966515908636) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1794187) (lf 6493920521460625080328) (lf 1794187) (lf 1794187)) (node (lf 1957999) (lf 8191345245313766752282) (lf 1957999) (lf 1957999)) (lf 3326269))))) (node (node (node (node (node (lf 548871) (lf 3547567) (lf 548871) (lf 548871)) (node (lf 106113677910169) (lf 123155772080156) (lf 106113677910169) (lf 106113677910169)) (node (lf 6376005711) (lf 8191020976244990836744) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574767) (lf 8707908122574102265882) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269899) (lf 3408249) (lf 1269899) (lf 1269899)) (node (lf 129754184654988) (lf 138550948364346) (lf 129754184654988) (lf 129754184654988)) (node (lf 8255152219) (lf 78074720927756) (lf 8255152219) (lf 8255152219)) (node (lf 16712114357) (lf 130855172161606) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838725143) (lf 878300893853155356) (lf 5838725143) (lf 5838725143)) (node (lf 104465954029718) (lf 6641584557038233780252) (lf 104465954029718) (lf 104465954029718)) (node (lf 9371950412022486253726) (lf 8707556835206096961550) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358985967) (lf 140753058660456) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1946329101) (lf 1008911876090257472) (lf 1946329101) (lf 1946329101)) (node (lf 4362592289) (lf 1134999473396514856) (lf 4362592289) (lf 4362592289)) (node (lf 131407143297191) (lf 130851816718356) (lf 131407143297191) (lf 131407143297191)) (lf 3293449))) (node (node (node (lf 1597587) (lf 3293521) (lf 1597587) (lf 1597587)) (node (lf 160532187643908) (lf 11544100904) (lf 160532187643908) (lf 160532187643908)) (node (lf 16040845519) (lf 7674566185375712411656) (lf 16040845519) (lf 16040845519)) (node (lf 62129856946281) (lf 8117504229121800667168) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1216014783430770703) (lf 10201686040) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 105015240155279) (lf 16913072252) (lf 105015240155279) (lf 105015240155279)) (node (lf 1810525) (lf 8781343810401557757964) (lf 1810525) (lf 1810525)) (node (lf 1153058410180968632) (lf 129757136912476) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 88520954929301) (lf 107213927809064) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711688377) (lf 9371783744745506291740) (lf 16711688377) (lf 16711688377)) (node (lf 123710025212065) (lf 127552879132686) (lf 123710025212065) (lf 123710025212065)) (lf 70927023841393)) (node (node (lf 990879889489084556) (lf 1008922877850550356) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1153027620231119008) (lf 1117015864433901664) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66528037642281) (lf 8781641052375011262484) (lf 66528037642281) (lf 66528037642281)) (lf 3227925))) (node (node (node (lf 4764803079) (lf 3318163) (lf 4764803079) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 15436447846) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5839167571) (lf 127552476479496) (lf 5839167571) (lf 5839167571)) (node (lf 70926084153425) (lf 1441840) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10403094675) (lf 13087752250) (lf 10403094675) (lf 10403094675)) (node (lf 1369129474381430824) (lf 138553901154406) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1135028616763703452) (lf 122055186694156) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17114816747) (lf 120959567364166) (lf 17114816747) (lf 17114816747))) (node (node (lf 50031738707987) (lf 107214867365946) (lf 50031738707987) (lf 50031738707987)) (node (lf 8389091381) (lf 1035913683719208988) (lf 8389091381) (lf 8389091381)) (node (lf 15504023779) (lf 8707854072781503954958) (lf 15504023779) (lf 15504023779)) (lf 70926620958785)) (node (node (lf 105014166282395) (lf 1117019164512288870) (lf 105014166282395) (lf 105014166282395)) (node (lf 127008023044231) (lf 125357748256868) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925227) (lf 96767358402586) (lf 1925227) (lf 1925227)) (lf 3326241))) (node (node (node (lf 1188963496369373188) (lf 3342701) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 128105521160329) (lf 13423247412) (lf 128105521160329) (lf 128105521160329)) (node (lf 134155184283858) (lf 140746616209416) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056419) (lf 127555160834096) (lf 2056419) (lf 2056419))) (node (node (lf 86321931657349) (lf 1597552) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025301) (lf 7084360455804573614104) (lf 134702591025301) (lf 134702591025301)) (node (lf 123710025195735) (lf 5903624714399380570126) (lf 123710025195735) (lf 123710025195735)) (node (lf 139105067180253) (lf 130855843250256) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 18143888236565) (lf 878304193998700596) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341791) (lf 8265006128515753967656) (lf 4228341791) (lf 4228341791)) (node (lf 129757943210210) (lf 87970862596116) (lf 129757943210210) (lf 129757943210210)) (lf 1157564758855778496)) (node (node (lf 8191210140627843072142) (lf 102264782405656) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 745539) (lf 6493884492663606050824) (lf 745539) (lf 745539)) (node (lf 1639371844329750628) (lf 8560181047596826542106) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3211569)))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 1138821) (lf 1138821)) (node (lf 123705863938201) (lf 138548935098396) (lf 123705863938201) (lf 123705863938201)) (node (lf 7449731143) (lf 9445399573259522048008) (lf 7449731143) (lf 7449731143)) (node (lf 110620845065368920025317422) (lf 96767761055776) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 17985404941) (lf 3506553) (lf 17985404941) (lf 17985404941)) (node (lf 3288719375) (lf 117660629778496) (lf 3288719375) (lf 3288719375)) (node (lf 8255135771) (lf 81373255860236) (lf 8255135771) (lf 8255135771)) (node (lf 16443547861) (lf 122059750096976) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429659287) (lf 954870333855924252) (lf 14429659287) (lf 14429659287)) (node (lf 4362543145) (lf 756690506821730332) (lf 4362543145) (lf 4362543145)) (node (lf 53332690051105) (lf 96766553096206) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358887615) (lf 8707863122861712195676) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88521223397525) (lf 107215269527616) (lf 88521223397525) (lf 88521223397525)) (node (lf 8657575969) (lf 1135006073687605300) (lf 8657575969) (lf 8657575969)) (node (lf 1071984270166769830) (lf 8560181044298291658772) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3408215) (lf 872488965) (lf 872488965)) (node (lf 3154452519) (lf 105564391079976) (lf 3154452519) (lf 3154452519)) (node (lf 1712209) (lf 7305703361494888349704) (lf 1712209) (lf 1712209)) (node (lf 70926084202601) (lf 122056528871456) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 783713206178758790) (lf 10604339230) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131404458745999) (lf 138552693194836) (lf 131404458745999) (lf 131404458745999)) (node (lf 68725718556701) (lf 8117288045344570212364) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056315) (lf 129757271130206) (lf 2056315) (lf 2056315))) (node (node (lf 101715631349909) (lf 878307491728326696) (lf 101715631349909) (lf 101715631349909)) (node (lf 9150449853405299277976) (lf 9150539909450900865052) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345474257) (lf 8191246159524894654478) (lf 141302345474257) (lf 141302345474257)) (lf 70927023808609)) (node (node (lf 18144022454295) (lf 1026943873429831776) (lf 18144022454295) (lf 18144022454295)) (node (lf 1597507) (lf 139649520484464) (lf 1597507) (lf 1597507)) (node (lf 136904835915977) (lf 8781713109969049321492) (lf 136904835915977) (lf 136904835915977)) (lf 3490073))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (node (lf 3288670217) (lf 17047060606) (lf 3288670217) (lf 3288670217)) (node (lf 14430150867) (lf 108860778528776) (lf 14430150867) (lf 14430150867)) (node (lf 111225898279995991999184944) (lf 129754184122416) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 945840594210685075) (lf 14228217940) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 97318524526761) (lf 17046683760) (lf 97318524526761) (lf 97318524526761)) (node (lf 69825498701911) (lf 8191246158425383026700) (lf 69825498701911) (lf 69825498701911)) (node (lf 16846119099) (lf 130855172161606) (lf 16846119099) (lf 16846119099))) (node (node (lf 10404369013426366930962) (lf 125357413204068) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8389140509) (lf 9298275991627431346204) (lf 8389140509) (lf 8389140509)) (node (lf 15504007331) (lf 9445777878926756741134) (lf 15504007331) (lf 15504007331)) (lf 141304359002337)) (node (node (lf 105014166282383) (lf 139647305891952) (lf 105014166282383) (lf 105014166282383)) (node (lf 8486466157489704943750) (lf 136352864600176) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909419) (lf 8781442897289941483546) (lf 909419) (lf 909419)) (lf 3309861))) (node (node (node (lf 1188972293469052932) (lf 3309935) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1044936279962468488) (lf 12080513076) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1761367) (lf 9445723832432693313544) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8191345257408394657840) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 16913031292) (lf 117110136316053) (lf 117110136316053)) (node (lf 134152768102548) (lf 837753101091291160) (lf 134152768102548) (lf 134152768102548)) (node (lf 123710025162911) (lf 8117234003248553295886) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664527069) (lf 8781650092559614853200) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15944730714125) (lf 1116999922052169780) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575611) (lf 1026930677478359080) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 7674638249566820237332) (lf 1892455) (lf 1892455)) (lf 3227907)) (node (node (lf 35736342749213) (lf 125354526933016) (lf 35736342749213) (lf 35736342749213)) (node (lf 1695939) (lf 78074452492296) (lf 1695939) (lf 1695939)) (node (lf 139104127639781) (lf 8191291202118238208026) (lf 139104127639781) (lf 139104127639781)) (lf 3408183)))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 1138823) (lf 1138823)) (node (lf 1008894837821505688) (lf 116558836432926) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7449731087) (lf 7674539163777948139528) (lf 7449731087) (lf 7449731087)) (node (lf 140203773485231) (lf 120957017227296) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 85771370446980) (lf 3391869) (lf 85771370446980) (lf 85771370446980)) (node (lf 4228243471) (lf 12885819456) (lf 4228243471) (lf 4228243471)) (node (lf 16846135515) (lf 5903651734897633214476) (lf 16846135515) (lf 16846135515)) (node (lf 1693423836756607080) (lf 1802332) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 14429708439) (lf 1035935127148740636) (lf 14429708439) (lf 14429708439)) (node (lf 8120639529) (lf 900818891990007836) (lf 8120639529) (lf 8120639529)) (node (lf 70925010313297) (lf 8191147080333092323342) (lf 70925010313297) (lf 70925010313297)) (node (lf 140203773386943) (lf 8781713150650979549278) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 121506572230805) (lf 123158725681248) (lf 121506572230805) (lf 121506572230805)) (node (lf 141300197744817) (lf 1135012670757371968) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500755045) (lf 8191291198819703324692) (lf 66527500755045) (lf 66527500755045)) (lf 3162383))) (node (node (node (lf 106501) (lf 3178845) (lf 106501) (lf 106501)) (node (lf 11745435815) (lf 11275206696) (lf 11745435815) (lf 11745435815)) (node (lf 1513271053890756686) (lf 8191147077034557440008) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084202545) (lf 140748226822176) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7600842271574514024582) (lf 1409163) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071961176731410574) (lf 125359358771296) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 123709890977949) (lf 8781370831999322030092) (lf 123709890977949) (lf 123709890977949)) (node (lf 8523833435) (lf 130857453863016) (lf 8523833435) (lf 8523833435))) (node (node (lf 720660063086346376) (lf 1035935127954047016) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16778772667) (lf 1008892085954936860) (lf 16778772667) (lf 16778772667)) (node (lf 1153045214564942032) (lf 8191291195521168441358) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70927023611969)) (node (node (lf 18144022421519) (lf 1144037459110920259) (lf 18144022421519) (lf 18144022421519)) (node (lf 1728707) (lf 864793390553235514) (lf 1728707) (lf 1728707)) (node (lf 136904835899561) (lf 8117288053041151606810) (lf 136904835899561) (lf 136904835899561)) (lf 3244315))) (node (node (node (lf 10134610055) (lf 3408231) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128457) (lf 123156980039726) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430134419) (lf 9445624753240890982408) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 8117459201921619902512) (lf 958563) (lf 958563))) (node (node (lf 46731190542357) (lf 15033524320) (lf 46731190542357) (lf 46731190542357)) (node (lf 864788446912544936) (lf 6641530511643681980440) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 52232909938719) (lf 127552744914956) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889492573) (lf 9445723866517553774662) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 120407194837147) (lf 139651064365182) (lf 120407194837147) (lf 120407194837147)) (node (lf 1423205655862738972) (lf 810742501530304542) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 7315693667) (lf 84672327663636) (lf 7315693667) (lf 7315693667)) (lf 141304358772929)) (node (node (lf 105014032031887) (lf 1144050657881211000) (lf 105014032031887) (lf 105014032031887)) (node (lf 128107132035209) (lf 1035953266137808996) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846266603) (lf 120956614574106) (lf 16846266603) (lf 16846266603)) (lf 3162411))) (node (node (node (lf 110512261243017) (lf 3457393) (lf 110512261243017) (lf 110512261243017)) (node (lf 19999309870) (lf 105565599039546) (lf 19999309870) (lf 19999309870)) (node (lf 122060220809414) (lf 9445732839631948070920) (lf 122060220809414) (lf 122060220809414)) (node (lf 8121131061) (lf 8781650074967428808752) (lf 8121131061) (lf 8121131061))) (node (node (lf 7822122132367603810436) (lf 783709902542848024) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 319511) (lf 9371981900930087698456) (lf 319511) (lf 319511)) (node (lf 122610245099679) (lf 8781316789903305113614) (lf 122610245099679) (lf 122610245099679)) (node (lf 1139548161054703836) (lf 129757136912476) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 51129237069837) (lf 109963646165050) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325103) (lf 1144024267790204968) (lf 12819325103) (lf 12819325103)) (node (lf 13208364209916567371814) (lf 8560081965106489327636) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3326211)) (node (node (lf 53330676293657) (lf 86871887822876) (lf 53330676293657) (lf 53330676293657)) (node (lf 1794243) (lf 8190993954647226564616) (lf 1794243) (lf 1794243)) (node (lf 130307833233580) (lf 129752707727386) (lf 130307833233580) (lf 130307833233580)) (lf 3195197)))) (node (node (node (node (lf 1204363) (lf 3178833) (lf 1204363) (lf 1204363)) (node (lf 1008911880453062808) (lf 10604118046) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 14027448463) (lf 8559982879317617229832) (lf 14027448463) (lf 14027448463)) (node (lf 1144045712696983726) (lf 130852622024736) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 61027123585039) (lf 15034024032) (lf 61027123585039) (lf 61027123585039)) (node (lf 14967070875) (lf 8117261023746805940236) (lf 14967070875) (lf 14967070875)) (node (lf 141303956283625) (lf 1949806) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18143619768329) (lf 1135014318951071772) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622745) (lf 8412553052910864777244) (lf 12416622745) (lf 12416622745)) (node (lf 12987084341976450695200) (lf 114358739402766) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153061708313116862) (lf 9445804950002544263272) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 121506840682637) (lf 136352864755832) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197695649) (lf 136352865026168) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500754985) (lf 129752305074196) (lf 66527500754985) (lf 66527500754985)) (lf 3326223))) (node (node (node (lf 10000375941) (lf 3342685) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 12081004596) (lf 15503515811) (lf 15503515811)) (node (lf 123159329751240) (lf 114358336749576) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129722695729) (lf 8781650066171335786528) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5570207763) (lf 13087653934) (lf 5570207763) (lf 5570207763)) (node (lf 35737416622121) (lf 139653010145376) (lf 35737416622121) (lf 35737416622121)) (node (lf 139103053717661) (lf 108861046964236) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114833147) (lf 140753461313646) (lf 17114833147) (lf 17114833147))) (node (node (lf 828750302635262088) (lf 1144021519011135528) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4362559541) (lf 1026906484464451612) (lf 4362559541) (lf 4362559541)) (node (lf 1153045214564843680) (lf 129751902421006) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 70926889525345)) (node (node (lf 52228882915343) (lf 1117018065000661092) (lf 52228882915343) (lf 52228882915343)) (node (lf 12027664488512300269574) (lf 9150620994035402981440) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117020816129425576) (lf 9445453626350655242266) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3440927))) (node (node (node (lf 13356032135) (lf 3195245) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 138550143057966) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132995624981) (lf 122054918258696) (lf 51132995624981) (lf 51132995624981)) (node (lf 1666398940121808978) (lf 8560226095687728234544) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 86321931657363) (lf 15436177510) (lf 86321931657363) (lf 86321931657363)) (node (lf 105564995944616) (lf 1026915283241828376) (lf 105564995944616) (lf 105564995944616)) (node (lf 105784551419033653416149022) (lf 8191345237617185357836) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8389501021) (lf 9445732873716808532038) (lf 8389501021) (lf 8389501021))) (node (node (lf 8043618172539944263818) (lf 1026927929101942830) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362592303) (lf 8264952085320225423400) (lf 4362592303) (lf 4362592303)) (node (lf 130307766132963) (lf 8559982885914686996500) (lf 130307766132963) (lf 130307766132963)) (lf 141303956119745)) (node (node (lf 7010483411371519295630) (lf 92369177608216) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 127556839325832) (lf 1117019159479058534) (lf 127556839325832) (lf 127556839325832)) (node (lf 1941613) (lf 130852219371546) (lf 1941613) (lf 1941613)) (lf 3309867))) (node (node (node (lf 900812294652502150) (lf 3506547) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130304007577741) (lf 125356808634426) (lf 130304007577741) (lf 130304007577741)) (node (lf 999917328870719638) (lf 5682236762817187397644) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7852564533) (lf 120959567364166) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230220957885309060) (lf 756690503801831452) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515671) (lf 8264852999531353325596) (lf 1515671) (lf 1515671)) (node (lf 8265145767599913156766) (lf 84671925010446) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 69826438225983) (lf 129757271130206) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 51129505521685) (lf 1116999922454822970) (lf 51129505521685) (lf 51129505521685)) (node (lf 17114325167) (lf 9150611973642008690728) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777095) (lf 120956211920916) (lf 131407277777095) (lf 131407277777095)) (lf 3178761)) (node (node (lf 10625756967207516209176) (lf 102265050841116) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1925259) (lf 81372987424776) (lf 1925259) (lf 1925259)) (node (lf 62129856929895) (lf 8560280126788628873242) (lf 62129856929895) (lf 62129856929895)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p31210 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10fa295c52b088542160cf9084a08b14b482247178e2e140a84fc70d0c4542763628336a1370ee433650998076025a84bc7e70fb322543ec8276a12b0a3c16550938fce1fde44a87f6a1230c941d1508f8a1a12ca838c3e520e142361f19000a11714d42215089825a01ea843c53108854216141809aa107013c7d550818d9a0cda83fc52908851fe643687f88f2b1ffc3ca507d8a3a10e2383c7070c4541ee43687c48faf1f5c44987e4a0f3225441c50778322282a83ac08520be00340585073851a188a838c33304f141be249870d0a4a140a836c68b0de1418e0419062a0d706142595069810e419e06386f8a0cb02148315051805e4142831c04f01614186063849f02b9417e042905d833e025a82dc02f0119416612790578872415616690538fd2209a828c3e52085413e2bf8620a09b1a84336504b805e01a2824c169206602f47ff47b990da1ee2823c5191c29411638685029f4b09447d25043a0760232820c6df031a17a47a1808ea07f17a4282883ca07b0e641cf8306a0773d0c2f450399de614647175037881634ea3f4c8470fd140d60e884fe813b007c008809ca06700d40bd808aa06301f403d8329027140be0e581cf060d40b61188f2290cb146421c4505908e2192280c50507e21402815c3f307f613fa814c11308f11fb61bd87eca04f1ac439386070e014096074831f05d9408e0439014852b0a542b3502180ce1e5e3cb88930efd407e0438085203b0bfc17d81e89fcb3f94474501b8a4e131240ec81d07d940660468433202f1e543ff8828a02b0de419a5013811a1e3c034878391061e0a808c281116d402615882430c393f9e1fe83f50a06402427e489d9fce2272807c89510bd40361c78e6ca0170cb47b65009810e02141b9811703bd27561b983a2939f1c9439c89ce9393275439389c8a00f0bfc17d81de913f227c44e5005891606fc0a5500384220ea2800c0bd02953ffe0a58f4b0f153ff62dd846c9ff72034441879a9ff32104449881e9fef22bc0f888a699630df415841ef915607bc4574c81810e02140418cb1192e06fc6404ff5810e3f127f9c23b0b193fb61b88fec9fe3157c3364fef86563f3a7f6c23705a60ac215dc23705753fae33486f29fd30dfc310482d8cea3cec34e8fe710593cc60c58c9e99cf0dec7984ce58d7e1c620f7c1ef11913256043808319ce339464a81691ab933960438085037606d4672482b913220aa6b5c087010608440d14d5386361a341764ce7810e02146738d6b037e354a7f3c89f11093f7e18b8fde9fcb23b439e88c88fab21e43ea4f31810e3cc2401c8031113222c4444fe38d121bca3bcc779111d3f560438fd49fc31afc3784fdf84b21a747eec7d510f222320f2c31b05d907860f0830303c93f6e0b98c969fb31e347ebc8950f8513ee1c084fa900b1a34379477b8ef620127eac36f066913ee0438085022e13ea7e9c6831fa20bf43534fd18a8e16323f6c6cb0e391df63be87ed05f11f4e401888b0fa5215644f88549ebf049417c8f5f0f593f3e34086a690ef21e443b4fcd8306354a6b4c6bf0de51ebe0bb81691ad11de63bc87ae89f713ec0f44fcb913e20b215bc6bf0e350ad615a8301056d3f260ce821e8f5321b43d44fc7889e11aa37cc49902b91bd637c86610de93f16362833a97c71a0c7d748018d121bdc33385648adb1a2c37b456786be0e4c17c8f5f10010eb611f854f0b1504fe2b386630ad904de09f82ff026d0ea61d682fb07512f8617d830104dd2f065e08be10e562f8a7e1c7571f830dd438e4fbf827a04ec7dec19b1f7503ae0758fbb810600fc04b4fb9873a0e5c1834fb786020e927dac03f0342025a3f1c3270d590a8615082f90fc6222c3f843cd876a0f32236c32b0d5911a6234866508d93ece330866908cd3ec6087813c84e708ec2c7426d84da0bf41394faf86561aaa7d6c32d0d553eae04280b29f53151c2c54fa78d061a927d2c037011a3e8e1648fa18f1a22543f34f9f810a02c4059807d00f6045c1be83291e69026604180989f3b224c3eb4f9b8242368a7ccc31b074d3e5e0c686df1f2b023c7c9c4b31f231e4441dc86d10753e3e0d88f8d809a104405147df8066095403447758eea1f7a7c5c5d308013e2619182688f9f211c3e74f87893619b27c2c41d083e0aea7c1c6ef0cd93e062e985f69eff3d1c13b4f7d912a1f627bdc04d1ef30a4c0524f479e8e1f627bbc41f08813dd624f84008ee300dc3b84f73849e3dc602380689edf173c14882769edb1a043544f6b8036004c7b4c26500f93d9e194826a9ecb11c432f882f0f97226443d477184521f2c3b8878f0119202644988089ec71f2444a87809ec317342f34f5f913e1fb27aec12103f53d6e3eb88930f153d6602680a49eaf10742204f3987021afc79c4f55814a3d4e1f282769ea31e2c7a7c8930f2d3d3609583069e97224c3d94f498f6a3d1e44a87989e8b0a6c13b4f4390ca211c3c94f4191061f2a79fc41f01653cf62ac85e6909b213c4264f3b888e11c279cc4f30e9e1c7206fc0df01ce00aa79bc4270c493cd611d83069e670dec798c6cb06713cbe21580b697bf0c94106813886c30d840fa83928c3318645c2c2430b212e0e5c28bdf0b462e0a5c2c5950b322e12796c595179d3cae11d858a9e53043c23c4f2784c609741834f2580ba0f3a791c5430aed) (ReplayFast.packedGroup 6 0x46967a79186a3471dd43d551a18856418a7d1cfa30121467e307886b233b3df47b7519b809e08040e781cb2333272403c51978dd219b28cac6ed0be9464e3c6808ea3231dac8c7c78b012146363b4876723171afc390518986f61b2c3904ff18ac23fc28c3c28f1eb13d4e7a9909ea30b105c14d909ea3070fcc2fb5181812245fe7ad8276a2fb02c402b8306a2f7113c23c513f882e44fa1f6c7b907d93d360998f4ca2f311d408d51778f2a022a8bac76f0f6e05228b9c68b0de545c6404877e88a7114c067516f80aa01ea8b6c87d0e1a44f28b5c77504ed13f638684fca2d302f40b9814aa2cf0c1c8b2c111022a00aa8b1cf4f014545863dc879d0145457e0e3816122bb0cdc84e866922b719848acc46b098d02a67bf80a8a2af006403d51558afe0f227bac4271ee9454e36b86430bd145462e6828f04ed1dde2e687771039453e07e80f7229b1a448a5c31f05d545262159074a28f00340585145a28209da8a1d0f500f145063f0881ca27f01147bc513d87f6187289dc7210ec544e62d18068a26f063c88c513584ca0b72899c2a7066d44c6244814ca25f062401a8090a25b17a4895c3eb096544a624f887ca24f04ac4e451219e961224890814aa24b0be445051239e9612240a7912180121e8a88fc489215944762b883c0a23721bc4075119818e057288bc02f0115433e09690cea22b0aac7d551139e4e0b72888c1cd060d413e211904e912f122c44b510f808a028a886c127025e0c1a878c423079516062c085bea19b0aac852c42b0169427e02280a4a0df109402d80b6a0cf160412350458a063ffe365837b066d3e7e1498f589e5b06fc8028ec5800a028a6fec5c9052618424e7c57f0799272612d8261060d2296212805b016122660278f9e912f00d47ff4895880a43c2449c4050869222e20e908a910710ac8664881884e41fa383c5db0e0d21fe213909e90fb109c8224717884e1c5a43dc9cf13911ebe0b787ae877b0ec41de43c187620f0243cc5971e590efe1d883be90d3063c8334807900e3b12427c4291bf9201e20290a48fff109c83740c3900e030a3d8c8070f610be644582f88eef1ffc3bb47fd8ffe1ff23f0c7ff0fc11f463ff87d08f7b1ffc3de479f8ffe1e7a3f8c8950fe1002e44a800a8f9322543e44491909e1242429c87910a5211e44c887a8edb22643b648419132225a41ac84711491fee42387fa8edf220c3b7480d910620323d1c8930f451dae449876a9037224c43448199126210232fc8810cbd205e43f865e902b21f432f4491906a12421f6c81907d9204e40b83ec8fe320541f647ef90360fb23d1c81307d90be63f882f88f431fbc17c40c38f46030a3b6c7a10185002e3b6800a8eef1ddc00547738ee6002a3b7c76f00151dae3b5800aa217064404b4f5988223d62813c36d204d40a622b90289fa716a47e946f9810e1be20afc08702bd056e043815a82c3021c0b04163810e058a1e7c3b5079d0f261da83c8815f02140574f2f810a3cba05bc085016d3c961da8f2482bb021c0ae445b876e116a04dc08301350256041809487970ed41e545538772154a058c08501613cfe0428f3e812f020c04b40b3885602ca7dac41f20c92f8e2db8be290db020c7da484590da21127ffc16f017a3ffc048510988461002871c49721c543f609690d104c2096c81790fd0429419e0429066a20f0fc42615105810a071437c821b0032032c1ca839b015e440e151830690df211c43751018dfa184281ac4290926149c81a50ff8556188287ed02f010a0e54169830700ae02ba87dc5590bd943e63c0879900ce028c08e81ad042d43d602890f4a1ef0e5415482dca1eb014c183505d8106417284cc083033e4262879c559154143c601790f08f131ffc3c450f1886a43be410878d01150206132807f80fe003404050ed8a5e110a875c3e321d31b7c25950e7808e412a3e5c2f90cbe1f2c3f7507187c641c2059c08500b20ab405950e5863a03d2871c4950cd93b16762840d081e3bba870c267060d3f5e13c87f38eea1eea3e2c2f9100e1fca3dac8950f691e160ff806d0f0a1f1241ccfd71071437e2e285c30a8e164286ec7c303fd1a7e34f8768a1b70f6c2e04b9386662e4a6fec085093e07646fe50d98f021e3644a878ca1730edc2005061810e41826fed0b902b9337e6fe8cdf02f232826fec175031a37f2833c1c520cd435e364871ca1ab1b7c2f450d3805e095c0468fa10599434602790cf807a01e2866c70f055e188a865d09d09890ce61bc8338992f325c0c0816b030a327a64bd0cb031a05e464b50cb995e05d46db50c98db63bda863c6df153543161418098a187146c25950c187160b2a42cc88b10b11fae3ff87eaa17f1d9437b86810ecd21ee43d865e8feb0ccc1f187f4a17b00fc0ca80c701f942ee1998c16a173006405850b7851a06b405a47f586aa05347a587f48f0b21b43c250b5803a1002859d0791041217e42f889510411e963c0806f912a1e92036c06f000201b2858c303074542be3c8907b03fd1e9e44187a6a15b02f40a7484b9112212a418c88b106142ae11b82b2a10b020c84247b38f66224c3e0501b8926406a854c8290f8f1ffc3e345d98bb6176433640b5810a02d2853c38b03f941c683883330fba1ee40a64ec5a14a3b142098ec2a14b10242038edca14702f406e50a18a62)) (q (ReplayFast.packedGroup 6 0x2dcc2d08b6ea697192c4495349883a10f29a3c5c908121e8a9a2c645086d458e02291630f15138e0d6846f09c54d0e0d684fea6833b140a5533f8906101c3f8533d809a0f0299dc37d056542360b3908c9ecf01ec03e82371ecd4ce601d922ea66f1bf427053358022025a999c32904dd40ee81d8090a663064c37c43bf809a0efa997cf4d233145a62449168a65b10ac832532b87a610fa3dec7bd107d4ca6097839b043d4c9e096803d072a0e6c8e790f5018a4662992c1c501614c8e0e28fb4a643405c21b515fa2be057298fc5cd04f54c7602383bea63701ec03e810b13911f4e18787d2a633092482553178856420a98ac71f0e320bec33086a8a62716ec7d753118ce61a5a987c2430b153f0e35f84ed1f854c3624f815ea61700ac11e83068fa709643e98392a6131b043618400a60f0db438053058b2e3c8a981c2af2603073c05a4279852209e297fc4830fdd4bf61ea8055139d4bee0cf84c2a5f31d9c3b286811f5d3d0e01b85591e854bde33b869ca5eb08441d352f380b610947d552f18d621c02977c6610cca13b423c83030e39409634690249ff33fe426e52ed8c8a224a975c40b086a4a6c05252e98ba617e2973c6bf0e39423e241908ea5cb124c2138400a5c700dc04652e18002022a96fc4090c6210d2409c3b110254b7694d8f589e6f1c3479b52db808e4b66230863125af4a1444952d5830643bc94952d387021c82968c5170c6a10c28e8c45b23a14b3e2e386d30bf14b360cc809a9063216441885770cba11c2965c5d30be948ce9199118a593074410e510583264412963c3fb0bed4b1602b8fb8a587149427e52c181721be295fc03f034202528f6c03123d94af624f92bb832a446295cd2b7202e4a4a95bc02f256b060c04552b38f1210ca958c19f23cd4abe19892ad8932058227ec42709f94aae8b1877ea553063c0e49118a3a317ec2fb86c123a1472e24f91caa54f10a40e880b0a54b1bb429984c525470fec2fa52a18cd6177294fc1b1253b102c94c8432a5371e7c4145299903e3d3c8875297817a12243bb52958362028a949c51908654a4631e85cd0ab2179c114928f8fa2219a946c63d2519204e23085c910254a3601991f111261e263c48828a5171db43d0528984aa1dc28d6c047005e46b2943c6ed098149fe3c0877f0f9220241148595078147563c9878b0f9e20241e0859d0b2a08a2873c405005e49fc8ea90e6a50b203441151bd8ba60aac21580b3237a17da873c0470f02202c8735283885213fa873c3c10b3a439a940c505104e10d27a1c5e71e86023293fc02f24fb224c93dd017011949e60e890cca4ef0b2405392759e9e1f92939c525098949c618f8138a4df3d3c7c6526d893e079a935c5d30c4549a6435860ea0c3076483052678d220baa932d21f059e042c868526387da053a930cf630451497e2e69144a4bb0d94150525b84920b628e1c40f2385496688181db83b602c292bc5470cd949563e28890a4a717343d14813901a204a928c50f03f9493e2e687f0a49b174c925c70d0c394926831837d2105491e21481dd20c5491626f846f0795490e14980a6a483173413b523f82c247cc0ae4899884a01541e6889907953de620b8f78a47b066404b523b861a1a6291cc29b1eb148de18282b2a423484437c46cb817a482a1bdc6cb06f61c6a91ac38505b948ce1bc8160a46310a40ec9062a45f09fc04c51ff8376143c8ff522d808e00c4230917123d948ae3cf883ea4530a6c7a28f471eb14236018804523da1e043bf87b51e9e4232913c0b906620582912c23f0a9e088a90fc04f2206272490f522383aa075c4e49221860e487e09890d0a1c3045c23e425f84be438290ec4130f45440e05891031f55486e1bb833688c7118c8e9521983b60774183510386fa440a22bc45708f5485e1468faaa42b065c909c0c702c148460eb9081880242040b0520f89261302906c2fb03c5482e0da848b029546b60bd91ad23d948262e78276a23b10ac058482b80ae01641834461881e4472223c44708e21184415882e9e771f1441984711e76121425852078f6607ea902c489036245840a55203826243d2900cf47014d47a61da91e8a3ff47e40fd91fda0f61e728fdc05f060d47e620a91f8a11b06c484680a2a3f306ec05151f7809a10440d881691ea3028c7a8808aa3eb174c7bac0871ee947ce1bc909ca3e309547b851ef808a019a8f6c12100cd273e21189ce9eab0a3c7aa51eb8076025a069c22701a61dba8f4c5d32211479e13f809aa3cb1ea43c851bb8d0e46ea8f1d1d71eb1478620a81bf014d477e07a869301ed0ce63628338a3bb07442149064a3b714cc26251d9863a0baa88ac42b22290ef620785710779475e3cc91d58f1a02328e9c5d723a3175433651cf81ea03dc34982eaa39b1a4417851cb839205728e4c0bd02de40128e3c3c1051a15bc3104f458b9e3d127c1c401098a175c7c151c5a1c619b42eb8400a387173c3f851c18b1646fe3358478a37b3f44310504f8ba6413a8d4c415235146ee19086a8a357093c8d590e681ff0f047fd8f5881f303fc00880f8a373416c86c904aa36f128433651b5a19a0aac05981cf039640bc793839b05b946ce2fa90b98dde1b9c87190b90cd946c60e29136a35f0ddc84e500182de40028d6d0d9011546ae86c905aa35306fc05151a78f16) (ReplayFast.packedGroup 6 0x3d12464c37f25cd1c0e35c8702917b06ec6f9480390060e4a45bc6b909a61c0a455c3d1139d1176343845c8093012402582f8914f0dcc1d3487b8f163d3c3c987751ea51aae13d85cf1e111a7619082ec88bb0c84355444786421a1c17542958822471a077c0ef0666230c7ea8ff511920a5447641f783ee021c19988c3066a0cec17d866105d50c4614682dc83ef021c0428cff283603bc010800f002e007c45388ab0d3a111c464829511da1a3425e941303ee36d40ce82f0852b229c18880870686230c6739023066a0ddc4788ff7115e22f43958103051e0a52223c69d283622ac170838503ca233c04787930f221fec83d844706b1079634980f303c9111e369831b070a129c45580ef114e02140438cff07fa117433d84c10a1235ac10880d11b6a07f408181bb1be6111c29288d31bf613b443d86870d511a76043941b115622dc17080830042003c00b801f035237c40d380f3119e023c3c987fb0d3a0e1410883590952504a34ed41b1156021c04181a901e6233c0d38df111921a7447684a90db60d0c46b8dfb118608142968ce7066a0cec4578df311e20c0c33484db08f2234a34ec0ef114e232418887930eea506c4558087010606a407988cf010a33fc007801728460c741908079116623a414482811832095433a869d0bbe3d1415e888d11c621dc3a2864ea85305d40c68df0a84f509c6da81771c59509e0b481831be150960ba81811b69506e0ba941aa83f507c0b4816f1acd507e6ac817b1b6903bea12941f0106021c64e93f701d203bc1fe833302f2230c6698ff5098d50969fb80e9283622ac0bb8e9727ee03a4077831f07fa131ca11c68d05d5508642f85e8a83f4fdc07488aa9a1b507c68681b51a75507e0df81b11c5d507610784c0a837021c6ea5419806e022aa0bc509086d0bbe18f82ee9007200c34d5415876a0edc9bc541391b6235c0155411859a3e84047540f9ff611829e9d3d309bd50363cf8848a817122419993c70fe609e2a04c183011d4b7696e8892a80f0b2418782caa80b063404753ff832a3eea89fd13f05264ffa9b5c41526d5500e1479401a7724ffe93a82c88bb319b42ec83b925c94ff614782c8a7f7146421b538f89120ccc9c753f983ae031c8404f5d82fe3d7213cc5cf04f14f3e02393cf112541d621481d120e94fde18f82e8a7eb183c9ec82768c27016c413861310de0fac30653f380aa01f29f8c04d08c14fbe02791eb040202ba891c3330b9e448a9f6c0bd00de1ed43fb80dd029207c41a953eba16612ca9f4c6690cc211aa9f3c3f900554f967428ebb27c70aac97953e1809206dc05152aba556019a10cc1ad023a08629efd33f1d5d4f76063913709421be48ef846701ed006e00d83ad079947c601991f0a7b7103c1e053d98fc221c29ebc41907a64f5602a83cca7a721243cf80a2a7a3102c0228435279f1e2403453cd809e3cfa8b8c03b01313dc60238f7122e211821f4c04f04c2096c81780ae87cf0f9c00483e9278e0ccc9e5c7bb27931dd413d53c7866605e40a753c5833247aa9e1c0cb038605729e0c31d05d14efe0c290a6a77b016c4e753bb818a04a407d53b9851e02929dbc42901614ed6990912e8c271094413881f10de206427084dd035a11bc05b83cf051a15bc30953b3840a22929d8c50b275f101c21b53ad8812101c75853ab87c210641ef53a98dbe172481d436786ce1f129d3c1bb17214e960dc910ea74710ac02d858507994e86204862b086d4e7e3258438877f10441df539d87a210f42769154a737102421a53998ba64b9486b8400a72f228438151c7809a3d3c40491c701494e562e683330fde1dd498f539387160b329c8c48902da052a874c1850a1e120c874538f9e963e740a690b704e94e3621b934390be179a922c48310323d3c28791f90376010c92243bf90123d3c02683bf014611bc9a143c1808e0f0221fc523087d4e2e08b8478a06301ec1e5810f20614e262599177107d116e066845aa70f14a421e538583a222929c1c4930a4a4a1a92ed25d04f54e06186869aa3f701748fd537f9e5a1e2a959c8910d3944263238438976b4acc0334b15866637da573c82508652b661b981e305fe0e9a06acb1515b2035c06a8bb495b32b9c56c4af1876a442256bc2e515ad2b9e57380db15e14df602d8425079545562119154a6f70c941d35379821e11ea9bbc30305f604f29bac40926e718e421a53719f3a09d29b7c51308652ca620883be962b2b6458a80d916514db62058432a6d706fc8874b9f833e026a5cec6750d352e6627983810e3d2e5e69485591a4d2e5618c810305f12e4602292ab00d12e3e5ce8b990b422e7a5c6c0bd006a4d740a7469f8dd61a7a5c5cb8b172e2e3c19f8b9497172e2c5c8834717192e2e1a1834d17154da6268844685df03bc1774109821a0424015536788160292810c40b008a40840524f2d9e963d3c20a8f2ca6cb1e344108434a6c73d043db53618abe438a9afc3fb07e215ec310535d8f721e4404842ef8d260bba9adc11100554d66375868f0991028602280a08acf0afc1178566a6af102c05353558c962c3a9a9c5851e492b8e205843495c32b8c57085e315bd48ee33b923aa6a3222443a534f80664d360228068a00b01741e64bc99e9240125e3c5ab1fa12dbe5b78bc9178e16945e74bc98b46169c5e44b6f96e2))) (q (q (ReplayFast.packedGroup 6 0x9aaa99c371074954c61b882b2a14705ac09082e5214554be0d69068a953113c79480f48f6705aca5487b32a01484e7b787d7242554b60908d92aa57172420787a2902f0dd438f44918922205aa94c8230865549e92788208dd70a3430f45d98dca1bac2ec538f82f24e3aa92c5191cc5548e2e69438aa431b3419d551f866651caa8ec587079d546e0b594a9866652a2a8cc6df1c59545e06381e29f6340a407e80f7063e3ec2a8ac2e5044d06f60de84e0aa2711bc26f55118b9a17a2939c49324e5543e2e485e8a25b1b7c0c2912ca4270a4416546a18d4216fa816c1952425135e26b87f090af211c42b902caa1b12249a35237860648daa85c29114b53f5e7eb8148aa13000c9c85507807643125e5c273179552be2e694aeaa0b042c18355038252031408d5501836a53e2a6cc82710de5362a7fc489272953f62899038a9f70ddc15954d98b9e5362a7cc16b214d53de0ee82af20dd526e21481d92936058aa7ad029005553ce14692f2a9e3173411494efa51e17aa3fec7fd10cd53b6a1c883721d153ae24493fb268e207aa74d3fb2242207a065c0cb02c5539e0cc94e58932131aa71c17d03fd53860b5833304f21fcca5444df836a122c26f54df89160fb4365503fa1d21b7c81f54dda01e1f9aa6dc0c7032a03daa45c49f29154cee452933b25e5467e2e78291233d5366148860ea9af065492a4839830a143c8748839214d53560c081fca7f312649fc521589324852a69c51b29a30e3c0fe4fcd809e016c1ef4db7854e02d41b982da8f5f1ebc7e6817b031236da7e6c7af1f9a356aa67cb8507a2162aa66c161019a474aa65c1ab2916069a0edc05703b5532600c8162a98f0ed41ee88cca98b0fec2fc54c380b2440aa60c05b114a072c881515b80b60f3a434c1c510d212640c986f902be006406694bf066e42748ad54bf854e073c05754bd9e9a01fa63bc50b0a2e31daa5dc39b04c60b7aa5cc12d21a1520e93d84349c83142c28b8e4080eb01d497982a7084a51ec90f4075a5e60a9c4528425009e0984a418075079a0f2c08b8f34a907098413292f3054e0a8c4528425076a4e040278899290a0f3c1d69482a96f013c01e94b587b201f2a59c40f263952c620394af89161e8a90ec4830b9e4872a56c04708c152ae24484831bdd4966214804f24b152a624581b50299529e25983e308653c46289851d1e21528ea518622a94b09d41608226a9471bec27054a18852527e0ec80b0a93b064c0e286f92937006405851b7894646daa4cc04f21114ebe28993aea92f1e34a4ac8212761524e289840726414fe60429069032e4fe2a48c7e11051523e990808aa6cb02342049364a91b10a40e880b4a917031c0b154898cc2199c2b4517da05e45f2a43ca6d0c0629d2a42c117060d2c6e16c82db064609ba588cb1b1632181c588510188264402a41c04f010a272403a935aa9031a242b4547f883e51f61eb8440a8f704a486854798dfa2b3a9eed439103d4e760c793dca24705e4891456788324e72187c30f0acd464601b9190a40b05b490248cf8536233a9d3c415274d4f1e2029292971b05bc5c652ff880e4bfa968c40925a145b6213916c9bfb18b46fe4f6987ae3da297ac489278d3fd639c8ff4a2f30c6c97a405d80ba45e2a3bc3d71ed518961b986249fcf16547f353bb807a4eea99ec41126791c0e1b48702a70f1064995535388364e1a981c42326a54bde18692f6a25310ac981511f839244a20b9c173223d40b62cc902ca8eb0fcc2fc54738b9e09eaa38cad3153a1cf456a546f8ed61dfc034546d876a1002a35c49915e151961e89464a8d3042c0f3452b883614aaa33c49903261312a32c4190881518e1c882caa8c31064a2fc3d308813fa67f4861ca8bb151c2d68f2aa8b7145c21b5069832e41a28d1d1a301b947968f280dca81f10141e05127a81e01ec893807ca81f014c0288f4d139201fa865c5232195422601e90889ef70134208940f1ef5170635486630d0616442e05459865a1aa296ec64b25b9515e20c83caa06300ec02a841907a640c2a2ac4210801514e4108f7d22a151460ae83f10161513e7a087daa1f3011487c544d81c200aaa25c4b50801512679382dea88f101c2858432a6df101c9b75445808a47e2a21c48309655106200909b876e426aa1fc1990932020c20f80972423004400a92108d97059c3654ae981b62ba2830c19520c14d0e9a18892a52300cc948543d881218ac21a543b851a496aa1cc3b1090610343d15133894602d48999254a86f13cc38e529184aa4a42954c49f255150d612a803327a14a662059299252550ce127804500663d5403453d383761054287848327a550c62059292a85f10540514f558efe3d3c3c08f7d1ea950b620d8442a857120c90e541b8c7a224a9c0c04f22291896103937a8c3f18941f9861ea4c70ccc2e79262a52f025c20f9146a4ab031c0ad461b8c2e186c2004fe78466181479143f587fa0fd47f382070a05480633985a5062e1a6245bc369116d458e081925483d3045c0f45023820a04927fbcf5b24813fd633885a70d313f5618d94229ea71d6c1938f6c9be703a409c4d6b81d2068a643c677270123c634086a491db0dfc38f48e986ee188a471c6811ad1235e8b1911683ef00e494b40ef8106021c0fb8c9d010a03bc64348d39082221a467c4172402) (ReplayFast.packedGroup 6 0x21bc40483bd0b9e470c26a860ca3470a34afb8f7d0b9e49a2819ce8b015a013c8d18fab085240cc31892851af23844a498e80a067013c05781ad1f5610a46c18e1b1d5a05ec8198513112e1e446ed907b03ae07540fe89c92469468e14691a3250a35e4aee8e10a50b18c494253f58b9e4fd2a49d49320654a1620494830002224c9428460a34733246c195dd1c352c6659f8b0f044a2c624a7c943044a253a056c04f04ca02b401d8079234652fc9f7cf4d05464fba8d1c0ad2672468c74e40dd807205f406e51a384ca013c056803b00f20474a6f84292942420c1468e151afa375401c920902fa0b9405e91a2a9bf013c01d8f691d163a646be862b0b92099401d93f32bf24f1473e840907623854a6f8dd481bb0b9406e55f99c2a40fc74b55e1912e3752aecd5d91bb14e6eaec8dd4815b02b4661502f8ffa5622056d5f92c164d940564b11a75e3a62056d39b1d3a4774132902f015a2c4464d8c8f198e122c0b8957186664f2e2e793cb215940be02794bf1e9a0a8caf04b11ac162c4414696091af92c4613282dd07360ba402794bf23ba09949c08fab015e578416e913507e640bc0e2808100f2080c38f8013048e16ac2fa86d3162255c46ab4b11830e0b94588539ba7363a72b06c2e5045558262e7818723014e6e661939b2bf351fc745539b9c2a1024027960b011a1e3441092932c124e6ca508ea12bf23a5ab05c0370072323a93dd27b2c134dbc74c560790be559ab02d3cd1f6a107c8b882a724c90fa601d83e9059e0262b01c7f30291580621481da815b013c0e280af015a0202a40c3b907f217e4a4085f6abff147421855fd8c5e4402afdc7b510861382afcc6ed034649caafbc28d241132ce0b58cb2abeb013c15380af06e60b72af9c41f210d573e2fc85fb0baa15a2a20c6e70dde17c4a2053e9ab9e4fa488355f18c8e55ea7f5c6651fd557660b795d8abc3013c057820705b902b61518265009e01e400883d5297e47740e280b107e20fcc05695e1213a19a433085f90bea11dc17882d10b6a046caf7c32f060d44ee351832f05e21984346913aabdb0e84299821e9ab705d40c68d5aabd71bf455f5221a8f64882af4c6ed28e9579e93394230bf502b61f880ad02c55796437860cabc7042c0f15537aa6e0714058821d07e214dcaf081630cc21b148c48faf0ec5578619b8162abbf19ac2c54129825201eaaeecf5b2065576e0bd95d981223d6e7ad92089e23146478855d78a363baaaeac6f12ba7198c2ee55d1a6420232ae7c3f1220e41b426255cd8932068aae5c16303515726294942c9403282c50087351421571e34784670cd615a2ae2c14d2b870fac13d4dbb82ea06046dd55c1808a47b2adfc38f06a949b69368160a7230bf409d4ec583623b149c8545780aa0f4ca2b55bd860a0bf409c55bb85ca2c5aadcc4050865018e113800500c60372844c05507a64222a36d3ab28da0f7a7afd00b1ea6087a63bc315008a3d7a637c6810de531a663b8c690a2231baadbc3e504f556d63e48226ab674eac22254a78a2e1b6ca5355b18db6423aad7c523285956b61fd84c6ab570dbc16e45c1888a14bc7ab85c121bd3d7e12580a50146040c1b58f5ea557105495551d1a58e47421e5c3d507954e6e31a939aa66f105c24581bf266d56a60dd8f8ca40700f403e920300fd569e19681388dd715bc37555a5860e566c16e95a386ea188aad0c28905b1471e2088427238d567e22385beab370a94acd54b780ea52daacec1ad1f19566e1548306ab333d64302933cab2f3c9c16c559584aa08a2ac9c3df088156467b686a90d0a131aaaac3d1083255528f9d069242a47ccaa9558f811a1e34410878b1e9e102cab7910f03e64db2ac6c8090f15562e199931eab131b641c78358ab0f190483e5135874244d2ac2c5dd0801560e8c692f91f5e19843905581894a1002abfd21d031a463aabec6d92a1d55ee2888430aaf31b5ca875577a3f611d41e755758a6213122f2c5c90c4e1792955c045255555ce20e9086a75318a49d4557182ea02443c987fb2abe0ccc146923506a9543e314950eaadf416c86c91eeaadb20848079568aad7160c2df5563aac6087a890d1210f15558e085821a8b87108c2bf85c3200a558c79355698b9218ac2f455678b9218ac2f3517fa2fe0232ab2c53508893fde7fb808ca7e70f549f94fc9825a3f229d4c18d2751170e211857f139e170c802805f0d460c1cab1c2a90e1e187aab0c5c50b86151c2b5555f866605d49b8918ea6170904985555d87de110aaadc52f2691556602d83caaaaf060c861c6d721855556297843caaa7065ca72520f8a46483a9b2c62b26c9540e2dc83e0889f540c23b8665089e0bac9dd44df8826137aa21c50f288545b60e8916caa2f0ccc9b8535d818a545a81dc1890dae40ea905c16926ba482aa31c64328c55546121858ea41705a4905554f8d1215aaaa5c4092a95124605f80bd0921553618d8306a8a35144885456d9f6615b238bc52709261c5a13cc33304f141168228162aa9717243075547880e551aa28c00d002207140c89450aa9311ec28355478906549c9d85545827e2b02aa1c0b3225210ac18d917caa830a44a9fc5cf228952f621283cd114a160c0e781cb04be52f2a9ec517087154ee19385beaa731d4415b5537838a4cc2176c2ef05da1a342645535846e)) (q (ReplayFast.packedGroup 6 0xc3a0dec033008e18ac20783b1037a025c06180110932058437c833106f251cc84e8775173613120dec1990066011c1d880c38eda36ca05fc1fb00ea02fc06181bd077601d41ee8389189106f644b83bb07ba06f46d6838984fe29120dec1211765030e03a8e8b017e030c0de42e38ab2559c282882725bd06f61dd81bc85332084a1e41bd8bbe0f7409f90f3188d030e31585c90762011c4498da91042207c4118f7d238620243c18033263e503ca59806700164d0c35e85730892047c0a380c30ab6197a05fce8b03f601d44279211017e2ffc03a8c4302fe06f462491a30132003414c838918890a66a5081a4837b01d485440bf881e011c05f80331afe4a4c410881f1046202440c8783281e52cc03385750246047c20783b12386002c24481bc817f011c1d8803123da1e043bf87830f922024411940f296615d42e787d90016181414c80bf017610e4289847110661f141718253044d484603a8e8b109e48445ff862b081e0ec40238893103e208c40488190f06503ca59857500664f3c0338253023e35fca7581bd0edd48463158da9081e01d4908520b8c56482a908c62b1886482e28c86df2ada10c26d4c04711261e248f6484f80ea213c6d48c02a347026c854c27f18c536a61dd85fd21520eec172807507b6299a427c1fb1d16482c90e91a3247a12640cc884f0022026c0b0827f066236a4a39949126dd468e0fd8e8b241648748d188211efa48428d1c82f26de36146ab91a304fe0ccc6db83351481436e2aa90daa43b0eec03a862b287a208440f900f1012503c2b7921d012e00b4ab393cf0aaa092486d521da87a20847be81992423547c6ab520b824201d45d951a388523abc759827f2bd1466e36f9568861f089c1878358a08b10a4a5081d900324112176c31f05d946460ec80b6a24f127c0ec9282a24b4b4442f9578a1fb02f48c850c3836a1b2c24595fa89ab05f417286d909a942a61788691088e0bc4174831d0b7e198c17e8590889f144c227503fab9a1322800c33102c53ed6a6480b683f718340fd8cc2905f147431a843883f707ec70a476d817a0ccc3b787db28e51bfe3ba951e837b112c3b6882f0f4211c437f850f090606f27b8c7cf0eea089ca1d9208979b28fc9fb89e08713120c2e7840f07620e248a286d3051a2f32655c33103b2522a5e6d4751f55225e019889693b727f49fb89da97670eec09b83db13d5291e244816d2185204e023840f1025225e12a8f708ffb1b64adf460d80ea3102300c085247a12640cc921089ab56243fe85ec877b107c2214389a43a20dca2142618d1a0bc20fdd1ad1af9076e1c49124825342a40fd40ad8b9a156431e938c80eb01d49c08e9e80eb02b403a81db04c204a443693392c0a0ef426a456589120f9c9ca44d59c223a0473f8e851cf61724315903e87d3448c40f43bd815a04a4b028261007a01d4027938109aa0fa474583bd0aca3a6a26ac19523d504a60568261025202b403a8e7c889f122c0da81690826482c04580090f161e3440c94b11042138430093ae84c3076c01e8075009e52fca5c90fd139209848cd844e83b710a40ed925905f6487a094ccc3015a00f403a804f270204a49e68fb5083e3da414682a3054e487c932858f2446580426a8571148d135620783b11bb6468c75643bd8b2615c431883d90c1904a6056803d00ea013c9c08129015e0ef42c98571296e0f64139931b17660e045e686070c190ef6056804f02523eac21483bd07d200dc74584d50acb0994afa44d589aa386a1f4c04f02523eac21480af007a01d498d81e307b20994a3d43bd809e02b40948fab07de00f404280c7005602bc0eb81d51392488411f8429270200dc2e783e9077a45fa1f4ce8f24f638621dec3b11d160ef430386051592462490a957f1d2d0ef62079482825300f403a804f05460a9c910826513920f6409440ad809e0ef4a5f80ad00760fa49f78078815b013c1de94bf23ba02b49e68fb526460a3415181ad03963d344e4807f07a615947408d79197e374424590010b9e1fcc13b45659986103c1d880ad279a0a341de932323ba15946c091a31aad15961de80ad279a0a34b059323083e3d6c048912f210e05bc6eb40ad9afa1594661804f077a477405692f3015e06b40e28e81112e3742056c28d00720ef40569127114a0f64655939aa24f0a348ee81ad038a00e4af095d89737209ca0b4565815a0ef41dd83d90aca013c6618b9b015e449c6be4b9b8ae20eec02794bf27020a8c7a6858f00fe0b3c5cd5127809e0ef4a5f81cb139201fc10093f7030e56ea655c04f297e449c00891dd2702071405782a31e9a32ac03f51bf914a06b444b51a3891654fa819c8211efa4902655c2d32a6d15960568e9a877b15941de93391d39159605683bd1d36156431393392a890eb61d68223237e0f3a2a4c5490bba19842b243bd99860ef49e6828d083e02b4655903308820f4c6bc85cf24121dd47be879310d644bc73f90ed2b5e3a24afe8e80a067517c7414cab9c2a0ef49e680ad2c160a3420f8cab0ae2103c6be93f51eb644bc3178e9721da3a82655d5db1b052f2e41092de8c1b2f2c03e44d5811a1e34410936f1df90ef61de8cc32c164bcc1468f5b01190ef67458409015a40cc6648cbf0c6215c48d1804f1f5610a46638cbf0ae20ec43188cab08124ebc4108827103e) (ReplayFast.packedGroup 6 0xbac539561986020bec1345275a77249d43cc87c91efa089c19f8274ac2f06fc5c8528f84523d869478f60a48b524c41f51c988163b14a184f658c461874121858c9e9307148324bb588de10540c19244962f47247a4936a95d3011c5da43bf877e0fec14a4adb820a3d9206bcadb01ae2ba256dcadb01b22c5a0fbc04d03ed58561578f2eac27216443a5611a6a21942b07c6670cd211fc1828590ac1b0c74a114dbf866636fab04c31d060d462e1bf918a9f5316ac7d450c98db24322b02c04d2bfb4dbc94d91f8a8df0ec4023946e9ee700cc7b95207836a481aa7ec20313a951ae043946aa99f07aca7e4e418a32390297dc243299d470e1d891c29bfb105c6fe52338a4e4bea38bc0c72465074e0e987169feb003491e4457862e3fd2089c11308ad1dae01c876aa197124c8655081810e4202309c4130c254fb60be93ecabf71b1c2004b99973223b405a53d3824247fa970c41928f9491692293d30f164b82afcc1c5114957d67ff8500a5f7124c97d55e9809a1c3421380ff8c461874146856f01fd57961e88444abc310547a787a3000e47e2aeed11b239d481e365851302ce0484903554b8c56552aa95c3b12a553b164108ec5103d576e019824f00d13dc62af8f70abb316149c855cd8f7e07029a7c24f269d565e21a878923dd36de88a8057055636dcacb51bda22a016c8de5261806649849a652c5a22a02cc9625269849e49a25dac40517692aa63198aa8ab7f107422155bb87ae3d5aac7cfe9056156262bf91e92af318747f490d69ec73ecc8b9406b80d63d8caca534987a24d22921c417248540161e4900522f5455e20f949ca23700448ab4f9383123e4c8974e539ca63ad475e86491c9d394e88d8e4d0c76394a88dc6430c7e3ae2307d3f12236189c2b885c9081e183aa9fcdc11c9606fc687547186fe1c6a5f2d4e905652f0e1b8837d04392f06a388bc317822f94a9f4bc38e5a1cd43938bc297cb1d14398873d17c954ce16983232a654e7601e939ca4eb0a3c93a93b8a3ff05fc8ff4c7798ee47ba30ac6150486213a8edc6ed23b53fde1478ff6a8ab127c04383b528a955b6a7c87c30f823b163da8f4f1d89052614d8333014e3d240a4443f883610fa998c1c9266155660ec8502a4af126c24e83fb084e1c3497485f70c3a1ba492b512d8a3219149fd882120f2403c89654dd8a524d22a31c28f22a65374a3155458c72102421b454f847e153c2c6512ba25617aa959c367256554de2d3923a96930c9c341875f0d51215e2a18856966f2d345a4872f166d0436085810d01613ba6a9b8efb0a163ba2a9fc725153554de28685111dc554367818ee50a2e3bca9c8c5d50aa5114e182939081cb04440a980e508a54d6e111935b060d53d620f90eca9d33eac1be80b089e313c42748400a9bf1bb497454c9833647aaa60c425298152e60bb808aa96f00bcac754b3880a4ae2a17c045285d527e34286a8a93728dc51782c31451524e3f0827aa5af4b5ca07547b86ea0dbc36842a1820a0a82a2fc63d006e3d0c1f29482a8770fbc7d5541780b610941e6414b8f6a052a9fac0bd0ede1edc97a53efa6ea4f7e8ce8820a79b102c84f539b8322479a9cac24f14614e362e992e4a70309ac03c5365832247aa9b0c0bd25e92aa67b782910faf1f5c1644aa39546180c5545323850a292298dc28f14b54bfe2b485f49f4b192c7d25275a4ea0b1a96fc493098d4b764b6833f12f94a1602680a8a5070a3c975527b849e28ba937cf47248149a632293cea4cb192c12b93cea4b3299453b8347153548d614792dca4470d1c98f521f805e18f4a41521d807258322f0d079081614640b6848927f61fc42f084b2a42304844ee51a3a4de1e2a35ed43103061af28aec33313cd2d661998b58a1e752840d150db82d2445c854c78d10424dba830c03f245d404e155842b0ba618827cec49f29353dc62b091c49de30bf418083a69ddb016c21283b5010a556400d94f49b5b05b4a744da98c1a330a6b3c007268d2ece02d8425293d2e6e3b487650d461c44183486188f219a4950484f8a9a162a407ceed0a1e3bc20fdc02f26c902ee40780bb007e48bc0fd8e1d1d16203c05d886d03f6385c8cd886d1c2e18ac1d8885d0a0a543441393b11c3241846d9480f80ea07ec61481fb0176034440784cd1d15203e0fd8cac899b00bc023840f0762404c04694830f161e3c3c688090f062084a0794b300ce10cc2ff8105062a1e8c0928449099a1eb47e584708d7b464c410460da87a20843c692e283f707ec306465f8ac24d8221cc075189107ee21c81fb017600fc917886d081e0ec4745865f25b6482c752443983f602ec01f922f10da103c1d880751d1610e432fcea70cbe4a4c2e7906127be208221cd43d103e2024a07856f006618ac9e782490b920eec86d84388cbf377475383e9252510e6315934283f73a2c661802f0b9e49f404687930f161dd4404940f0c0a09da0ded5e5101d030e1249234817f0fc426340bb80ea02fc61280bf1aca07ec74580bf017600cc02383b10872026400685cf05ca06f40618e17294238647b892fe887309fc70e430f833248f424c801102ba05841bc915c817702fc03a8c291d1602fc0fd80bb1acd06f604d8199018502ee0de8033008e0ec470b82e50316449436f956910ba21844318f9d0ed63d043fc92410176)))) (q (q (q (ReplayFast.packedGroup 6 0x406528860714e903ce328887510e6222444f869924761954528930714e901ceb0680eb070a21b401f922f0dea1a54189872327fe0af4217880100e61d9c079865110ea222434c923b0ce629aa079c86d007e48bc37a852927fe020c2fe80f3076a106498486f70cca198c252958481e721b401f922f0dea14a4b068099059e03ac1c293ff1f8a3ef4079844107be01d40f08383139215b49dd40f38bfa09cc21d8aa280e70c4c34a83850dea1c8c04b8165085e020c3a786bf285a110caae84450dee100c20e841f0cde198c8c6869906020d6c5f0888d1122088c03988770ef600ac32883931a7a37d477e80b903760522075c86d007e48bc37a872327fe3f1404c82bd085e03ac16782d52c1a295454b8a7714ca03cc54c830d020248ec32b888d152a21dc32885fd0c0e2a743a78443088a10642d982728203164c2d08801152503ce1b28a970dea1c8c217874d0eb22a7422184450d72181c20e84190b760a8440082731526165454a40eb90da00fc91786f527fe3f1404c842f01e603ac18483170616508c538875b14c903ce37a8723057a28bc51b8a2d0ea20b443ad8a3d145228e41b486b90c0e0a842c985a1100228d2075c86d007e48bc37a872327fe3f1404b82bd1f7a10bc04180eb152e29dc16e81011532169c0798885111a227c43b81f10ca21d3c1bf85fd285a46320f8ca9711961c8c2178a9d0ece0da435c85290542180c54a92250e06046454784db142a07841be80ab26ba00aa08cd02900560f1c08c847c81e7169ca9b869914ca19d40798a8c82032a5c37a8723085e1d343ac8a9d285a110c54890bf083a107c20c866703c22e1450a8a95116e167430181f081d721b401f922f0dea1c8c9ff8fc501323ef43a882d10eba3f543ad839d285a110c20e841f03c203ac5658a2115a6297455d860709a6352c70281b11c7d03aea1693ff1f7a110c20f81e101d6294c52d8a1314ae294453088b7113a54da075c2bd085e03ac5448a8314c6181c2d396112a6d03ae117942d27fe3ef4221841f03c20af4217836502022ae450f8acf116e22844448b95173a27c40758aac82030d9411785a702021ae433bc60705431c040f8c65110ee228a080c5a7144a29d4a9b8885111a1df43ea8101020609644fa80610279038e01f93ff013221b415e8fbd17c62b4456681f101c61c8c39687450e862b5454d8abd1ffe0dd416882d5150e0e9c52f8a3b06ca0bfc117917883e30c4c18b8a9b05aa28ea071c0e3159a51942c98be315a200fc04b93ff01320af47de842f1c0e221444688770ca217f40f88a9b05a20b5452f8a3b158a195c303822f150e2b1c56a836506ea1df408082a1144619dc08387212c1e2aca0f8c2bd085e038c2c98acd007e025c5f18ad11c0e223443b865111221dec3ea8885013207c456386050c06297c56a82cf1ffe28ec5438231067e0d743be825914e60e4c08f92b283e30af421780e30b262b3401f809717c62b44703888d10ee19442fe88910ef651949ff80991b7e297c1678b85158a198c543833f06ba29cc1c980e905d627cc17d81f122c536fe1c285fd159a0a3430382dd15aa09741318fff0b22586c54340e397c62b4401f8097013248bc15e8083154e2b340718a3b059e0b5452f8a9b06261d1490085a11b7d480656688ef085e195c563823b1c0e223443b86510bfa181c2c7858b109e2b541e984190cce10045f0844309d21c82703c699247619d453980f3155d195e11986050cad038e5538acd17c62b4401f809727fe0264436922f057a3ef4217808304920c5c2d380e3158e08c45628a871c0e0b4452f860506ca195c391872d0e862b5455e8375074e0bfc8bcc2a1144619dc29d46578ca221d442c88890aee195c34c4e07807e4ffc1248ac5150e3ef49178be315a22b342d3886d15360b743a2828d1f5e1da42948e06a2c74d6c5114e07866636e46ff8e071c024904874883b0fb93ebe1998e08958b0cd41bb95aa81c745e49128317049223bc15e842f159a2b147d7830505fa0c041228243066a037c0158a5f05ba3cfc54389f301c60d941d381df14e61c8c51191632a6d3ebe7d7858c958b23bc1e2813f00562b14071822514e53ebe47786630a8e2b141128a7301c60bac015831b078a2a6c3a28faea2f30af4217822d045e297c1688acd1536169c3a2824b1f5e0f4c6234faf8b4e3f442c78ac50bfa58449004be3954e111c539961d007e026491782bd1f7a10bc8bc8a3b059e0b545668a5f15363ebc563860517c62b142ca8fe710aa21cc328838f1c353ebe195823b04de0f4c7f986631f5d45e62239178ac3b16ec2da8a3b044a2b12959c0e913e545e653982251b7f04fc5624677a7fe00fc19a8a87012e02647de8acd285a14a433b8dbf153519de16882d522f24dec1d38a5f147629cc4f98309064e08bc0818ad10cee169c9594dbf867e29cc074844713e62b440f887451b7d4d6e9ff803f066a2a1c47780971f7a020cb0e8a9b067e29cc071935b03c6077cb0f80590156582416e561f8836020c0158fab047a088ca16855109d610029adc2ff060a0454175866326b5587604c82bd01060b4416a8a5f147608bc1b282a1022a587479f95c903c10a8656681e303be50b404f852909e613bc453862515aa2acc18489f30c0e0a82b0ec8ef05fe0c1408a83a726b62a6cb0dc663067e) (ReplayFast.packedGroup 6 0x2e3a547d3f7063e0bac331844724ce164c079858d076a2dbc1e29225147921e69fb80ed01d20c7c933844701c23f5443c86d5048a03ca4cdcb1d16461cbc5934999a4da056a122c23f048921e61808a8f1e6a27241da859307be266443c899a951f03cc12183f90bea297a546c5a50b4224e253ac93b1396168c4df4a5f9f7656821b4c31f06de297c17540f381e62e0c5ed836917b109161228a3c94e300bcab74a6f895e12b45554a6d9202243c48f891b0cf63f7a535ca3d07ee44646f84a6594ca29ac59884db167929ae26984d11665299657f8afd099e2c12530c059054602ba52fc661066d297652c8a070952281252cca0f155e12ac55e4247848e419c2c394b494af0f0c23d4a51862e20b2229c31f060e27242298239046a28f6076944c8dab08e436a4a29a61e0f3a4fac78f0f061e2c7a7802f18ed22f6096939c916f01fc88d90e52bb9228e2f886f48c2f0fec283902b0c2e0dfc294871a91071b5c8474801ac0e50f23f9c1bb255517fe2088b292bd211bc1fd84fc878317fc1e047d59fd24b9a3e5c5d301660aac8098bc7016a188c79c85f481ff013420880fe8def1a947d386810be91b762059453268902762e98199093209fc04e923f0bf1178620581b1240a028c00487991e9e207c2f046d99652134421946d5846a00aa360c6730b421a62355c6070e5a0db434c889d0e0915d63638718857308dc15c4573810a10ac7c5447d914a02c402b847c880734346da88bd19fd0d961939590861312f437a4273806601920d9c1b31ce2093c63541b384a2095461a414d8ab23a92060cf7d2b1501ce0a6807301821b7c36c8fbd007e48bc43686c1036606bc77941b3ab923bea0d7c3332a361fcc98f414d80e6030436f886d27fe37c2060c03f245e4ffc6fb803f245e21b49ff809702ca01cc7de86c104e6100c35580c11ded04567a3827481830ccc04186db09121b7436a80c1029a1eec3db8775101a51cc13a827b051a171c08a8801267a15bc3108f212b923c5a08ac443016a0d9479f811509d6078c78b88831e31030619981ad036206bc0d9880100ea02d405890cd051a0a9c151805704ea1f6c3ee880d0f724bd406086f718fa3c8418393db061215cc2ba87ca8def572477f46ab8dee1aac0d681b10faa1b6c40088a51dc2572476d48019a9257246a847d59daa22946a346f789123a9a355c333010605343dd877528e609d413d828d0b8e1aac76a8f0f1e2a038c31184e908851aae36d8eff2b923c2a201c03f245e21b49ff809702ca01cc7de86c104e6546c3da88430f761dd424581b506663bdc287840304f61bec1f284e0880751cc13a827b1e120a342e3862284e7107c20d827308061aac0d88d488807380c0dd8d0684e7106420f841d08061bdc6f48e0b1a0e173c13946f7883e106c20e83330d563c3c78b8d4922621fcc7a246ab86661074a8d87bb0eea1aaa360d5191c65183e14d860e8cef0ed41ef466f8666376a32bc5591d3503ae0758e1a8a97152c11146558cd6199c25245dda0f2403c895456d806656522a8c3331b6510ee28d85151de50f1ead98442873b00a4111866b0cce1544ac043938cd6198c2334383a5f20b721b4c59d16fd0d9620f90b51e7d038e1da80e2861706ec0d88e0084e70a6c94240f381e609cc5be8597170109ce2d2859f17ad0406b08869881e7169c2cd85a116f503ae2ac8e1c81c710642004073a7fe00fc04c886d245e020c0718fc501d601cc0808acb1506111c0794101857a09cc37b830b059e0402139c68107060e4a080c6f50cce04041b28273076a106498443658d7e1abc333839d0e4610bc1b2867711e64c2420c836886cb1afc3578667085e22fc5309309029210641b2439d86ba0d7c52943698e4610bc1b28149067e2a221b2c3650cee29741508a5886cb2b4c56482a18b623fca139c59310023fcc1398595067e2a02139c33f14fd040635f86af2c1a1bd4391842f14a223040808a7506be4c1c98482a11142107420c859310b209cc4008a6d1fce29aa185c3850dea1c8c15e82dd06d20e4c37b866706160d741ce8759088e110c2228a2b06ca107497d859d14d90e764758a712612508c17e82fb1f090e4e340868d14e10da61b486f70d020e0e19f8a8486d31bd419f830b8d7e1abc3338723085e28b454288c715121d649848363088a107497d8a810b3a052630182a080e703ac1c2886d007e48bc9ff8fc5012e0af4041807305ba052419f8a2d044a29fc34486f70cce15aa0a4cfc502920c4c185835d06c6298c544868d0d7e1bda185c6f50e4610bc1858a2b1182169c1b286f70cca19bc3318699111a21dc32885fd0bba0da422184010a5212921b4c5fd083610648c58b85290d0d96460842f0cce1abc35f930914ea107420c82a1170a180c536430b8d2a1bd4391842f01d21a34a1186f705fa0bec33386af0d861b0435f8f85080211041da801d11e622d403c856b0b4e51b42df82a103e317f45c241499506239c19f8a6f0d1a508c37b82fd05f63e14984407381d64ffc7e2960d00e62a0c079c33f14dd01ceb0680eb10da00fc91793ff1f8a01cc2c985a1100229fc19f8a6a80e7583401f8099059e03ac189886d245e1bd439193ff1f8a0af4217807301e61d3c22285b302920cfc528865714d905265298657150103ce18980f302020cfc544860714a5)) (q (ReplayFast.packedGroup 6 0x266c35c8879047e2ce233ec6730cfa2cba44ec9ff0e0628342e2c245142104f62238ac506b601c409e85c5025a1d841d446b98d722d4a2e2c4ab01d20bb4177835b099202fcaa6831f023a0b8409c83990b891ae64fb8b3b048a2d3a2e2cdfb19ba368c77d80bd006a4794897413d895603a417682ef099202fcaa6831f027a0e6452e8efa86b712ac07482ed017e55342e28ac500e20da410983a90e461d7c4fd831f05de0d6c93386b914422d145968b3f1682409c50c889c9443282c18f835b24ce1ae45089027114222249888a0c8d732c945a98b1316862d2c5a786b90c0e1c044508889262109163978244943319d433d8b4e913b227434b42ed841a35aa074caad01d22864109886d05d92866074886d24e1285e18b8b9c81d30c7ca1180bf158a01c407483a9041a0bbc50283a9041a084c50791bb140e12a477d88798e761ca45a840e9895640f40748fbb10f127de59d8b0309a62d4a4ccca09141a16944fc4879863e40f409c40e981d20692255c31f095608346f94703940e27dc2698a1089570da4aa6837316f5091634b889d0e0502feaa6837306d20c7c0b28245042602fc92a8138817f0c7c1778071158a1714122821307521d7405f81652a9a47ac9bb40bf82ca325cad680bf0c4612ac933919489570a1c5558879133212ac64c81811b61266665381811b7921e60b58175195232dc255c62d05222e22122c3692a9a0dcc0b284ab24aa09141778b33099212b2312d4cf1c5912b62568e1702d6375a256c18502f236ca255d271048b09149fb43f582ca29bc52c424586d22b14aa68373073221e48dd816524aa0bbc31283f50a02505412284ab095a050c40286692612108423d414382ca2a1c52c81431be112b62568349150a1cec77d42458a0229f41228503093a201450b4245863e108412293788c4b059492a86251f7a337a312c6251e52199433486f3133229f450bc3491579266625584d315120d2456a44ab942e288451284ab0e5e3bea312cab10c4a28942678a1890f30594177831f16dd189626884d3156917161b8954c8b030ac488e82b2872b0dcc0f142d99dd25432122c66505d508fe3928b3c80e30c7c9fb82ef24ce3f5422380e108a60b6412285c510f20af41b4839507423ee4116813d00c201d403b8071133216042df8abb047e29b452f8a3d07fe17d22c0c07515f50f1e02f84232a390e56312831f05d619949fb82ef1faa111c0768453048a171443c8a8d0b022acc1e3839526ee01dc75c83d727e64de4532853f25be15021e3c24508a6111c7ea8a8d0b8a16045598625063e0bac33293f724ce0384076937b2a9a084c0968a65282a295c79483f5078e1b542df43c7878e0f82532ca650a023aca2c0c31f05d619849fb9267088e17141ba8ac50e361c749bd8427151e3c9c2c04ab3963a1ce43928b4c951b111c229824514192986077802a88a703a49fb42d986d20c7c9fb80e101d249541038aff133109169fb824502ca0da492a9215040e2b42122c24502ca2a34530824501de171443c8b2704260e5455980ed01c204b433b831f2a9a114c98582d8956705941768aa2951b025407693f694c32a3418f926714c12aae6dd8aaa951b09140b2836905de0c7cb06826527ee2a3407684c9012a2acc7934a61ab3e2cc4122c1650b8a0bbc18f82d5158e084c1ca926715fa0914883908705da1324564812d1ea60f6cab5954c848b0c7c933836910f217145638213072a081c1d08b7d05aa03bc551812d23762984122817916fe3382122c31f194609141834b7faa9a09162df82450b0655741ed4a61831a2b1c1b48395040e2df4551812d023a05d460d954d005e2984ab78d0096fb05945bdd25527ed2dbea1184c8958f05941778b3316de2bf464b8ac7098d2bf67dd93f6958f0fdc5998b6f05aa03bc0b285c510f20bbc18f84c909262a34563813923d628f4593947724ce111c29f8afd0b7d2dbe0b282ef29ca2b4618f813902ca0da418f80e11f762acc568954c96670c7ca114afd848a3ee2568d25502c2081c56889988b8b21e41b482ef063e452c34686870d224fdc0748afd242a21b42e28a0291a7234c37045c58992084c59385c504ca04f257ed14b0d224fdc074868710f20da457e8395040e495459b8b3314052cde79385c496673bd4582c1791be92bf659b93f701d203b48a586910d0e1a3443c8369063e2bf41cb8b3302792bf6312937b24aa0dd45b782d50b8a2bf45828eb8966f452c34893f701da03a43438369166e171416a8f2716df02545598a02966f084c9fb831f166e01cc09e821316660e5c2a04b3790f2084c9fb80e901c20da418f813d00ea266492a8b2714052cce4e4920295632afc55884db14352bee6ed8e1b1a4e19bc57d4b3195760b62593cb271966328a593c175030236e2591cddb02ea332258ecb4b169e1cb45a94b05966e2c1439f872716792c165a7874316752bf657e8db902f238ea57fc07502792bee0d88afa95fb06140b58dfe95a30fc4a61499986e62662564c12d07c12b1e0388a8c958b0dd4aa64abb86e2090caa649999332077a559c373072a495464b4a8d842604f253ac555151a29d2556c0e917bd2aae652816b19692a8e5498aa3191605e46494aa382e23cc2549c1871ab52a3e109812d08860f8243cc0ef10f20c7c22392670b262a3c16a826f00ee) (ReplayFast.packedGroup 6 0xf2a5c3c087093247a25c1c5d3083a188a334c6690dce45625c0c40d009a06ec05191fd214d2dfe7cf929b26e92df65ff88d719d1032e0e180ca96f711e4a2a847a96df14d41de4b53880e55ea5a8c4072be12d3e3238e6c969b10745a5cb2d1fa218725a2cb4516962ea43968ba6965739441478d2a81af360c56480d716552d2e399874317612d165d68baf0e5e2e925a1c3010b1a3fa2503c44701f5043e0878a5686530ca4503474d8d7e1a043a686f096830e14162949a809318b40249568967f0bec17e82ff265d2cf64b2873d12c52cee24f84292ab110e673484391a7d2ce6228846694c30b4c53043398b9a2ad20aac155067122de01e88b68f63083484847ad86360e8a328c6051fce584c328469b8926131232cc3190e5e041481187ad0f623f2c44884710cb21a6a59ad1fb079d245600f800f01e920ae41580b692032404483822512292cc6a0f8cc28ef30c9c354436782060d9a092d2f70ef20492597c31b074901c6093807093ab401c4ea4b2d8c3a090c311454f8a9e16341dc802a964f029ca0684e0964b102c7628436963f174c30e414d829a3a9a58ec38d24252c4e7ff816296070e2c0c0941096030a3c7fb85cd000209dc7a393b895ff0ff42b94a07846e281a4e7c9cf22aa00347d84afd8816574256acad523b52bee99092e295ab197c95241bd8dfa104c2b881bd29592b4691b8478959305bc6ea42198432028a563c6690cc21b3c8ac4ac585fe0bec0f345ef8bde10021fec49507fa0fc47b84abda47e3f1255dc6e30dd2426a303c6450c0d2ad684b82c88f2f093c019879695674c2483644f789ee4e2a305c2330c163c8a558c38d05952abe2e986f6955b102c051929b28612aae83c87f1259e12ca547c27f01292a3602380690b3a503a426c039017a2132544c83b104a511a543c5c9053645fc000867d24812a163c694089503142c9da4a7d851e478a53dc78323e129ce1f093a294df52449ba4a6da36207140c783f1226513d622a84f5094929ae27b88a494cb3e3494d941a94c30c8c11b826894bf4dac0df848b017a052e0a5879894bb53a40f14a5980be161c1e6485d8ae2467a3ebc7d71edd1e5e022934d0f2e3de240dc57f200904e6149864510ba219c282804910361fac4138dfd05961cdc9d04109821204e2529c5cd21a928f631e9434944b10ac6db4a2383c60e0430f86230a9a16323e5c41d077a3ddc15592f30f95288628b910894330f849be4a178e9a4b9a506c37d22cd281e1be9504940b1a14a2c469d8ea20e92343c6870d3927de0aa901493371d6c1d249118d0a3f1a487c57519ca17e247ec26527e5227625c8466911f173c207881c910f09fc8c148798e1a42fa426c777028e1dbc3cc87db0146051498f484b8b36239a420c5b308811ebe7a28f4723091df63c987751e891ade15980b489b30134a0040498812217440d88670fd63d3c1498dfd1ef2029c165940706c6359c26c80490d6e4e5a381c7930eea3dba35cc4091e9e0a4c6fe8f79014e0b2ca0386b106c6359c26c8049272d19f67a3936683ef0ec420881f68c0f102ca2984348b8b00bca41452194e60cfc543451f851e49bc8c3451b86d6040c3be44ab808a102c04694b713ea46e20a3cf7d249e002c0a3931e87ff145c28d8e1287eb188438d43698da2426a18fd5cf027d08e65bc84af170d08d63928a4e82ff1a442b541438f5e050c64f8c9302ce32ba0bdc5cd28c5050e0a18fdb1919050e0bf816d191503be01d809481db03b46bf817b1c2d03b60c181891ac903a6205959681c30ffc9f340bf97ce095465e407180e20c7c05f83010746084c103820d01d22ccc9fb82ef099208d411c80d101da038422380ef07ea29847dd802319a605d453540ef81de1b54a0a890f11fa247c4898911143212a4083936881d30c7ca1180e8827b239c45f82c1116903a6223831f00e202fc18083a3041a084c17784c906d204f40a18a8706d22a140748369145a0c7c03880bf06020e8c109836914fa01c418f80bf06020e941d181eb095e19ec3918a17110a221c4478855108221342908e63063e01c405f8301074a1c8c11683691506169c32282c10c721b84529865b157615dc540414381d20d2418f8071017e0c041d18207144603a41b48071063e02fc18083a3040e083410982ef09924fdc92a814285db0134941413d85de2abc074836905de0d2453d40e9863e01c405f8301074608341778a05063e01c405f83010746083410982ef027a1b4c264844701d20e9439181eb06d228645038a0d09521a5c443888f1082213429089ff14161ad437086451cc508fe425851e827b111c0748071017e0da418f83010746081c1d2820d04260bbc5078751140e181c44e40e98b2611748a6831f00e202fc18083a3041a266205fc13d0b26117409e8071017e164c18f826a817f04f425580e905da02fc8a68998827b0c7c09e868d0b8a08fc25580e905da02fc1778607940a19d450645c58eb61aa2057c04f015d0d6e3039306847f01c409e835b047e12ac07482ed017e55341b98ac506d2281c38185c513fd0d6e109875d075108fe05f84ab01d20bb4506413d85de0da4562954d06e602fc25580e905da0c7c933835b088e04f458f8b01168a2cb45a08b3509a62864122413d888e0d6c25580e905da02fcaa68373158a0da4177867d027a))) (q (q (ReplayFast.packedGroup 6 0xf747f989a10b4e24c23a5c3b51d42032c2d486471cf60fbc1fc8411009a1d2c41a8379169520d61f783b907f2008c85c83b51cf617dc13f8cc1006e32bc8ea94188e973a840658cbd0b530ed41ec899c86f30fe41dc802307de42e435f8fe281970de400a80cb0b5248bc66045a981960fe47508b4904fe1d2c2fa88e70b52246c2da88cc8b5318d466583f907de0b4431085a919791d2e06583b51d422d2413f8cbf080a0fe41dc802307de42e42f98cc50a2e0b8431a8ccb0e960b4439d8621190a15bc99e880d2a511d2e1fc83ef0e960d5c1728c8f01f6188c8d782cf11c624bc112898a81f70fdc00a80270d7e3ffc8b988e301f603f44c4820f1ab51d2e7508805088e1afc48643579d42341c4b442e19d4226f4170898f06ae272c39889d10d7e3ffc40288e312d90d5e223868112da426c36288e285c30b547ea8939030f08944b640cb9d420de406583ef07720fe4011818721720ffc01b83b50e9620d4170838f06ad20d61fc83b70bee329c35f8ff085c302343c8907b0f261fec36980890be632bc1ac8355120e0b8419881ad12011d2e750837901960fbc1dc83f90046061c85c83ff0da600dc0448695088e1a0484d86c50d7e32dc04887930f221fec41a907b1a92238c3a588a70be624040d6890687ff0ffc746851d1c2d241e1da94d506af384470984052031061e065837907f23a841db85f50ac23fc40c3835705e2241c4cb8bae86af3a8400a8027120e16d422386a9065a281c07a84bb06ad265e1fc83f7064e51ec1d3491b9a1a27344e5873d131d1cee00e83ef05a23eaa0c3cea10e76061a483ccbd11cd1cee7508015076e009c2a0846706ca5164503436586ca26cc4da87391361061e04480ed03560bc448f89070db60b946bf40cb81120de41fc8ea107ee00541db801d004e032c2fa85611fe2061c5d28b3f04ca01e4354812d08d61cec4cb81611526247c48c87391235265e1fb80270402572a39dc3f7283a19a21b2c365139a1d0c4e943658e7e1cec4e54357932e268c39f899c830f07ac01b83791d420fdc1da8fff06ae05940c68175030e0d947468e7f1afe375c2028b89226e46c462181ad1a462e444fa808c86cb0ed43348b8907b626944d1872713390d5e1ab87fb0f2650621abcea11ffe32d41988037003a0fbc1aa83530db60b941ab83650cd2064c19a8091297e0ddc3c98ce924d61dd47a28d8686cb3a847ff8cb507ee06742628abd06ca2df6659891886af00dc1fc83ef01221e4c3ba947304ea41cc75440cb806e0fbc1dc83f9004642e465780910f261fec3ba86d307ee009c06583310d8a3ffc84e833b06ae51cc1bb923f031e0b949358d86819700dc65780910f261fec3ba80cb0da62df46a488e306aa35461998dd491c73a8419f897d0e6a1d144c088e312fd35263698ea106b225b4683c7350e8a25cc471896e96fb1b4c75082e1100a3f5422383590d7e071e48689d10e62272a065ccaf0da63a841fb8015003a009c91f8163031e032c0d682050406071c0e481c504023c9c8cc92e705ba0a3413b83e516fa0b941ac8261195325ac39b897286f300549178378994f255c4a9872d12a90de61bc8cc2921b354439a874513ad0de675083f7076e008c1f783b5194e24347ff8d0728824274181837908f6110c283853b03d632a2683c3f907de17d46a489d1139a1c9468389ca9a930fe42fa83ef1a921ce43938d0713ad35261fc85f507de276439689d31a0f16d42204cb5996a1cd43a089d8996b274439589cc921b239c6538ea107ee008c1f78cb503d6341ca208caf1a9224343a487350e8a246c4d989d71ab73ce4a65490d8be60fbc6ad8d690d1a240479c844292030fdca65890d05aa24026adcea107720ed46a882d105aa2e0c2df8ef10b2135464ca872d1321352665781eb002a3a841db8027088e1a046b48d491ea6119c805890d01f606aa6a4c73511e5341e1f78d070881343668689930e722642686c7450e82274a683c3f90bea16d467f4d018e8a26ca67fcea1197b23ac39c88ee996b329c7508ca9196a385265bc3f7004e05940b09424996b0fe42fa856107ee00541db83ef004e110c843844108ce16d4659816502c2453c5494cb399661ce43a0891b04222642659c91f13a608443a289929953007400a8f691d420fdc01183ef0da6510470a84430a5614246578ca9188a310c2418f94995f0fdc0138165031a05d491f8dd699533a5c01780910f2220ec8478e98994f3a845a4c3f9076e17dc2fc8ff10d7e254c4ab87350e661cb44a4894d16922552453cea107ee255c48189490e5a532c453832712a932960dd8f50960310445804ca38666571264fd2e30b9a00dc8ea8f4299333fc42fa4c8d9e9e2024acc49378b260ee464689370b46169c4dd8be7138d324e1f784408cef01e433b4c8d8772166c2ce859512762f9c49a4c8b8b36167449d4c7787f20fbc31089c7059e306e2d3893697cf1a0c2b44be3847616425efc8e10c0623ca55ec3f7004e24341a88abd13252f6e4b4834712e92f664de89350b4e26fa4a1c949067e250a5ebc8c111ba089445a4bb191820cfc4634baf919623bc1a688c08cd30fdc3308668975b092408e8078974f093ca374ba5876a0f6c4664b9d844a23725cac64b0c723c7a5c7c029002a007401394129713007400a8b3f004e04b48e743cb80aa) (ReplayFast.packedGroup 6 0x7415b95bf05ef3d5c1098676856f005400e83b5040f52d4a6340fb830e081c15b80fb1d6e0bdc6938293117d0bde00e943b040f03ec0c381c7056e02dc12480cb06e20bdc15982fd0756081c1278c46840f00541f79065040e450a17bc0cb05690bce11288c0830f071c1fc81870bea15843bc83f9030e17d42b081c701960edc17b8ff11d420d941d482eb04260bca17bc1c701960c9418d909b05e73a841b283f7002a009c1d490030416057407a80970cd22a8c5be41879176071c7a980cb038e0d5c05b82490be63a841dc83ef076a16fc0c3859124d60dc459782f3044a270c4de872d137d0bce4b6896f0e5a25ca0c3c0b70be6071c15b80cb07720ed41ba8619165e0bcc160818713790bce4af822512b10b861998dd2838f071c46542b78196391a0e3c0cb1c8e02dc16288e6816f167c05b82b71eda46ec195892b05c20cfc49640b7856e167c05b859901f63a841dc83b7076a0bcc0e3861906fe16fc97391af2c1a132c17b83130e8e1d144d88f3909da24944d68107105a1ce44d442f792fe0cfc4b741c79d420adc34a81c685e70adc34a8ea1038e0de42cf42b78b3e1a542cc8ea107f20edc49782b70d4e0bcc35f8ff10bed0bce486898e856f1a54497859f1d42263c15b873b12190ade34a859f125e58344b485f3131619fc4c780b701f6177c75083b9076a18641bf898d056e4b9c2a185fd0aba214442a857705e60bdc41a873b132120d626583b70e8626242768985105a260c39cc68b1139167e34a85991d42167c41a891a8b3f1a547508739125d02de34a8ea1016e24bc2cf8739927a1d0449c459f9d421a5405b892f0b3e1a0449c8735075e24fa2cfc92f12761d1449c42e187f20ee401183ef0d8a42e463740b78d2a16640658ea1016e1ce441a82e10b3e1c9241ac3f90b6e17d2392cb2b05360a4468745a99c920a3c69140b79d42032c2cc86950e4a02dc7ff909d0d8a3f14b0c909b26ca1a0448686d1131d02de75080cb0b321a5439280b72c1a032c75088cb0da20e342d4874925b916a600a80971f7a08142d48d6c8e770cac7b640b7803a0fbc05b802707ee058c1fc88cb071a1cec6e085b1066618844bd895b12fa1814595473b871a3704199897f0e8a25f2392c2810d4e1c944a489552c1a1cc44ab8fff1286251a368c38d071e383234ac59901960fe41fb83b7116a0c8c34a83a506ea0dbc368473987f20fbc31085ad0be91b463688c988e4b0fe42fc4695916a0c8c065869507491a9e1fc85b70bed1a561ba8f531d42239c475872d11e516a6172896a8b3f0074a1d459981f63a6a1abc2fd1f6d03ee2c983f90dee3a84473859301f60ee41da8357123624341bc859f1fe629d42cc898a8b3f271c2d089ba86af164c0658ea111ce19243178e5107ea03ec1dc83b506ae0bf4191858d1836271a1fac3f907720fbc1da8b4286af032c1d240fb8d2a16a42cf8ea10b261a542d483570ade032c1fc83ef07ea19242cd80fb13221884191953487eb164c34a85a906ae15bc06589bd1396263c19186a71d420fe41f789cd0e4a522413589d1060208dc1fa46a78be6254a1abcc8b06ae272a2d4c5930d4e16a4193898f0b3a24ba34ac59307f21bdc2cc859f8b2e16544e54599870a3a842cf85988b530cac35345998b26246c2cc89be8b3f0e142c98ea10d2a1d1448d89bd0b3317cca4043af8d7e426a170cb3d12b903ee1da8e510ae2390a06bc3b917cd032e06580d7076a0ee42c483f900460fbc07d85f7236617d413f83af05c2167c4de85970b32272c7f789388b3f165449b859b1fde26fa170ceb71d4a3324170818d0c0a3d6ca0c43af87f2032c06b80fb0bee09fc2fa8ea100460fbc1dc91b3076a16241d7801d138a26ec2cf8eb71d4a332431a8037031a3a44abf9419122e3ab43c9852b0eea069c7a294a11a4d167e49b85a11fde271a07dcea10196035ca4083b5077216242b485f30d06246c48082d50e7603ec0988937139627141abc59f127104c675b829b1a4d03ee4b089630e72259206bc0cb1d420fe41fb83ef004e0ed441a85a9026203ec5a58379114e17e41b2891b0cc21a44347827f1f820dd41d38cc909e614ac108821316260f6407c80d681f704c406588350b520ed474183ef07f23a841fb83b90046007401385f7236617d413f8ea528461b4c66482e1195e50643c9878b0f221fec7a7883b1a92423c1728ead1b0603ec2c68301213a238c1aa866f2942058cace8d2681f73a841fc83ef1fd2188430e909d05a203ec4718743132104c606588350b520fbc1fc8ea10772008c1da82fd0b1a188487f861d051a349c453890106f242e434685f704fe0b441678cc9065e0b84657835728320b9443d8d830262311a480c3f90bf20b4448d48a787f20ee484d86bf25fd20d61fc86f68d4f0fe47e786a70e971a0c2fa45a987de0fe42d4856f0c42187441a859d0b3616544df874b127520d61f785a90ade0fe430e86211396165c2cf89bd12721d2e167837925d116a61f783f901963a841dc83b50b521d2c4e28ff30b1a29d417e8301165a229c4de474b8b52032c1f783f91d420ee41da88351fe6163453a82fd06022cb43a589bf114f0de448d94891f8214ac1d3483587de0fe430e8c7725d20de47c0474b9d421ce42d3893506f224f22d4c0cb1d420ee41da85a90c8e1d2c68f80752026)) (q (ReplayFast.packedGroup 6 0x110408086530a5217f42f188dd0b562f7c3ab91891196081e1a188c6829301c439182bd07de081c2c988e7088e2e94217955d08821d7c3a985af119623cc0a488e0888f22d400a801d00fa16d446e8225088e2302103c015003a0ed4103845d118222d400a801d07de0ed422083df00f23eb43418b9c8b330ee41da822f046222fc30c88e084b30c5c12c456b869a0d0c4b3425984b23f7422b41498d620d8c0a440d986ea03622a0c3750d3913de190899a89870ec444743f5883e4c921d3c03f29b50de622a84f686d3108c52c436586ea54e21a7c2fb2275034e7a080d286831044af440638002018a192c62b29d50c3624f9044861300d481d42f385fe55da15bc03321450a961fd94cc85430614a69420d87720ed41504203837e36d2098c1311195071e11988be824b2e3c10888ac81f713bc0f140d987f20fdc1b78368816f0e04a1b40719d4201c405b8cb5038d02de07d8681016e03640b283f7002a009c04b909b0d8a058407ac0f5159205c464d40f59aae05d464740b7824a03ec06c8165002a009c05b4071824a03ec06c8165002a009c03880b781fa281407a407180e2080c098899301f603640b280b71d420834864420381f61a041d74131840604c2106c3f7076e131c342846a84070d3c06c413181b204941a58970824b46ec07dcea101f601c448d40fb824a04c413080b701b201c475086f511961a341d7802702ca005407d84b9229603da098c0d902ca01c47508015004e04c407e868b040612e410687470e8a26c2106c9890e5e0ebc4ca420381b2059400a802701fa1a2c0c3c3b708cd04c6038813112d201c406c8165068a2af44ba41319d420edc39883a7016e1bd406c81651d420fdc2618131071e0d2c1a08d6512e6259c29387ec826305941fb802702623ce40ae8f330682259c06d8978826326ac06d8972824b03640388991024a0d2c4b7412581b201c44c880b7024a0d044bf41258d1a1b1437840d981b2111c06c81c7024a22b405b8ea111d61cf44778ea1097a1a347f080fa81b301c475080d9123603640e38125115a3a8425e81311a0226c2098c7490e8e272a07dc0fb13721cc44d940fb8e8e1cdc4eb40d981f603644568125097a071c750873b12721d2449940d981f622b409284bd01b2071c05b8ea10e9a089465440fb81b2155409880fb030d04c609882f301b104c60e38ea10e8204c206cc1c7024a22b405b8ea104060ee425e80d92a9e26bc3a389be81b303644d787491379080e46e80b701b223ac75081c70e7a23ba0e3c0711195049675080b721920492098c9391ffa2672092c8ef016e1bd207dcffd134503661dc86830ad501c607d80710422005404b80b7051222ea038cea100e204940e38203026203644d889d1097e1ca44e64203824a071c05b8ea10dea43244e689b50e66276206cc0fb00e2080c1fb83ef024a071c281820d033a1a1c09889b1124a23ec4d4896d13a203642698d80826304940e383ef088602dc7508309056d049607d8071041a080c0f581310b2602dc75083650dea067425f8d53054a0c344d9896b11f2248c09289a6861b1d0c47542a5924a23ec4e589a912da0496081830d01b204920e3c0b70e9a0c9c75083f7293e130486488ee80e3071c18d8027054a03ec0388015239d071e75080b707de110c47382b7054a03ec00a802701ea03f40e38325140a1a2c37886bf1d420bdc1bc83a4854b02dc1fb83b7054a1bd426183a78d1611aa1bcc3ef07f2188c1688b4486130fbc1fc862305ee3a8419383a505a225343998956854b03ec09880b71d420fdc0148015003a0fbc1b283270d0e025c221837906120adc9e182f7060e0e9412e82a520cd0de648c89cd06a225b2184c3f7098a2a8c48f873f1225071e7508015004e03d407e8213140a0d9207dc8e7016e03ec1bc83a707ea557418481c7016e0a221fac0b70dea3a8465383f506ea148c97343a79ea603ea1bcc0b71d420adc17b8379064e0e9a1bccea1016e0adc17b83ef07f203ec1d48131002a00741da83a726f60bfc131837905a201e431186bf0de21a241ed8b3686f33a8405b82b705ee4dec07d8f9906f20c241fac94d0e8625521bcc3f7002a009c0e3923f01ea2cc448140fb81f646ec67f42f787f20fbc16ac3712b4503ee7508cbd075202dc750832705aa0adc17b80fb05520e9a07dc13107f20fbc1da86210b623f4c07d42f787f20fbc1d382d12b450b5616a832702621aa4a4f8661241e3f0417b8c930b5e2f7c74f42f787f20fbc30e85af08810b5609882d505ee0c9c1fc83ef192616bc7f483a685ef02dc7508e9d0c523a7a16acea107fe15045c742b7856e19043148e94856f3a4c31a8eba838f005404b4131816e3a841fc83b9003a0fbc1da837911ce071c22082b71fe654cc16a8ffd1f5618844a0895512a2166c09842b79d4202dc47381c72aba0de400a801d0b323ad43148eb707ea0bdc15b937b051a0b4403c8099188e1734664802f22fd166675080b711ce071caae837907720ed431d862f1d760fd417b82b7074e0a94193858d1916238217bc015003a0bda1bcc0b71ca6239a15bc3f907720fbc1da83f50c420de41d341c7838e18ec3208e90838f3ad43238e92830f24f44e0822512e103ee4a78926819729d45ec40b781f6061c0e380b70492032c15b83a886f30bf42c642b7802a) (q (ReplayFast.packedGroup 6 0xedc336833f0d8a231a06cc0cb00ee0ee41db80d9119604c4340866d0d8a231c19f88c106420baa06bc0d711b904c60148027002a0074a0980cb11960af403b88eb0e8e3a840aa88c10d1a04c20aac0cb119623ac189874700ee321c448877b06c20cfc45888c702aa0d2c456417f80ee231c47391af058622fa0a4c3331b8904f61b1835d1301036609e80d911b504f645d8ea100ee2aec1434131875e1d9a092c0cb1195040633985970d31036606588cb0e92239a065c149019601dc0148015003a009c468813d03d604941778d530636150445480d111e6036427b83a511d61d74a0981010cb211dc46a40d9829201dc092831b0a8223cc6a980cb11a20bbc09e8131115a005404b83f7076e0fbc1da830306e61c5caa48217116211fc25c80d911a9049603b80cb11a21a2c09888ad002a00a400e80271182061c25c9413024a05fc1b78345118d04960148027002a007403b80cb11a21a2c09e81870972504c25388c103d61c8c3a888f3020208fc092417f80ee032c468868b02923a841d28327075e23ac39788f2827b01dc06588d10d1604c44568149002a025c1dc83b7027a0ea20a4c0150262025c065807707720edc03883a111a222b4345813d8cda0fdc01386c50dca058464b413180ee032c1db88d10d1612fc233412580ee3a84643875b11d5008e1dc83b500461622065c077077200a400a83b7003a009c0988ea1027a1afc065941311ce1d0c336868111d5032e03b813d1e7222c47e188d5020e0dd409892e709961afc092824907720edc33686890d02032c52888ea827b04c4750807711e6239c3968f5311d504c609280770052005400e80270ea21d743ad88e711e6504c47585a7062e19d408086ab048a22fc4638371213904060808212824b01dc1dc8029002a007401388b5024a0d9408d88f311c2239c5ef81310e461d743ad941311d619d42cd8697110a215444f813d11ba1a2446685b91576158a09ec11b11c201dc1b288f3003a0fbc3059305117e0bd4169837105721c1408080b0826301dc750872d11d63fbc2dd88cc824b22d41fc83ef024a008c106861c824b0bdc092832300ee0fe41dc801d07de0ed43a892e707564a9c7f6823a824b0fe41dc83ef076a0b4c11d41018996133c2cc88d480ef05247238077116a23bc0388723020201dc103831b02920fe41fb8015003a04f41b888bb0f5a499c2fa813111ba05fc33c88c706921ad4456812503ca53f43d8821111a222c403c88a9098212a418a8c6d0dc209341b3889a82ff005419a910b050d04060808077040e04f41b888c111de05241fc801d07de0a2c1a388c71ffe27dc0588581165a0ad2080c17f00ee22d408088ee851723bc4608351115905fe145868307720edc3369489051601dc18c83ef0b6a05fa18cc683002a007403e80790b6a3eb2145c07717ad084e26988b080470fe400a8023003a0fbc01383b5165a153c30e4207916a239c16288ca82ff11045d2407780ee177c0a4817f051622ea0bfc0770bbe052400a90c481af0ee40bf407787f2084c2fa8077063a499a03bc3f9042623bc03880770bea035c3b18fff040d084e0a482831175081e2b58bda80ef01dc11b8149064609ac53083f91d3a17d42fc85b906e2005400e807b088e0a02098c8dd0bc6239a06cc4db19bd01de1f783f900ee188c08d814911de23cc45f88e711c201c43939027114221644448fe711ba035c3b1876111d619c42cd869924760c6446088a90d22084c06c87ac81af16dc06b407780ee0dd4098871106be1d4c477820711950d7e03b83b9076e0dd4098870b0cda1c3c477835f117d01de477807100ee1d5422e447b85220a6c689445d80e21c8c45f88e711d619c422e811b11c218142cd8697110a21547f388dd119a16e475b445d87f20ee41f783b50477188411d858d041b16cc466411b87720ed45f1407791de01c40a483f90052005400e83ef004e232c45f88e70586046c03b8207041a1d4c31088e12aba504c3028e610a2639da103c8bf11ce0b0c038872307f20ee41f783b511d619c418982070c4208ec2c685930b6616b434c935108b901de03880771199046e0a488bf1196239c16188ef00e20ee41db811b0e1a1c24336835f0a5a383a1afc8cb11ce0b0c038814907ee00a400a801d004e1da4a09820d0d0a238426088d10c0a12a4739411b917e232c47382c306be01c41f783f902361da41068621040f4624103411b80e21c8c3a988eb0ce20c4c40140778b3e007401383b507b20f6c23d825f00ee13cc276811a8b3f14a4aae447b876a55743b485bb07b111de1fb83b707de0ed423b847b022e140a2ccc3b7076a045c23f4447802a1ec404b42598d2215a20a4c14911de09641328447174911762c988e700e21c8c1dc83b511ba16f42f185910bfa193a223c59300e2239c39182bd07de10bc22085b90b7616cc46e88eb11c2178c3288653117e21d4169888911960c4c3604259876a0ee40a48ff311c2239c12c859b0b2a23ac06b88dc84b305241da83b91fe6096416788ba84b3238447383f907de22fc31086051d6d052615e88b511de0524080c8eb11ce0fbc1da84570b4e221444f844704b201845d2844102020f7a223c0710e460ee41da82f5045e08c42cc88bf11c223cc5c285fd25e1040622b888d10ee169c338831700e21c8c1f7842f2aba) (ReplayFast.packedGroup 6 0x3dcc731461b97f60b5e05d8c7a84cf099c16b8485a672330a16bc2671d2e330c2428e1505ae3102242ce150d2e09fc2428c4085af09fc97486d30d0a174c0418519008e4f1c410882320f21e0c8f6803305ae33a49ff861a890b146420283b1008e4f1c410881f10463d3c4048783263a47b40198ae900d2048c08f824b0d322ab4afe93a503da1f145558833090a11c234cc4051a5633a49ff912319f51a5e28c842f017648bc016803f189619d46c3469582423662343c4270b1219da342c27f144a46f2339c0bb1d51099e3398e97198638543428e9b0a32391c1338d21030a2e0474c85b71baa3e3c0d8879d20f64efa342ce15188219a4723467f851a4d7a339ce971c2a146472386731d3d08ee31c823a8cfb15ec9c84267874a099a33bc4271f0e100233ac12115d119ce9ef95448cd34f1c32dc7891ee519669ef84368ca70b9436d835881b30364695465190423df47548f6f1c91186e0c284b30902122420084272886340a1d3c3a7166642f230cc1711b690efe2138405011a40643c58509077d182e507826113f917be2c484a489f313ac27c8766802b00542f74609802a2aca2fcc015289517a600a91648bcf00545064109802a04222dec0150da915ce00a85728233005408c45b7802a47d2278c01509e116c600a938c8b4b00547b8459f802a4fe22cdc0152389166600a861a8b2f00549cc4589802a4c222c0c01525c915ae00a90808ac700547c1454f802a3dd2200c0150801037e00a80de80570054015454582ee36d22a0d0f520cd13de3229482818303043cc44e590be294a26dce411c790ff6146955e862b00542b983fd0629134e05a80570702078a267c63d1e790d7e2e6835e897f0134426445d8c721172243cbc923510456147811488ef18f423b41038206208223fc2e500720ec4410881f0f92493c0818809044e121c242855b10ae4cf223bd28114a5119e91c929b2879117614992ea889b14445589053086d0456199811523c10d862028360888f00e400543f99e5a207a1fbc5d306810fbe36d851727d64db21dbc28f06660eda1dcc48907ce45121dbc115230d0ed68b0913087670ccc05e8fd6875f00549e2842b2492013c01d91a10166020c9c681e305fe04341459380874b00548d0857302ae47aa133c015262e10ac924803b234202cc04191eb034a48841339219073a28321b7c6cf06750d96241850b09650d8e1998821103e1f243fb9371044e0d4e15f835286c34f7c9b9435fa9de4872145c0150ba615cc2158083271a0a2c1fe857b0bea46543ea8b1e86bb173c24483332926130a082c2530eea20243c1931d00ce041417a435b808e124c3ff852509fa06b423780a31ff64c72115c2ab08561c1c88a805701664334217822a864f404c2bd828a853f05c452f429d806610141d88821103e3d3c4048c8d1eb23e34a07931d279e0a74304829f020e094c3f8942b06b50be60198047080a0ec4410881f10463d3c40487831eb23e34a07931d00d208cc1b5810704a60be43e287bf10b615dc2a287f1267e12240e042d7802a011c40f8823052a0c9c3c183f1084e186c35f806904920b5c3a88fc086b70be424495cc86a3207c41188090f062a321a4c3750ea24b9a193c0471e9e20249b386eb281d0c6690c882a862f124c961431585024b1a189c38d05990bde1c68b6885eb173492e924085df403c52942eb80664992169c789288d0b0e32086d70a2e414421b42b98c8254f2145c0150ba610ac0428aff236508ae96282dd04c63c9c90c870f0a7242fa081c5cd201e1f247be85eb244608aa074c045081600cc9e880e9086a4bac12582531042207c8078f7d1e9e028c081836b0f42173498f85e90bce1ad433c8557108e0ecc005844d249d0a1e14d867d1e89093633284a4848b192c510838d20a908fe371919684770a4412787d68427063c92a420d988201d469042078c8e41f20a8c48b037e139442188490f6a1e7c0a88005235107c60df841502ee3d420f3ce6300e6334a0f2c4892091071e0d08499030f031c01f815d0e2e079c562810b239d05fe877882e82ab005486b95fb0e3904f656085a5159504e612782551ce904c644b8eba824b093c726411b8c7e434a080d40f2b1a416a06cc7251eb1035e2e481390bcd032e392954a80ef060c65240718c563a7a014cef71cc61914771402785fe42c2011c17d02d6357200ec4832a810056038801500ee0ee41db87230e9e049400e856f00460c4c013868d11ce23cc5ef8363157619b435787011142222408080d6804f005403b874f11e6008c00e8723004e230401488a11112212c91d4029824a0d8c011801d0ade005403b874f0e46239c5ef88c70b361c0491d865b110a21542bb91af038d009e092833f1181008e00a80770eb223aa00ec01500ee1d6447588e7003a23840118027024a01dc1dc83b717621b14336868917ad009e011801500ee1d3c1fc83ef0236188c0928077235e2ec2011c01500ee1d3c092868d07720edc33686c5027a1abc39183b50046221444f88f306b61c040f888be804701dc34683b9076e19b4372812506261c8c34c86751f66234200ec01500ee1d3c2c9802311c1005606c8029004e005400e9413012e01dcaae80cb11824094b0680791749032e06588cb00ee05fc0aa8681026105fe19f817e8263032c46580770772)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x472a005c1eb001648a43a787111ca1002e02683b117fe30b401c918702461e647a785cf0016207c62580bd288e304c2db8c4483370a541f4819b08ee1c1439583e9033611dc01f842f07760f749178ea70c7a2a9223bd061080a11dc74e46f19a524a345f7419b852a1cac044842f077603043aa819b0de20f746938a0328a22c121f4c3e91c923ef470a87550ebe4d2a3c4c42f07760f74394c26d04a228c21f4c729052a10147dd819b032a3854949881f0ebe343c6e083e91ca21dee215938e8ebf192c41387e90ebd1d763ae87798eb638523aed1f118591d6e325875e85d7343c1758bee852b1d743ad82950ef218f4395813f029a2b023bcc75d052a3a9a3aec03f245e1d723b3c25517211d7e12893928ebb1d6c14a8e490c96013404f840504a216a4a00475b852a1d563958ea4852b1ca414a872b0eaa0a5474e47578a3202b23aac63d027e15645604753a46a393a378c19b025a10bc1dd8752852b1ca414a804d0e524b6420293392992385494995fd155a472440f81ad1e9e461c37885d3238e399214ac03f245e48d414a943518590a5602692d9080a0a543aa8c3a852b191c736804d080a174c1fb8295288e30dc3aac255006649fc3ef4295903e208c7a782950f063e341f891f1035a4aec61b81bf18211ca604483bb0e511d4e1ec88b68e9f17f417c944726da145c3a694331c951d362e9842707ee0a54736877f1ee51a1e2858d3a8af7109c2ed86870de615ec92547498c0e391a3a3d3dd288d176e21385da8e7f1274200473ba3ba3a8a39cd4ff1bbd1cde8648eaa8e671a64724472f8d3239aa395c0890776164c394cfbd01811c460238d2b1eaa3dca385c42923211c266248d851bba481c7574707870249aa382c0751a71176e24e85db08011bc66e792bd1ced1b960268c4b1bbe4f1c94c95fd104606b47588783093e47b495d8d868d53470c41044498242324218ac3270629030666180298052385435480c10892013435ad5fd1d31112670a80c10892177c35a886d0dc911260608e150892013404f8e991d3a144c0dd95a90f361e743c1907b0de2310499c8e47214e54040be8dd5038e35f2378cf7323da391c6be827f257d112674e8d2105163a6a060ce150e0a1bc42248c41278a03046ea4449880a11241ad95871d41048e09191868e0b1c141068061010616042ed842f07b63484866870103ba375419e86d48e0b1bc438280830b621ad2382c6991c8d1bc604185b11d391bae3da8f7d2b891b9634c80330de21bac38086e48dd734943758ce88e033fd488a46f19ada392c375c1210a262ba2372c0330dca144c9b78ae9104204843da951b1aad1b960238d811bb247b43d282b68dc335b46e092071c951b561998a788d830ccc8ba46a985ae3a7c9148e9f0d52177c35acc41041a541a354c42f0d32348405d8e468d3300cc93442d780520b5c74f804d050d0b5e34c86a91a7e10bc35a807505ad1ad6141917118c51aa669f842f1e1202ec11d8e6880df01bc15b46998d521ad413f8e15188234849e281090d311aa635a8e1504fe3a7c43686a90f023df435746bf8a261eca35ad1710d6a19a621786688d6b310470a92bf0d521e047be8e9f0d5f3dbc72346ab9d3e35f43b68dd48d53011c7b991ed1ae11a9e1c5900c821300ec0419247085221b40279083056642ac17e823d021201e234ecc4d185a18d458e46999d323a7c72394e11ba919a669080bb1d3d17862498429080117763958ace89cb00e43b6447f85ca04845e642678f020b94ada402984ce00a466143878dbe06142ee43258c821b5ca1093fa83db06b4a5141b9ab4e437a014ce9d1c2a3a5c28c8029080a0c942728185070e18ac0f68e990dbe127c23f81b91af9139670a8325009a17846ea438789ca4fea192c387064a19762e694ec864b0c94030844b041a343a23fc195018e48fc507444b80ea48c47254325880a0ec432e807508fe370424183251ca2112c98b465d880a0ec4a7f8cfa88ff10141d880751b82392c24484292106112e146925e870f101489642f584be4882091c28f1efd047e1c59393175a07fa060c0c11f1d01a603a8e490c8a01a49f78ea880d34c5c1469241292210d2014ce15005211fc03481b7188d01a66238e150a3210142178047278e19a40198821103e208c4148ae910121e0c3e381210246047c98e806904960bd41d88d4d1cf202ec78d842b219a06b40c2938f001607f42258387251511fe77a80299c2a00a432e81b7188107b6ad4922b21d106e6202847f26d906de9e3881f1e9e3d64404940f0466101498e88230f06208483c9299036e06e402695fd0a3200cc9a691ef04a607b479d465d9c2a00a432e8c4086bf1b7c1af46978dbe41aa32ec047278e208441187831d3a19a4019806900ce094c125811f05eb3df417a82ef8c560bba2bbc19508e3031c38b856a805338540148c5d009a101477b95fd0892561ca1e936d0a123be477984271df61c341a083fb09fa140c23781ad263a3fec7c64449809a57f40198405103e208c7a788090f063d649f093a5281e4c749a6823304a61f1442d883308e21974224952b0aed08ae09087f2805338540148c431a723bdc21786972b0e19cc1158efa8d2f10bc05d8033008e0af441088231efa1e0c034806704a6092c08f82f48053317421786970f06208c01488928d2f) (ReplayFast.packedGroup 6 0xebc728833327da2f2a22ecf8f090e1e6c725880d0b624fc4728445386c2047c0338e4f0336019c6b68147010630b491686e10b62394208fc36103d6047a1b0ce1506c205c40a3819f213210bc1dd83e987b6280a1b0c19b028e019c70a8d85256235b208fc3bb01120302033c067077602240148405023e191421a88270fd21de208fc11f00ce018421783bb011200a42c983dd04ae0af4030859304da28c208fc3611826377401d8067077602240148e15057a051c04183e919f6013c8f583af02ca047c28981091bb1047e325939f104e20a43f487c7023d0fa60268f7b08a637642d88dde86c3019c1b083bb011200a470a864b04a2123a1b0c36100ce051c0cd8bff19d245c41dd80890052192c15e819b080a0a0c1d7885d1b0d0d8603383bb1c2a022424680c080cf0d840a390990f5a0d840a3909903360fa403384050c8a10d441187830e990fa62028361028e067c84c83b10c8a10d4410900f103e1734a8894b10da6406c6224361897e37dc25f814721320af421783bb06c2164c32583dd04da304c12b8b7086c30d84133814707d212fc84c819b1abe0a2c2a143e986c2051c0cf84bf08ba00c4a198d0515aa093c9e7864d1a110d860a3819f097e42640418c1f06c2308414583e8897f12fc0a3842f2132164c1dd83dd057a164c39444bf897e02f40a390990cea196c82f802d174e312233cc171141519d625f8147033e426415e842f0776196c33a828b04ce312c56a869c8ceb0f740b88a028cb712fc0a3865b017a426401c8ba717e912fe0cd8d85028e117484c819b085e0eec25f85438a863dcc3c08f7d1ede361a25fd099051645241ee90150da911760a3819f2132066c202845d0ef633d46798ad50f0633e4411864d086911760a39099033612fc22e94330a870d8460644bfa866302a22ec147033e42640cd80830b62461c3cd8f4f0f06207c22e95b90a223dcc6048ad5181d123e01c939305ca0ccc9f687e6891b3e3c7a7881f26950fe62ed887880cf00c402385cd080a0ec4976864507f2208440f882325ae4d0c245848f091a403c40487830a86544498e80670cf22b6a1b5c77307d64f221a9c2e500720ccc2b9912909020cd43b78a6300860bc495386650cc212920a3c36b033635fc6eb83bb028e385404480c106a608cc6214353808e481c846922d23da3a8c6918ea90efe1e0c21488091046503ca0d82070ade3a9c9268eaa828f0dac6eb819b1afe10141d8814706a619d403a84bf1a4519d61b5819b1afe375c0a38353080a0ec472483f90c0e122c39d8d2286a702f4753933923d639240b282e5066600e432d8d2323ba3a8c245814f0f761f3c3ba87fb044e0d4c13a414786d6375c0cd8d7f188619d43998031008e10141d8928d109a051c7528d23104246d4a1e8ea88e670dac3998c428ceb066c1b58d7f0062011c6eb83b11d4e19d413f876d06663aa43d88a408ceb066c1b58d7f0062375c05e8ba71c910e26202875686d737541b58405076253fc74e436b86d60e2413f9339033610bc1dd8d57182619d470a82e50f7e0f746ed8a6704aa4f0451847bfa9761f121c4c36b0f7e10bc99c83bb0b260f741c447bf86d609fc0cd8089077603043df922f005a122413f933907621f54023876e8fab311ca5d82e50f8b579c51f47bf86660d745208d870f633f1497446758062146433a47898b261e221b5ce4706d6375234ccbef0d3234a21b5c36b080a02f43d88821086a00e405e833325ea0b943dd87cf0eea52923d8c7b525e91eb634c8c128cb702f402683b1230e111c3cc43f98c8a549c21a436b83360dac1fc8d6d0336355c04483bb0182101470a9293103e066c32584050cb51e969278d848cb7217432d477b9ee62faa3a6cf7317fd0fe61b583f90336355c244819b0e9a208440f91c30cb51d36a238d9b0d534774690465b9b0e1dec67443f9833635c41b583f903363564244865b0d524dd232dc19b080a2ffc32d84350c9a3dcc3bf8809281e15bc0cd8ced1b4245b46d1445d9ee6301a1fcc19b1b36066ca2388230f060fe40238bfe87f3066caed8c0286d7066c202836b1c2a4a4c8e4881f234a35521b5c19b06d648d46b643f787f2511a1b5c36b033635b4303804d03360fdc22e8d6c87ef066c3a68f4f103e511c6cf819b1ada366c8f58165076e0fda3a6c19b230e35b21b5c1eb06d61d3434c819b1ae11d360cd851f17f90dae0cd836b1b0a10143a687a5053a10d23d2c19b0c7235c23a6c19b05f2511c9b685171b42066c3a68d9a86d7066c6014233807607060d28096820f3e347ac933d16520dac1198107038220c43df476f82e202f4199876f0f6e42b23d0c24f1b99121e02684868eab369499c8c0487ef358409183f707d60fbc6b1419b90da066a3a7c16b0e5706c47c783330e231bac3cc47058fd2144c413939e88ef06c4199816b2b89114e8fc85131e9e207c9cf43e997da30848c38ad50b623d3c6118c1d103e19345a9436381120eec060819b080a0ec4005945106c6011c1f4823b1ada3704018876c87d3011ca2883b107d235b46e0803127e90fa6a2883e904cf00c47b9824f04cd0fa66c38d571ee610ac9c7877e86c751445ff8c2d1826062c01c82e509120d8caa08c4a86c751446099129066a0ccc1b18a6313fe511c21984532a86311428492c88017002c69042958322)) (q (ReplayFast.packedGroup 6 0x57c06c83bb029a385404480c123d6019c0988701013a1bc2098c49923d606dc0e4879b1f1a06b40ae8011151e04c462441c98f0620349f88d872b82312a0dbc09d1d39057e005819900cd03661dd8089029a03042ef80d900ce00a400591eb085e1bc438080bb251a312a06cc00b01b2019a0a6c00b0336019c081d05d002203be24c915e815b2b1c19b40298016019c9e2802901de019c0cd80890776040ca288e15018235b4616922d1ca100a6033800b278a03bc056800b00ce12640af80ef185a393c01480ad01de0534033415f8ae634520a6d4511a2903be0058067278a02b40338089077603bc3c480c081df066ca2880ef19d1040e0568d2081df099c5fa40ad8016022402680ad0bbe040c0a680ef21320b5c96c8e5081df0534081800b00ce066405685df0336022421783bb01de38540af82d681df0eec0058067015a040c0cc849923b639b40db8e4b033203ba0dbc14d013e002c0338499010610bc1dd84cb0a2210b420085c72b72013420283b11042207c7a788090146135c594414d8206019c05685b71c96002c0a6909905390536081800b00ce06640cd8089085e0eec0a68e150182057e2c98d6d07ba05f4501414d8016019c0cc80ad0932476c2db8103080a0534725800b033212648ed8e6d0a2256e20a6c04d103e3d3c40480a3014a4cf40d6828d0ade057c3f6861e820748d40058067033202b424c83bb011203048ed909905da1934a198c66815b040c734800b015a42641dd8089246a0302081c00b015a42641f440ad9d3a02b400580670332036624c8a65035a0574008923c815b066c3a48d851cd20eec04480c100ce002c041943316fe31ec05680d918e503be998852703924c3408995f481b310146318f730062093c3bf87831722202441186d8815b4cc42c085270392044c81540698906142c9f593b08017066c00580ad01de01a406c933900ea351c677941b0ab200e408140d980d203bc2c980ad0016019c21783bb1a4651441ee80d90d0a19ca06cc593027e05345504069815a3924033800b015a03bc69181b7080a51440348ea7074a48c470a865101b23a8a0dbc0ad01de164c13681b31c9210bc2c983bb02830f743258b7081b3144c9cf40ad8016101421780d9057a03bc2c981411c2a1464949882110461e0c8f881b700ea02ec6258685015a10e20dbcbef26722e5c1c38d28828303bc2c980d90016019c0cd94510322479c09f8b9706c228240c58cf481df002c033808907760304a288d2081b3002c033840501b203bc9b28e15252620840a083890ebe393c22583a50906470c7284141880a4a4c41387e90eb6343a077c067080a0baca288e152526209c41187e90f061d7206cc06701120eec060936500ce02241dd80c128a2002c06c83631a51036668785df0d31002e0cd80890776002c70a80c101de03647538141036e4ce415c8ea9245a310a0dbce491ef63aa20a0c0890776002c06080ef1c2a0364753804d00ce16dcafe8ea281b30134033814125b203640db86e526723aea0dbc0d9009a57f403381b71d3a16dc99c8c4481b31014949881f1e9e013496c809f01b21014949881f1e9e0134afe80670ea616dc8c38e4a8573369c44b8754853b581470a40ef81120eec00583610181002e033800b01de0d8414e40ef81de002c033829d8322479c74e40ef81de119c74f40ef80ce06440cd80ef1d2e17f40f58067028217343a3829d097e207a14ec06705724d94622911f189903be74b80330bfa07ac026840507620be4219850921f23df46be85cd249e111c13d8481244d002e005836106a203bc00584531cc607ac397829d2879114e1a880ef0016398c2fe806703d60be415c944708a503be1a8800b0bbe019c0c88c2d050603ba229ce6d223e392a1a8c60700170d440058453091e225c72844bf9e9e202408343518016114c74e8067033616dc2478d6d006250d47248e4b06a2511a247c64b2869114e005806726ca48d4616400b88a650cc72784531c92018404f819b0015114e033936518920d8c621411fa0ba003488a8cfa80cf019c6ea402981120eec946802880cf019c08f81eb07d302241dd802906c3506c1adc8210533403c0a3c5cd099d019e0338147077638540cf842f213205c41f440679c2a0d6c0a3811f0bbe019c0cd8405076235b482e800d19d241d488a8d810916361c3d2829886b7051c70a819f2132047c2ef819b080a41740168bff06c23604293901b06b643e4369900f2ad2361a1adc19f01060d6a1b0c04d0bbe10141d8848b23521e943cc435ba466109c1ad86092035047e0338361091e047c030874f0871081e2378316823f12fc2478453023e0d840f58147085e150c103861b245a3aea103c14706c2047c24784bf0a86059c229819b080a0ec432d804723da1dfc3c1880910464c74103846f1d7a0c5c384465b817a2fec88a90cd008606b401c86c08a87059c05e8f8f211a121c3cd8f4f18e6203440f93f11652081c63d846f062e31f225fc48f08a6047c1b0819b097e302c03a91eb19ea059439544bf83d6066c21784bf19ea02ec6d791f1219a1e040b58333035a1baa25fcf8f14f61e6a247c45304fe4ce408f8593085e0eec1ee8a44891b48b4695445d97d64b6c67b445380ce393c1b0806708a6051c0b5811f03d6066c0418d6d017a00e4172845d1a1e) (ReplayFast.packedGroup 6 0x43e74d8d7d08723a82062c5d315e24bf421180550182126c29680d90e1a156c7b38b1f0402043c28040c18ba62bc4211845f0bea1b8c02ec459094a11541e3400f9d1634842d680c1001e2e1c97e805d018a16c40e98335050235444a240c5818a376c5918ead26fe4b8a062ce99091a186c01b8afd0a223a8202eccc9193632e4128805d198e16c40e981c880bb192c20581bf004b0a3c93b400f8b5a03040078025170e582c07a8cc301161e2c74c8f2d1ba9003e21180550ba616c40e9801f001e0084062812b039a0172062cb3f13925694acd8246804b108c02a803d025a06748678b3f04b6473c00f8025018a152a060c5ad198617ec690821d25fa3a5c74d8037011a1e2c6ea8e47031a3cb47d280c11d320a3406c8ea0843b4bf402a85d3043a375c752803725c605d43c58f2d1d4616f4306421d9d36192401e812d219e2cfc12d821d006e182210ec40b043a00dc80c421d874214242858383043a444474c4649806e2a4c045878b1e9635f49b08dd48c37192c5a745fb998616b497e85fb1a4200dc74d860d9d2e182675085170c8e2bf22fdd11f006e02343c688211d2e179ea238e9883930a0419a81c88ba30a042fd45bd87fa21fa2d6c4631cf915762318ec0872f101c2058d2e821b013ca7482ff021a09ac8a1438385521c3c1cb83828ab714b421385d310fe1c3458f824317860ac22abc5d3084e495c200454b825a00f499382150bce1c1c8cc4543a9120d4438e8b4a81df064c07744318db64fac28b8647086115062de826a8a4f0cccae18b8c86d712642b9413380720ccc3b780bd06d502061328f6b010243dc09581331e9a566c2a044f79c4e3bac1158d9489af1454a6843b5882201341da44d1890e3cb4001918e899b152c91285be898f174c20084590d861b242fa85ad0c3912fe17886930dde131a258c333092f0f745b243afa1320eba248c3a9142902e605c92ae840706ec101448f8aaa0a72246c28129bd034e12793b91eaa034c3cd44678bb619da069c0d300c9033e067857288cb35ec61f8e1327a63a3a1dac1b10769118e0058e8a88bf5224229445d8a1e2e0222cc4a5073a116401544538caa129433285688897021c063802a887309440c58313071a424c329442dab1e1882126c5f50b12093437943e98a1e1eca189c64906250f061ee8a30877f28dc51a85a114710d1e1a38a3a87131a2c2c486f2868f28ac1a38a2c819f10ac042804f262e418c01d91eb055a055c0d291dd03960e740158459019d0d8e1b18c3e870f16dc38e81d72c2a00640ad4363849e095472f40bf849e02fa1a8c3011fa23fa2193c64d1e250c6661a864b18d50c365438e9e85f3474c20042b98c963c1212ecbe51f55081e232846283db175c39f406788560b2414681ed1e5d002e005806683930ccc4a2416f838a4cb2005c00b21ce072401b816e8393002c202819b1c8d05be0b7820c833700dc32594828297052c7c64107892e1002005c00b00cd03463c594088017002c74d40298a2e190457e400b81a2002ca5b8106801700a400580d11d2e00dc202808d18821e2c3c68f4f10423d64146819b286238520cdd1351d42145c80c410188520974131831881a3002c01480d11d2e52cc10640d19c2a08346908e9701a246d474f40d1808e00dc20283b10bfa173c80c84cd0e8e14240688e99061a1aaa005ce9b0202385401b8029001602343c58f4f0392177c103804d2b52066c118c2871d3d081e33483151a41072670a8037011a1e34410878b1e9e1e4c28284a7080a0ec474e82771d42081c02691f72b523e346ea8e99035a41a43ff8d7d03923a7a103c037080a02343c688211d3a09dc750878b101208c41a8820d1d32081c98e4231a1520232080ce9b020200dc0b7c405203202343c58f4f1f1a202459484d12906323474c83bf1d3d041e0268037080a0ec4046901929061e2c6468f4f10123e3459484d10956041c0b790fc820300a40808d21064e0eec118804703d600dc20283b12032142474f9105099a03443554231864e01d42178c4b07b62a9431a8c4d07422b5437685330d3e2a2c0ce8aa705e20d345334105aabe33ea080c029020a08c417c91b5080a040478486351e1614cc8828df706c2202415c931d091611bc81a8efe86c31e2c9714101808e00dc15e840502010d4674e860d1d3d08c68da82bd087201d43068c64820b00a41068047006e0af42028d3f02034b8c306810123721e4c3c5878f0462041217cc03724f90ae61d882b885db02f424342eb8a6e2ae216bc2811f010ae63d18809078107269a395672ad21acc2ab855b09221daa014c06700524b8c3c987750d5d00a674f8e4700ce002c2028029006e072474d831509ee3a720e4c02900ce46ac62092e30f1a20842028e9703923a648ee92931c29072603381c925c500a60148d20853b174c8ca42778c8257fa133c03704ea09dc35d83eb0ba24e24258867b08be2054429855d2439072680b9446836f1934a2d419b9d323a7401b85b723ee37520afc6410a222bf2014c0291c8d05360c695b082633bf478380d98ba621fa060c0370c9a145c57e40298052019e0058cc28053469c971400b82be03640a68029085e06dc00580bb013609fc75d400b836e066c005802902be03641dd814d1c2a022406091eb00ce04c45f7848d08b906de0cd800b0052))) (q (q (ReplayFast.packedGroup 6 0x28c0b780a30262174c2118b87017e164c82783150afe2c7c7f486fb05ea005c0108ce7079e11bc27d81050616331c6428c9b080e0ccc0a84105851a00cc23185d30bfa10b446f88af118608b411b85791166216c127825306ce408464140bf817e041409880a3080e2e1c0198cc904aa3214b0b8c9a817f003c05193e3017e335c1368cb9021b192c1f08b70820b04140518131001e32146648cc704aa0e742aa9260820b028c09880850b623352051c5ad0262174c2118b870146041412584cb021a413c2bf8b1f1fd20bd400b82b1079e08dc27d88b3115e093ca9f410d880e0b5c5c384070066416c08690190f160a742888f4f1a9e4dac704424b8262028c082842308c6174c2fe824b0b26413c2bf8b1f1fd20bd400b88df19ce230c15883cf045a08dc27d8579116622bc42d824f04a6343c1b38a7085eb174c20085970cbe0a72125c1310146003c082826d0496095445985b1206e0b5a125d0110b623bf2082c13101460414203824b05af095401994830ee2123c30d424b862a0b5c086c555024a1dc2082c13101460c5404285b11dfa016c2118e4b242e3e92051cb8700664f8c051810d209e0a3482d878b1e9e4f34082410d8bfa092c12a810d04aa101c01994830ee2191c2aa829d1a85092e20382bd0066177c82d948320321e2c3c785111e9e1e0c32788731a7a4f349a691ef285e094c125851a8147003c9f182f50b62005c010830b073a155417a85b1002e0084185928901450e0e1ce85b1002e124c21185d324d61884389858507061bbc34783e1098213b4878439d8b62008400b85d30bea1bbc37395d9070719b4239831387c243c2185c423209e15fc1548b1f05e60f3c3898f272b3611cc7f885bf0cfa4132051c493084616c45c385d320b61e2c3c68f4f104234f4205804515c64db49e680a30a120a340d6850301b2188427f8fff0dee0f0c4cf89770e863eba17ad2e30f1e1e0c5c3803305ea09549a68d2485eb4b8c3c58f4f0f261dd40198d25279a0a348278e010a4e12aa098c1311d2d0b261fe8c128263003c0988c4083a34b5461241c98c9628da098c13104aa330c08681c91a4104c666185ad0262142c0e88e9a84d7093c08641318392330c2d6842304d6145c098857f163e0e7474c4131806e34f42058131051a475c84f426b8b5a072466181d11a7a00dc205901883a30bd482741c9998616b400781d104d60b249f181c918650b26241850b0592003c63042c9880e016c211857f163e0f3c37d846f1ff210ca135c5ad19860744285831283a3330c2d6800f061609ac9f18c5f25e60a3416485190a2e07442bf8c2922da319a0e8c1d118550b2601b82c925c509ae18585ad08464f8c1c185190a2e3a64135857f163e0e763868ea084d738c40e8c1d11e0e09ac43e43838b5a330c189c2f525e50c2e2d68cc327c64bcc1468fa51c8d0bd6146803720b60b2680c82c90f250b4e23784dc85930f948b542ad831656c213ac00f17d109ae1409256839b0a340e68ec884cf0b4c9a7410d808a46e203bc04500ed033e02287de80cf06fc285929c801f3a2c007846300ce01d413583af019e3ef470a810d04ce3a6a135d317055a01d41d780cf0856492401d83a5009e021491082f52c02131a133d317051a192c12882c90fd2209c4328e96821b01d40868e4325fa3932086c075074a0ebc8f58165019e3ef470a9317055a0a348d081ad0ae610ac924803b009e164c910810d1b823924135832b0646096c83884812a4a13e42188e6c84b72974058424780ea391a033ccc30b5a019c007824704b64bf474d425ba9e63e92123c037009e01d42158fab07fa37020e6c0d91da105be2318ccc80cf05bc007836b00ea118c2ef806703b2429414681cd25fa091c6648ea525c614640c187930f221f3c3ba883b04ce09d46558d82848f391c32582511f4a2ad41648cc507ca0c4a0e6c36b0bbe39fc65f8e430a32060ca048fa50f261e443e787751076099c13a8cab1af1019e0b7800f06d6013c03a85ad25fa019c6648ead04b63a92033c36b039a192c1288b0306d60734128864b0ba633146638519080e120c9d88827103e1fa440c8066839b392c724825b197105be007816f1c290726325949725c503160b681b1082a143c0129500801f003c74540258f861f043da8f4f2681003e69085ad039a020c99c92fd001e03145c385b1004a07247268ddb1d5a0c2c0b585131e5a1f04a7c41c9810616c45c38247070606c41ce81c9103d0e763258b1087073764382875a848f4ce472340258816386c7068e1904a2192c1018024818b102c0e693390b5a4bf40078e15018a3a947268519048e376c0d8956c848f146497e93391c9a16dc75681bb030a429c83d88252861031600781cd1c2a4ce41238dd51d2e391c28c80c48627414c9fd4247839a4ce400785ad1c2a174c0418af1084616dca678247104e207c3f48f4f10320c4c3ad8e4a8627102c24081bb26ae138414686fb24d5091e2f3939f1c91073669085ad048e2e1c0e68cc325c61e4c3c587751e9611dc6ea4247848e348212dc037080e4b52123ce97039a1af4661421d80420e720e6c00f1c2907267a7828f26ad04ae28e85131dbd043e17e83a2818b192c592400f801e00ec8f594c921324d9499c80830b5a4bf40628e47021e375c7528eab0b52094418995170fc9) (ReplayFast.packedGroup 6 0x1ba4163867f236d04e61c5842b030a1464259883d107e1fa43e382c7216e429a092ce571cb206149b790b306c9030602e801708c61a14007826d07ba4e54721405d801e08b400b80c10b6e049402f805d0b6e020c8f48481188630cc09c822104a20914626422197f2307c63c81c982f20fba092c00f002e030404191e90b6e016c12983e114d64df2060c00f045a005c09280c100be09b402e8c33044205be12881c880bf020c8f484230ba6017a060c125045a005c0608131810647a425084a30846174c2bf95791fe205bc2fa40c1824a0174116800f185a005c1f08131032203046348537189a19345e240c188460da4136808323d2174c2168585236e1ba495195c7018208961288c46826314e40988a9e84432fe46388115183d06ce7ff88e9066d05be3748221236d04960928017010647a402d8253001e0f849be83791149049600b800f024a004e04191e90942128c21185d3209e15fc7f882af258e17d458f833704ea004c1c34125a8a204c429c83e1153d004e04191e904ea174c2f986e9002503065b88b6b16162dd4257831880cf155c126405d845a0494060805d002e020c8f484810846003c2e9836f0272017c13683e100ce1bdc5b98b7116ca186c1648faf0a2e1cb45b684f116ed04e621185d3010647a424d85db01b21c3430e8b2d0b0a0ac433683710dd21d2c3b14067849e06cc12a87a11cda05e41f78d1880c71f3c3d3806280bb0304092822d002e020c8f484230ba6017c21185d3018204941168017010647a4007845f0bea1624252845500ba0034189405d810647a421185d300ba017e827857f04a60904216405d810647a421185d304da117c2fa858900ba017c21683c51462093c0d982550f4204e40338d1880bb108c02e4131a072142c31240c1801e08b400b808323d2049402d825304da092c060938502dd030604191e900b6094c21185d308be03042fa92c7012616247e284a50cca0bc41128131145a0d14515422593fa282411289f884a7108c2bf8b1f079e1b2427a424b802e00fc7de8125045a003c060816fa9ee0cd40b7824a849b17dc7f194c4849709b419383a9146e28bc516861b0da23eba0b7c017010647a4211800f0ba61c3458f858508ce1ba42fa86830ec2139c50c40c180b6020c8f484230ba6117c060824c8263093c12a813082b300fc0ca8094824b005c116808323d21284251800f024a05647f8826d02de092c344868f064e094c69194331c91094e1f08b75095e2daa125c16f002e020c8f48159045a46dc2a3808323d2127c21185d3094210b411cc30508f20f1a0b7c00f045a005c04191e9094612840ac8ff104da0494a2882530d121a4434790bd064e05bc12582d70c9608e216bc1851c19094e00b800f010647a425184a102b23fc453991b68497385c0be8d7e82b3005c11681250846174c04191e9093e003c2fa8159044246dc374868b0d1a0e9cac4826d064e05bc30d8b7916c2036c6bf8d6d048a36220b7cea50316360a0acc5d3002e17d40b2808323d2127c1168423001e514400986e90d161a341d382d70a7a0ea4136815904aa186c5b4834b16c105661d48131049e056478982c905ed05667208b5f06962d9a098ce71031635da092c4230ba6005c04191e90942128c24f800f024a17dca628ff10d121b4c8db8a7302dd04962e98017010647a4250849f045a003c0928253026209b42f9830b0b0a46dc348868f217a0c9c1258159068d092e193824b080e23fc5878b0706ce192c1728d6c86cf00cc6938e4d1b0601140694327849e0954726430b884610b41828b7b078d094e09280170846174c04191e9093e08b400785f5044246dc374868d2b1209b412981910a7a0c2c78883ff1c410c2e5348a33044a2ada129cb190c363ae43268e4c8443108c2c28553044210b2092c017010647a424f822d0846003c2e9945104ea094c2f980130dd21a3429e812505af413c2bf82af21ae2c7a092c26d1632186c1648e41024a2c32164c61b064e39c2009d1b70b0a154c009809684a7005c04191e904ea174c116800f0bea04c41368253036639249aa8ea484eb055c4524253893e15540198a73236e1a4434790bd0496511c41087c92b2a48746c1424b9d5a392c09c9354845b005c007822d23ce059404184230ba609fc8f494c50b1217dc34486f30aae1a141258c4517de310c1fb8c12849753142fb8689032206540ab82f1188a2fbc6128bff03760b945ab422d802e479c0b280170106108c2e9827f23d253142c485f70d121bcc2ab86d30d0a12040b784a508aa092c827857f051a0f3c021822d26ce3d3c74b881f0bcd08b61168d228497005c04191e90846174c13f94c50b1217dc34486f30aae1a14369816f08bd08b634384b310762094a238d2482df174c25091b71fe2151c310828d02de102c02280a50f321e6c83c87830fbe3ab41b28ea482df348c6928a8906c905461c092e6826315842af91b723d1041651f8a41067e290a00bc0171d1502fe36d82a1071e06b480083548147118c0078c4e804306ec0c084d6802f003c2318017189e008400b82748043005c098800f006e0084827828d170e028a010c021006e04c400b800f017e31145c3808d0f1630645fa81751e5902fe5c382c90705028eaaf8c12804304c400b800f010a4f8c2d88c45080e311c0cd8c2c802f)) (q (ReplayFast.packedGroup 6 0x11414342f5801e3b9a179ce8b001e0bcc0078511275a3a7c31a8afa85e7349475882e18efa4b8a16bc5cf05363d1416ad3d90c210b2631a947885833aa49718f9102990afe20b85cf05364512158d36b281a4cda14ec04505364d9a145c5d50b2109d60178c3e83d3526c13a8b4103d109d654b82bf14b5099e0988335010e1002060d5210181094e1f89578849b05b41da40c589120312125c28b0629040e0c88102848b10841794241880a0e5a11ac62d0d7108b618294c284430fcc30b42039f82017a0f4c2c114a9053e33186670de5050652582351499017e16a805e8027004c0a0814f2bae38a2009c013101e38aa0a7c5150a1a389a0a0c51d1c82144471c413d9d1a1434747412b95222ae439a8abe824b2a5c54183431599043654b85dd1599024e049810d0e8a1cd4569410d95961cc456740d38a2e144475140c19ffe23a419a40a38702055204ec0c7236e0582049ca9715321cb454e4067877e04f42d385a31585017e59682b10c45017692c852106860d34531401787020df431140139e22136a007c05d0aba005c04185d30846004c007857f163e3fa417a400f80ba003c00b801304420d8c13685d328d6020c2d891e900ce305c62d8c3100be2fcc0df836f21762d541478b5d19620df40f483c680bf01740078067002e004c11085d328d6305c1b1826d010616c48f4836f21762d6c02f8b0902d605c46138fbd1801017e0cf805e80cf00cc00b808323d2174c009946b06de0174007822106c609b42408dd305c2019c6bd82e5017a05c41139363029d019e7de81a10482384a02fc05b0846020c04980b30162096c2f481172606088a009c01700ce027404191e90026094c02d805e8027020c8f4849f0025027600b808323d2108c033857f163e1b242e9800f04fe3e04974824d0ea2170ca8182de80cf003c02e8c59002e020c8f4809d001e019c1b7805d06c609b41708a2c813b017404e80671c8a50cc68f409d802e020c8f4805d001e019ca28849f06c64ffc7478e451d1a384c6bd81850a1e0e2c090878480cf005c041842304fe4ba42c48f8123d2019c229801723ce019c02e8685001e064404e827f02b20114019846509ed027668f805d801e028c2318c4f00ba005c06080a308c60a2c04e8e432866347204ec28b010616c4958809d04fe3854a6f92bf025608b4086820325390306051800f08c630f40078463002e017405180c104da020c2d88033024a034c122825502820e5c72c8dc32c2e3442122ced91bce34c408a8e5a81a7118c0518017010601742d88125072e00cc00780c104da12640cc80d304aa050472c8d11274e4d3470a878323b6208c5a88e6c81a7066424c803304da34c472d8045049e21b46c784bf05ca24a40694125801e118c00b805d01460304136836b0ae60dbc0928255096201741b580a308c63742092c0170ae601741b5836f001e118c05180c104da379c72d8333049e125a060c0830b624ac4342809d04fe4ba470a81e129be4afc09580c118a630545f881bf0249030601980c104aa08b49d3810d99d6481c67e40a3802e020c02e85b1084647a424a810d0146169414e424182d62c220b7c17113fd043600b805d001e0434110826d010647a42e9946b0b620dbc120822102de30ca120cc71183e30e419986bf18563ef40cf89ff02e2302209cc33316c5043600b808323d2174c02e946b06de003c110826d0482095408681391b81090604191e90ba651ac1b7822104da0c9c3378a2c8443020c8f484230b62174c13f92e929be42e42c2957882631b3c19b4013802604c402f4013810647a402d801304a5073602294028393048402291fe81833b646f392071b1d028e21185d30afe55e202ec05d0182028a092cc151f8a2d62060c05d08c639fc00b81cd00ce174c04184270802126c24085db0b6e00cc060805d08c604947f885f50af61ba4110840b008a072412782408393370c0e48e6c84433444699824f0a2e0e343269056824b005c0e680670106176c2db80c100ba003c2318d1d067650cc09240678ba6020c21384010bb609fc03341cd8182017423181cd1cfe118c68e822104ce390a120c28f24e9088669794331cb10736231805d1cfe005c13f8f8125d21a24369846300ba030411081cd1c2a3ef41788a3f05ca35e20e6c397030a14640e6822d9a5e4a7c6f24221802e09fc97486d308c60174060822127363852110c397030a146474081cda88620ec57340c1802e15cc06085b706de126c04185db08c60174342800f0ba607346288c2f182a0ccc0bc82211fe217d42bd86e918ae145c1c6864d17722edc8018b208443088461741259b860ccc09241cd88c6017473f822d049e118c00b805d0d0a030401985730936020c2ed8481001e174c1208ff10bea1b4c2bd86e9039a38547de92a7001a010c04b81652bb61e043c190790f92208ca8a94a71b21073612784cb030a0e2c28c84b3107a1fa49c982c70c9a0732120c26d078108b6231801700ba1a1472a422184da31541288a2c82730ccc516412584da396c12a8a2c8183118c02e8e7f08c6005c02e86850182390c0928e151f7a37446bc83e706a5049674086bf1ba10306231805d001e313c02e801728a238542b984a10946118c34284810ba603047f885f50da60494127838b02723b4c289905726de19344138ed70fd2) (q (ReplayFast.packedGroup 6 0x1d82160c00b197d09be9d8826f104101de20a8076856330fc68f94451c2501de017807684f3108c0d94275a1c211f2137c8e5249d03f681494a901f908d60dd883883ff05f456b40b99efa111c05c931e83f354b462c41cf851a093c19c4049904e012440f40d38526552a037c03b07aa2262024c0490fd221bc11a40238716294c43387eb212900862ac82510c7e00dc947401380260084057800f00463bbc7148e5d0c6e0e4490940238042004c007827880270084057801304ea09fc95f80231c52365c1c792cd1c5205f499c8c5b0242003c7778def00de07e471481ad036234dc05d88a51d8501be03787c2804709d4009827f004202bc00780d3259a147413f92bf26721c8c1c78023039e1474005882f10521f1c0ff81fd035a09bc60e8c53036222945fb426f824235746c6929f114a33c20e7c27f2672073c005922f1dba0034137427580423b940098021001e09d4069838f0a3a331c7588181105e05fc41480350f8e3604a9794d484eb0084057800f1c5e0e3c28e8cc71d6250940bf882f005e20a462287c700ea100ca6a41cf9c0a31d494f8d4a802700847478021015e1c8c009853d001e073c78040d3815e38bc010c0210592034c057800f0e4614fc169402184ea0b2428a80d3001e3a5437e8413004209fc95f8d7b21864b346e940218e4602bc29f80d305921c8c0578515001e3a5437e8021010a02ec73d842502562afa010ccc10302347c160802084eb0b24069838f015e1c8c29e8515001e3a5416986fd062609d413f82b085a714543918e451d2a18dc1c886fd062509d60078e8d0e4614f4660818309063a5420986fd0a2a1c8c2e782d300ea30fc13a92b727121e2c3a087a3136e205c4c342d38826347c0dd829b164d0b2605780d31c490ac64878ba8825715d438c86c90801034e057812b0c9a034a137c075084a4bcc452825b05462b6417f81171e4a0b7c9be85b304dd04ae057812b01a71c8c29f80d2825704ac15880af001e18d416442cd8242538a164cccb1c3e394499c827f18964afc6c39207259a377a095c0af0e4614f406980af0e4614f4158800f0c6a101c288872319963aa470f8e51267209fc241922f1896026c487803f02ca04ac6c388d915560e1409090dc85630ac416684070a22003c1648e510dfa002c21b8e43103e016c21282d68593101c28880af001e01d416986fd0176385421b8821103e1e3440c82f300b6109416482d50c250bce61e82eb8302445a16bc2c90c26206416ac28d0ade41bc27183ce85a7387c625802f0302523a158c635059a0ac428880af001e387c72880750016312c74390db005e10946ef859f071e06046c3808b024242ba166c2cd0a22101c57d42cd8c6a02bc0078e1f1a5600840c082c1a3261f0a158c0af0e4614f409e8511039f18d455c413d801e3a7a069c511157102be0578e8f027a034c0e7800f10d202bc13cc1791cc9073e06980af027a003c0e782c10c9a0e3413c9099056109e616982791f7a067c1668c1d0cf2301a13ccca114de09e2169cce31c0a3ef40cf86791b550b06057800f01a6073c160863505a632ec6e58fbd033e19e46ba42d3815e034c0e792b119a90ac6650833300162a0c1588cce858339dc9588ce2839f02bc09e800f02f23ac46ec8e4b0c6a05d403a8c450666225454182b11d0105e69f78eb081a702bc772800f027a02bc0699451198e3ac47518635031a05e47259405202e073a0bcd451198e01d4afc8c45112a3a02069c0af1d1e003c05793ad1d62034c7518dd90db612240bc84b3224620da0e7d3ad036e3a8a0b9d4ab091637b2057ce8b02e604f4391800f0c6a0b0438f881719ca23b405781cf20de4c541ed8bcf17a21cf45dd42c9884a016c31a851108261bf4413881f0c2621bc40c856f22020f3c1f582d285830b240b942b1a02a2292057c71f11da073c057417385ea05cc09e800f0a22193416082b128a23ef40cf909905aa308433c8c0c85ab193415e8723049e41645528a37070a3ff4b0c871f01250b06288864d0e460baa158c4070c9a144457d8cda82e7003c773813d001e1444158817280c70b94245876f066605c485687bb00c61eda158c4071ca201d49588c4b199600cc80c4173801e3aa472882c1199651447de91e71bbe361c0b2833302e61ef4ad8413d85623a3c158813d05ae1bf420982f30c6e11ec2e782d51edd0bce09e82b11c890b5e17a82b1827a003c15882d705e64264758863505ee0e3418a8bf7059b093c166905326e90c5631a8293156246743f342f79a2e0a1c61b42f385ae003c78082f7062a0bcc6a2431585ee003c09e82d71e0218d4149830b856a296a17bc13d1cca0b5e16b830b027a343c16b8635080e144421b88211efa3d1216bc13d001e0b5c0078d4085af39443268407051e1132158c2b119aa04f4158800f1e02392c38192e2856304f40078511080e0ac417b82d686272f5440b8bbc8617144420382f78c6a196216bc00f027a0ac437e84071a1e18d416b42b1880e144415885111cd6193466d803715f90bce9ef92d08563346c644864d15f504f600782f32562479c99c819105ee04f47478d1f1d2a30fc1588dd285ef0bcc917802d0e46003c13f890f23ce06447de933925620bdc6928eb1050e311217bc2c9189634ac7548d871bbe011424183e70edd0bce1798cc2850f) (ReplayFast.packedGroup 6 0x229414681ad052e3d746c084831172451214bd07b104a4a4a117c2871a41085e31582ef104210249fd8e14819f033c62040398dbe00e4172818b06ca20f428287cf0eea1fec529822724820d64320822f052e1f4a0a4c4832bc1033e74f8101005205240678d21042e102c11fc5651ba9085e0c88fbd0dbe35f4172818b0c1505260a48e9f1c2a00a40678d21042e011435a42178016085c73e840b0afe17341928ea11e6e0a348199430842f28f474d41d1866649120a4ce9f020310bc16140cf885e033c625800f219a4f8c6248c3d076210140a48c4503b204020a4c42f001e31249f18c3d076210140a4865d18490526a288101a9fe304a067c42f019e3854005814903a23a1c10b90cd05564a440d681d903ba3a0c6e8810102da0b741c286df0fea15920e8d3e31d3d052670a800b085e05247438e81042e433488a82ab080e4a442e68057064a3a0c74492c505ba07440eb8f268293385428c93e302923aec13f922f007e11fc6c341499d62120c979828d275a129c21785cd228a14e446c40cfa8a2033c93c9385254e3a1c02183b1047d033ea28842f019e052410b83b1008e08fc161c00f1d3908fe6ef8fbd0266361a10bce87001e4f920a4c0cf28a205240e883b1080a46d494894ff1bb507467408dd1080e15920a4ce87275a0ec439c40cfa8a20eec9f18eb1275a377c28580cf0aca4f92067d45127c6377c452827f23ce27dc9d98b928053330c067818d28321e4c3ba8029189605247a28bee829300dc0148c4b0812002c61e82f703a100a60c694190f2220ec3c987750a0a00dc217800f18921b7c1b28c45047e2fbc014800b189a30f42e69241099e0a34623857f1e6d033e0678149042e4b8a0a4c0cf0016416c3c987751cfa57dc97940cf885e052409e80cf1d3e3a7400592e30f161e347a788211cfa0b0c69082d92799033e17a80cf21b24b8a17ad2e30f26141417a82cda43e3a6a0a4c42f0292385409e8e9d256e1e4441d81830a320b320a4c00b005e10bc0f5829127c6003c8da81491d090bdeafc88a5182606b40bb94b90b9e448211fc00b047d0b6614682d885eb0f9420584cf1a4d0b66750857f1e6e179a067cd29019e3ad2166d0eb25710ae670d86310b890a467438e1f00b61094afc8fab07fa377a11fd3e31879085e3c58f4f230a3482100c6cf0801072e929918e836f1e7cace4161a132330a07bc00b1d0102be8ef8b3901ed02a60d680a88003391c0008e8b0c9a058405791dd001e348415a931a82f302f41f3926282c3391c0008e8b039605e484c864d02c234a48ee820082c34264753864d013e102c00581b71d0a209c0ed87e902c24ff2100c7230401072e745800102f2072c32690990e4634848ee820185b214dc39190c90dea2f4a0e5c64d2132027c0e581db25fa04fc32b8ac083b71c9418541cb8016027c73f851705a905e67238e8b000219349914149a8be3a0a000c0011d4100760058d2c80030524007800123ba0ad474585ad003a391c392821714b505260a486a9000105267238e8b0c0e3a7200ec4210a5a0f541e593d508ea11cc2be8583207a08fc5cd4001812a003c000936523d600ec84c8149003a072c0bc8e471df218e4a85417982f2391a0e5c055056a229499d8201046e01e20bcce9f081237542e782910771007604a800123d6059484c94c926ca003c00e81791cde39cc6b98dc9091655c20bcce6b1caa0d746e3401d812a003c4038149000242649b280fd003a05ce0058ec6803b39f41d8835d003a37620a4c095000247ac0b2909929924d9400781791cc239746e28d6f029205cc9e54179812a003c000909929924d947738ee31b2637ac05e940a81fb002c767400199863a2c00080fd02f2066e0058e7c82f3013c1ea94bc81fb391c04a80fd00023a2c00793ad0336072c0bc419b83363ae20e5c00b039614cc37694671cfa37548df8d7c81fb000474580951c8e003c15c80fd275a085c0ed84251e922a8c0d48a0a85730b6429b8b95157100067238095001e34840008e9e842f18e415c41cb8a6604b4a4c90d1033a3f241ec91db254a085c1cc839f084a0de4a2e8b3481fb013c01e812d293243441ec842525e62294a7482370396582481e9583276603e407e83931e560f3a000c2930b9e46748bf87990001076e0058e811d0639fc6bc864b1501023e8d1808e812b0254723404b882a143c24190e9009620dc2e495e0809706ec24190e9030a20dc41f8f4f103257843e391f927c2029c27085cb03fa012c983836d03b50ac689c85ea84df383c61981211ae105861288160812b025474e4161a5fa3ad2056c1211af9025619383191d163a6413782f5056202543228e150a264ebc41388290fd21f1c166800b0c8a0a0c95f816101590b36a808c12812b0c9c17a831904de3a6404a82b082c34304146906f035a429c0be8d7c815b35e41c582cc812b066424c886d0506025400886f902c248fc0eb80ac85e71f6441042b190da0c4c70982b11af61e6417987b505ed0c4e32282f306250c9e137908505e90c66a8382f4862b38540b58dd085eb0bd4745431383c2100c50f42f78d96374a17ac64526450bce0cc828301350b5e20a848b02d60094a7c426f84de3a72000c0011ef109be1378e9685ab1b7468e426f9d32120c7458645080e09ba169c06f25fa34aa164c76906ea))))) (q (q (q (ReplayFast.packedGroup 6 0x4823800b1c86015421092fd07aa0f34728856f2742209c43780ca81fb002c16a40eb81ae018c74b8e9b085e002400090471c8e0d6c9cf40d79986035c004803b11fa066a06bc06301ad039631e86df201e43ea06bce971d3618f406b88210012018421a840b0419035e36f900f0cae17b2031c0631986541c004406380c6073c6618009010616042e393c50bb60cec8f5816500ea3854069814525fa00249e28075027e035c67d8b97066629fa06bc00923d605949e2840b01ae19bc0b88dda81af102c14c882101c9034e0058d1d039a3742031c1cf00c6330c74f800901ae066c210806f07aa4f542b78e471c2a348431584090526034c438886f0fd61e7c41382cb248607d49a240d7801203f408480d71a420a4c315943d104e1fa486040d78c5603ac06b8d0a81fb0b8c7264063801201d40e7849300c61084661808300764f1447e91eb080205942e380fd1bbe387c0e68d2a81fb002403a8801172e0a6c2e482f32879018e004807505824f1407e800b1a3a018c6e841cf82c2002200ec075003907362058172837f39540ef8eca809344940244009988207340cd8009039e06fa0e6c009037e191412781cd1a41073e9798645039d07ee30a840083bf094455441bf837e31020e6c40b0399074e386887f0c3e0fec1e184fc837f3a74004842f001e08ec74f4193808200aa0bfc499032e11c20b9c33302e306c43758799252a0014b01827a828b149418b87ff0e1a11d423981df0bb205120b7cfb92891057e041842903da07647ce921b016905161b987648267100424a846b0cc61a3c8d9411f854e4c02080c3332b6d03a66da829f1c5d033e2e680ce8013391c0048c40818306c446740b995d62bcc19f8aee80c70a6c31585c9081650f49758821103e3df47a78d6704fa051405340098336018c004810080e34b04223400980c64f8c0048d2080270bc434885be8013004c03180091d2e21b403880c1026e35f40cc80451c2a04840be95c111ea02e43c040c190da35f46ea80bba11a3852038d3e3084641740cf8fbd005a040c0608071023e04cc67440719baa04cc20580e90666190498f8d891efa14cc87c4063802600240af806300e205cc43680bb1c2a002c6bc8e8502420b9413f8bcc817721b495894511d0a3aec6c28ddd0762011c272407180e221b405d8e1500163a1c6bc812102fa0b940708dd10332276a05dd07528a2417400694bf066a067c43685cd275a02ec6ea8133866605ba05dcd871af2355c6c083b12a3e122c8a040719d5239fc21780bb28a2375c02383b11f7a04cc6bf40638026057c0048e9700e221b4212860100b653a410b8063026e05c405689e113ce09fc58a41719c3a154413f8a4080c721b401992b120ea067c6ee8d851d5e0ccc0b8890900c501c6009815f00123a5c0bf886d026e01c44f880ad1c2905fe212860110da020c83a819f29820e6c02d842529d2085c217817f05b204ac0c98d871bbe3afc0b88a00832718ac6a88a8282bf3484022823081c30adc37f87aa8027002c73e801327c603846618d21296e3852072c2771d4103860058e7d1a4200240098cc31d2e10bc0078e9d01c2102c16640e181c2102c017905b0f163d3c8878e9902be06fc7508dd50a660e840c9821881c3074c2bf82451e4e10bc007905b0f163d3c9e6828d2b41004e00482bb19863a5c009819b1d3e0a44212842f07c2505c9be801b03f6038421783e11dda109407282a30b3e0102151c02f1d32113c6ea40e588120ae2070c42500b6021424984730802175430a906f09de0a8c2b180e5040e01040704291801600bc21782f502ff0f84177401383363a7c6618e97002607ec0bf8e15081200bc74c8513203105fe212805b005e021424984011c2a06040bf8ea10dda4e0c939820721e507ee6d48e9c8027002c01781eb0522002c73e802f00160bd421795f925e60a3416c81fb0026557c6f041fb83f63a7217ac429270a5234a4e828d2abe3742177d4c1282e4df417f82fd23810b6629983a100b64e14a6094bf0d46463215dce9f0f5e3482151c49308e613bc2cd86ef098108663c787830f163d3c022821923dd033e24480ce801300247234297885e0252034d1770985012e0c2806900950a1e3c687b52a124ad2100c6cd0401099e111802a842f0cdc366826683a3109402d92f3114a0a8c0ea83ac82f32f8415d40698dae19040344159876204ca067c1d10d2d00a624f857680133104067802902b2002420485cf02f2085c117c4890b9e547c3ba83e70fdd085ea288ddd04fe3ef48f3922f0066355c00682e5254e37642858483042e20748a287d1051a496c11342178762252c9d98dd082f30024a288409047d00261178217081200247de91e702ca0a1c67d8ce9091205e2004cd2900123772117c21708120a1c2b28cfa842f06448f38217050e34a210bc22f050e18ac8cd818b0a0a33a441392a92762085a117c62b20ed085e1438d2482b3033c0148159042e385421780bb0812129c256829d052e12241178e85114a173c19981ad202a23141f69130852f0a5c6ee429d84fe48bc04d803f03490a5e204920a845f10242e4862b1b5a06b44528e7c8013122420485cf053a1e643da87f100124bd210bc22f019d056610b822f085e02ec70a8e9d04fe48bc0ac800d294210242e7829708fe35e214bc51925e6) (ReplayFast.packedGroup 6 0x3e20e7c00f0a6a14c48448132829f003c20e85d30b5e16d40038fe9142e17d209dd2e702a20c0c17d813b042904ce007841d0ba604cc0a78f6516864b9a08ec03b23d604741079386839b54841b78400838f1b7c07541bf8b9a1b5c31d904280d7156412a806a81030f5c04041b98452513c8a840e1883a1c3429480e0836f0f4c7ab419f805e1b7c1589040833718ec184419982e6479a0c3c0870932100209ec13d0f1505e62e9800f1fe22d320aec00f083a174c2a14147801e10742e9947d21da518409980950dce12f42fc815d03de051c7c041598dda14bc2628159254505ce2e9800f083a020c0b9840082eb174c007841d010610048f58173896e02520b8c881001d05862f7840082bb2d2c1a892e6828f3f0416880a88267003c20e85d30a8617d206ac1471695014e0d1809f03c2174c007841d25fa515c1e993d7270e556c2c28aaf07521a9c02984010bf204cc8d9849521c6473479492ef01aa2f046c440539216014c4904159898a13249ac845108d5051e38e80d306023f420a2c499010e100410391f2827b10547a78819014e138414686fb015104c63698f9282530af450d852f0716124208ec3d322dd046629483f8804f10741d4802713aa1c3429494dd0a02140c22a8a57227904261e88109139d043e20e817e821310741e8881a820715642b640fd90c620ec52340f786660932070c3410bfe0fec40881b70a0500a62138028801756ec00540638836148c9954055a3d600fc04192e108320f4c02a80628037065443691eb0036106c014401b818e065401f80e1015e4ddca348195018e057409894d68017006c005406f9d0236040ac8dd880734ce403788872756522401c40efa7523aca075c55900660954a7840e1832a061a06fc175194500760f3801c81a70fec1294007800e2c7a065c2fd045902fe250845a81532e0c00740a58f96003a04ad5bf001d01c67ab800e80a732540438ac91902020c0b38ca1010a06ec63f4049830a02fa00dc03d1ed209941eb946100a6012403f400b84ca0f5ca30807f088a012429895bc800f10740074001800e330c0f5800b0002006c0cc8499014a000406b81eb0bfa0ad406f81370332105c1378d711866011414d80708037002c000801b012a032c03987970151032e03980c11b8d025604a800081530a4c2fe80d3183102560f5813728ca56bc20181e113ba35f4090817d1832313c1768c5e8003030404a886d03d604dc00080a9033203840ff400b803607ac2fe804b25c20f5c8f593c5001610fc0b2840303c203ac14980ca81d721b46b88e651caa0bb46e340a5838e40b438b90ca80e3233c05288f7035a01c43cc40e586e2043a069c38b056a034a070c2f10d1a1a4ca7340d383d606c450989d514a9032e15a8a1280373484065801b01a631843cb8e6681a7077c723401b8196020c2fe803b0096006c74d84171c8e0a4c319825109b206fa065c0cb1a424ce40f5827f257e105c07095af01ae0264016840301a61d9c62040e1a67207ac13f92bf026e0f8400089ea81973484065804b00e604fc06b80d303d601cc09b80e10ab2310405689ee81c3367c6fb908d18c5035e039830e81a731846ce80e11be9032e01d923d0196518474d8e9d0c1e39f2065c417012a173c0b5817280a3148c34d401b8832515c9eb83d3003610fc08c4049a1be0cb42e040079d2e001c70a400b80e600ec1328f6900fe014c02881b8800f002c2fe80071986067c02585311f7a025c06595af173e004406b92b10092421c07783f1220e55d434585f31ebe11ac33580e50436034c10f40e586ae16447c485be81bf1e5c62040d7ab5e42147de8531033e421c08193e9033e0e84af6821b01a7558c80e8fbe819710641e890a0800300040fc40a98002364a04ac0011ba502360008d34800f001c1eb85310889018e03d801b01bd002e74b8e150096330c031800a80df479c221827f04220b7c0bc82da80c71064843404b80023a2a024d1db07e2421a01cc441110e09fca3a86892aca1bca00ec0011dc5002e298909907be1112004c1611c29001e0008cd121323892000c00b27de391c00480751a42002c0008639000e391a000c01d013e10bc000800f03b50076005800785c2001c004400b885e04f40004007890a000674e80090336001c97e8e9f27de000400482471a4100060cd80090002001c97e830c800f000401b808d0f2614140a38e9a8003000414b80491986001c004803b11fa0072003ccc3009200040048075007623f41208063000e002c2e68039009639fa01cc00b03d6002403a93c5062a034a003c00b001200ec47e8e1500de190484c82bd0b26018473f8e89090644d414685cd007215948a28d791ba2001c05488bc80df002401d88fd1cfa002484c83b12a8e3a5a031c009007623f407b40498002012421782bd012901260008cc300923a6474b8e9b01ca18f4a4a40499c8e002484c8075278a04fc0f084030cae2872000c0d700c603ac217800900023a5c8238049009e10a472386451c2a002c065803b00de492491890631ba258040d6816d04be01e4432811d0251032e0058645001232fc97e83d51996505c20493a10ade5362024c42f0012000482380cb0c8a012407e805508420f541e6856f0dba0b4c20494d9274101260048c850582102c97e93450092332a065c42f0012)) (q (ReplayFast.packedGroup 6 0x1cc7238e9b04ae195c01981b8805300a402540259c2a3a7402580091d3210540dd802519860194620807711ae3a5c0b4810f1ba9019602581b70005009674c84150096000c0048073036e391c6208045004a3a6c31f80ea804b385474c81bb082a000c02581b7188200240398e47221e1e7442284230afe0f449a48109004a0f2428481a12a26029a029c4430152049a003c57f000d012600194610585001e2b38006805b093c1124029a8ca000a012c19507a24d24084915509de4af2007c52903a65372001c0250052003c025841d1cfa3754843852b1d2e000c74c40299cfa0024025800f0052043c0248053018e063c043841d1d3a391c2e9840114fa00b401780af025a3102024c029001e012c00495731d3a4aa42e9841d010e100444580d300e21284251804902662cb40bc85b30bea3d8c0ed40538012012c0078fbd005233642e9841d199a03fc024c5d3083a021c20084a32552110c44580b70fda084a014ce7d001e1044012812900120ec49548e991d2e120c9298360804b00240078fbd1985003e00780251cfa385402684111baa06c494a87990f6a3df406f4025805216dc74e8e151cfa0024025810f1d2e1b7c00780090096043c74b81830052127c06385b7010e0094a0481ad0f261e44a4587fb20f60cc402483551d420e1408c40299c2a003c0148e7d1d3237540b484d08053003c0258009021e39f474c80531d2d009604781831d2d007692980d0801f00a40258009198601cc0078e231c1e0edc6da400f80ca330c004886d005200740128ec71bc606c40b6800e804b009407b8dd4804b1d3c6f8401d809600240398e55003a371c244816d004900a60408065001216dc0148cd8810300240258cc300e60204711851f1c1d02060328cc301020024025886d0a3e3b1c0bd95c91da10206025800900e6391a032c04b1986002404f8065010238bc00d81151b690206040804b0012027c74c8e97003606ec28782d71ba901960328cc30102012c004809f1c1e395400e801b01ee371a053c2351be10206436800880cb012c00480731985018e95b878f0f061e4c2828183005e01140cf83e507d6235c7cb81f300c9000e0bb804d03e2000c2434053830606ec047403583061512012c1b10822038401282a11cd900465d08ba309522eaa007c28f066641c438880a6801704042b240098012003c00580110b6e35f46ea852b0175004600580090ba6003c20e8d7d1d32004458b8dd5030e3a5c0e48189225e38543c8883b1d32003c44595b11d41004674c8d7d0016002404f8cc30022385407481c91d2d002e004800f001614ac004800b0b6e37546be8c41001e38540d88053006a07948fb8e9700c639f2029cc410012002c2db80811985002e004800f083a174c6208d7d1d3204ec661800b28c256ec4458095210e05742848e970bea120c098400b8276330c74c8d7d001238540dd800b025e3a5a005c13b1c2a3a646be8009001e10742e9809f030e37540f0848b0016051c0298e7c82773a64004800f013e05d499c91eb00be004474b8e4702ca39f422e8e14825f120c097912e8023003c20e85d3002103a604f8009001e10742e98187080607840308137027604f40b98159075203a409086a715b904f69088cac8277003c20e85d3030e066466a829f193902060408232825f143c09e4011810600448458401038601c406985af155d02060048023ab5e003a004ce9d1afa008c00480318a56012a004c023001201840258e15026e50b405685230a523a5c750908d0dae37544f089f31146153a011cd7d0046002401880811d3503ae12b94028103012c4458ea12ae643240754031801200c401180451c2a3a6474d80ad288a1e6c3c1806584aa0192011cd7d0102008c74c4129aae6012a011c41500961074ab9908b28ca3a5c7508e7d0762120c9298022810300240188e1504563a62011c837055900260048c40801702f40b381b10295002674e800b025e0204097800b0046002473e8cc31c2a3a5c2089365047d008e01180819cfa2c0472340238096391c66195bb1d3618fc04080231d2d02060f5809f278a56bc201812880173a74097804b001605f40cd8d7d1d2e3854040888b1d3604ec750419b801605f473e8d7d1d2e330c70a936503ee37520bed5731c2905860df8ea0827717340cd400b883a002cadd8d7d1d2e195c1af400ba1da002c7508d7d1d3618ec32b84d4825307840f581290a1256fa097cc4100963a7497e813f07a64bf432b8aa080bf0474818401782fa1862008c00f083a421c845852b1f7a020c2e985891fd63f8c0d981611f02442c0c8936504fe004402f815b0276005c09741c3801e174c20e8083080214ac84580d3210e02540388fbd25d217d413f91cd0a8e16ac2b494890a86117c332820304f2047411c910b032209b4008815b002e08240e195ee80bf0d2402f41db801e10742c485d321ee3fac402910d02c2063c07c41cf8a56003a054c5d3039e3e042fa82d1069202a20e7c071039e0f7c007853503b652247e0412fa01202a2093c00f0a6a14c420e85d31eae073c1ef8127042a04bc2fa81df122a0e2407c41df900a508c80f8588825f003c7ab81cf07be14d40ed9489016d049e00785d3083a049c097959b0c420b742c3933283b7003c29885d3083a02a4596861d055244342c295c704b2) (ReplayFast.packedGroup 6 0xc1c79380bf1c5a3be4763800905d502fe0148085083e03f400c812f28ca09d41de80cb030e126495680ff02c612ec05580bf05ba1694a9d40e98052003491780570032107c0979465014a032c03a8c41195a33546668cdb1e4e173c20983b101fa03a4669818721da12640a2857501fe33740b1813708921bf40558af915ca181457b40e980520ef420f80cb094e14ec8a28fb90621034e74e80291d2e38540e280d3219a3a7a069c02928a2172466180292bf204bc74c8e7d287229b43c5912f1af9027e4888768813756bc02a408181d23ae202ac0311c2a020444080551d2e3a746ea8ea101a604a4723408180520154018808100ea5724620813702623a7474f8ea1015a18a44f84081806206940148429012e47ac0068c411f5653a412e90ab05fa57240188ea107563854723839124f501560428029085200c483f809b034a02041d481cd012e01740068055013e0ba204dc0290062057c0d28097013600342f893b7020213ac1de413180623852096d10300510386014849f0202076421491270a0e0384294837b1f69044e0968029010a04c424f81d90852044c2cc85068227044c014813103b2127c0b182af0852085a098c02903b210a405a412f825e5284014412f805210a424f81d9003203f40b1412d976600a2094c02900624454039800d038102160428028824f17e42fa412387a6310208ecc410ab23d84081411997823f940aa41178a1202bc21e41158cc2574a087c201067904267e68f7681c70f449de937d01c60de422a8ad120dd0406042841f080103fe2e9828a81fb085c0eb83770169009e01385f881f7026c25e8b8a802f005c1d940f788520ef406580eb8852021402d88a509de13ac1e7884f28d9032633580c904cd03a62ac8ebc81cb3e6c71b40e1883e02141fd82210072141a06fc05b114a4df4a74811701f502de0c680b681bb107c85040d38b9a03f48a940d1860a015c12e40c7a3ce48bc1029146818b1bf43148ace818300fc03990c480e31c6c0ee80708177107c5cc40b7a8123e44a2140af809602a620f8028814f120ca9540018852106c000406b806601aa050c061026d027e17e825c811f16742d38bbe811b48dc055825b04ba054c11e802a810f0dfc0aa4083885207b2032c5d30ae602cc06985f900c90206014815f0a560a7203bd2d30e4201c61bf80b480cb2f1c2fa406384ba015c0f186b680bf107cac940558ba609848e685f480a70394a984049810a1782002c22702421f343e787a90f0e0374002827280030004046402d816610a41558f3727c64b1405a887f0a9a0b7490c82630b1900a60008d208007107c02d94e9114a032c1e8937d022e11e4a428f270cca1a8cab04001809200b4014809f0002000a024c02d1d2d01162ef82bd03d6129c37a83a90d4e431a016c003005a030402280491b8e018c9ff8049008a00b40f58055186609bc0294055808a0124031804b00be48a472a4053805a01242fe81eb013e018409b82b50536278a024c04900c64ce4620804b00c601cc01680ad005a012c031807304fe07ac99c813713c101369e082e906360b7a024c0451d3a391c2e4802d009a012474c404d805a012c0318073030a57246be86df05ca3a84817950e808b1e5c2e785fd0096018c620804527fe017c0918e7c808b00b40f580630096129c119812300aa378a01cc49d0d8e1002016ce15005a000c01c8e9d009651940228dd5082e08ba022c0630bfa027c0c891e7056a018c7de829b0b9e01146b881231b1501160c589fa805b00b474d40398072000a01dc03b188100e670a86df0072105c11f403980c63ef40c880451d3235f4241818b05ca014c15f402d805a00e4001804d08c2202c80786df0b26195c2f24039805a385473e804b0832177c253908b0dea177c2c9813f0cae1b7c001862717b900b6001802d1d3a17f42c980630096129c04f8e1500723dec723402d9d3a164c032863300c6012c70a8e7d023a00b489f8c4080cb17f42c980630096129c04f8e4700723852031c0291985006e2e4801a80a724741308904809343a40a48836808b064499a829480530b8400140278b12575200fc01f019a46dc17c402587e60fec238401b8c524402007c5c90c4e06f2001c0031d3d00263ca84c2800f109402d938525e6229432a83791451000e0078007039e002402580071f7a330c0019089188200bc022800f08463a64a32801b1d2e07c46ea818f00a609ac723401b809655cc003c00f1c2a006c2db8dd50362001c0b88ea1004a3a5c14387c305410096ad7804a800f000c025800f0036001c74d85b71baa38542e985df0012027c6618049010601cc62085db1c8e009c12b8279071609b409c401b9c2a012c00184231d32006c66180251d2e01dc62083d3176a515a012ce150036330c74c804b0012043c6ea81691e5a1e2c025800328c2445c620401b9d3238540258009013e01cc00d886d1c8e37540628e96801f3a74004804b001e3ef466180032112310401794651d36009474b804b11160582012c129001f3a7402580031c2a00940148cc300ca310401780631baa05a40d8808b11ae1e2c3c883e31e9e20ec050828d00e23a5caab800f1d4101c602595af0049018e74e8029198601946208e150096000c004810f1d2e51940318e9a80533a740258003036e3104014804b0012))) (q (q (ReplayFast.packedGroup 6 0x18bc0d38b468027004c66c404d8096013403980770026000c04d8efe809b02140148073083e000c1de91e7245e09fc04d804c80ef0214014804b083e000c2658cc300e601dc1de91e7245e09fc026c0c7001a06940e6804d016243b456c80fa80ef004c74e401b8052021420f8fa9109e049c00d401796de00a2009c04b002e004c02ec029083e047a009c0290096005caf985df00d600c420f8003088201dc17f839b01023c9c66182dd00e6006c02e83210025017604280290096005caf983bd0a6a177c20f807700061bd41cd810f00b90206014806b0062107c00180751f9a0f7c79f80070036020408040778052012c00b841f00df032c8be406b805244548da810880cf00a420f800307a2037caf240258052107c0018024802f005c66140578052107c00184d31e7d0156014841f0196000c1559115016a015c5114027803e02d200dc02925f6153432a8100802f00a40258073000601d409b80552b5e005c021805b00de006c6ab81af1ac9006e04280290006107c0e680751882006c0908e148037000c8ae8dd4802f00a404280552b5e000c20f81cd21da01d403983bd026e177c6208f3f222a02c41468027035a007c56c924105d21f6c7a0801700360484172921d0172178c576401ba4823df443587dd0ff2000c0338d611ac6006c6ae406782d60ccc0d787fd1e05005e2e680031b6a005c6b2405580520ef42848073083e000c035800d1e7e02c414681ad24821f743dc80551b6a35948b48e1680ab01ac006805500cd01ae039800303810156014800300e6015420f807518823cfc88a80b1051a06b492087db0fba1f847a087b9020601ac6eb8dd91bbe376c24184c328ca39f2035d1690d963a8a033c00300e635fc0678d56804b3cfc16e80b500ae0e5200fc2ff2419004604287210d8e041a001c0030095003e014807518823aac73f8ea3001e3aa2004c02900ea310478184831d12204c75f400380123a74014801129ea04bc03a8c410006011c00f802500ce3bcc206806b193e334a035c02900ea3104039869500d5019e014801f00ea071c620401f8052000c00894f5025e0024069801f1dfa197477a401f8052004420f8067003e032c03b82ab1f72444a03bc029002253d474b8003025e3a7c74c85c929d9000e0148011025e107c033800900ee3a6c73e802900b622ac1e8800280ef027403b8e9e813b00a400894f500ea31049f181c71d8d01de313802900ea0472012c029002253d401240038052107c065937d282e11e400195de802300a40978011013a002451280ab00ee0a22055c029016e289204ec02927c6017e03a805e810300a402d8861079d0046750801f025e1c7c004801101a607ac21d853b01023a7c3148ab881033bfcaf58f08802300a47508011003e04bc38f800900ea31048ab80d728ca020477f8e331e12336476686fd235a367c0cb81811421020674f80c51d3101de01494510139019e014805703aa02c2008c029083e01d400888a52b25009600480d2802300a401281c503aa04bc004841f019601d403b80730156019c29d813f01023bec37a8289002102ae014807700e600940e281d5003e04bc38f8009083e032c03a80670a760a24055846d0fc60b7a055c2891689019e014841f030e4854aa980670d8a4a8423c40778052071403b80b7015502fe7e68028816f035c0048288815700a4097809c80ef00a403a81c503aa04bc20f80cb163602ac03b809d8a760ef203bc02900ea107c0658137003e04bc38f80091882061c221884f025a00a40428187022a1a942a480fd004e0bc45c5832301e605040728ae11e39009601481c503aa04bc20f80cb00ea45ec014841f00ce14ec1c984450b1600941ef40678052107c0c39593109e456a012cfcd079d00260148075004a071420f83bd025e019c29d817f003e002406580a5030e213c06b84412b263f341e790290052021403a81d10325019e0148025038a007c004841f08820ef428480a5019601d4a7a83df1f9a4bcc03b81010902055c1bc91e7079e3ea42fb85f5059e1b4c3ac809d016e06140c0806719c102de4cc8e9a813b00a403a8c411c2e03a465640778052107c2208075003e00241ef8fcd29ea03f401281c503aa04bc05280cb07f6175442783cf205211e47dc856b0cca15a403b807304fe0bc416f93131c2a00a403a813718823a6c05680b915be16542d08af480ef00a4042841f08823f3406581ab019203c402e85f102090096014801f0012107c2208075114a0f7a00fc029083e0a9c0eb80b4801300a420f9465001202c40ea83f5025e0ef405280cb00ea0c1c79380fd017e007c29d8fb90d460334266844b004a0cbc0738471094601dc05b8762804b0b9c0788025013a157c2fa80b78da602dc66140e9831a04a205bce151d2e02dc74c40cd826e0d3a00fc085030e05142ea85d701fe0104111802b019a007c7f886a0817f00a420f80090162075406583f5025e0ef4a1f827f02de14ea004c02900ae006420f83bd01960c1c79380bf01fa00245b781c50736058c0ad83fb0942128c1078ff10bea20143798681065d0026014841f00ae032c1838f2701fa00641de80bf025e14ec7dc82dd0156058c1fd84a309423fc42fa86d302b60594240850900ea31040748009025300bc9c44009805203a402b841f28ca029406580751882) (ReplayFast.packedGroup 6 0x15c74b8009001a220402b804700aa00fc7ab805d001e3a74127808b014211a405689f113da277c036802f0b720c743c089ef13ca41e474c8d7d0bc6036ca21400d801a00fe0078e14801b0024023800f00e600fc054801f001a00940278061011202d40204069a4f60152023c0a9005a016c01d809501123d5c05a80788083015412780ad13bd002602080990076002402a400f9d3a028c0078fbd00d600c4023803b00e5011e0198e971d3237546be8e7d090602f41d8840d008e1dda007d46500d2003c14692410fb63d040818e9a80f701541c589e88013093c0048a2680e7010404c406385fe044408580cb00e5014e291803100c61bb4029809e809f0bf417d804e80b702a4016805a807b00b401e802700b601e4194807a801f048c007406180c204d201ac061006900be030802e80130184004407b80f6310203cc079188101ce0398c4080ff01fc620409587ae310201ec03d188100b60168c4080cb019404a40cf87e20352064c7230231018e00b806280eb434c02a403980720322000c00100e9030606f80ce81170304025405780ae43b203ec0a921d901ee016807a80f300b403e4073805a01e2038c073188100e601c807080eb13a427980750055019e1e88066810f01dc1e8808b048603741fd808702c502ee1fd80a90cbe110c05885f4811b02a405280d680c714bc94386ed207d00a605d80288007000c0318028810b000c01480850119037e07e802880e301c401440dd8052021400180e280a7000c02940d78006097401440d3820200a2024c0490051020e042808300510196014808500c900e6042803881a309d401440cf810a0732066c70b0051032e04280030a810326042812a818f000c2e840c584b600a2061c24b005102e600186a6816f2cec01440b5800642aa00ac085002902ce1de8028816302142fc40ab9eee00a2052c5730051028eaf98028813b000c729409ba24e00a2045d41700510226a748028810f000ca7d4081a6fa00a203bd06f005101d6042859880e751fc014406fa52e00a2035d451005101a6979802880cf4ef4014405f810a162202ec0b30051016e7d5802880b301640144057885600a202ac0031c8d013e00182b2809b000c1d4404380060a02020c003050500d60018270805f000c134402d809e00a2015c0b50051009e0588028804b3cfc014401f8052000c068401b8052016411b8f3e8027021401480a3010e02d2004c00304d9001e1428003800e00c402595af003e00240018e2c801300a4004804b083e1104052807528ca03da001c003003e001c0188db50912004c01a80290012029403a8c41002600bc71180691c69001e003801f1c29001e003801b0052012caf9839b04c60b7414680550051006e014804b083e017403740078052001c02f804a800f00a4042804b083e032c00480032be6087400b805d0882110c0528013011201d402d946529824ecc97988a5000e0bfc1cd801b041210041e785d50bae40a48bd84790056199402085690d4a03e437991d9023203cc75c401f804a00a40098009014a000c03a8c411baa3a7c0b4801f222d00960148009009656bc00981eb014a01d4620802f0006509c88b87930f1e1e443ba878320f6009414692092abe37e2012c02900ea3104009804b083e110c2848f3f016a010c0d6904b018607f200fc1eb00961e4c3c787750f0648241468066801f00a4042842526fa505c97988a506f207ea004c04b003e00c474c80290012007c20f8e9d002601d4620802f0006003c8438a9301221e2c0128e7d07a200b4501402580060ec420694af1ba9003e0148009003e004c03a8c41005e0224001800f01ba0f7c07a92f3051a009a007ce9d002600240018a93011206a409f865714110026014801f083e032c02e8e9d006201ac009917d00ea3104017800300ae01dc039942907be0244ab28791004a20ec026800f029a0022039c01f0026022414494ba80af00a400f94c100ee00a4979828d00ab004c03a8c41005e000ca1480278122009c3c5402d80524eccaf240278006545c6ea4025805201d46208013005e3ac40778ea2803f00a402b94f51d2e00a4001801300ae53d4a13841f1d3a01d4620802f004e36d424480550762007c05a82ab00e6387a00fc029004e015c00180811c3e0094016801e810300a4013807518823a74001801300ae53d4a138db5091201541d8802f00e7103c0e540558052384402a92f30b920a3403940278052000c009805729ea509c74e80271cfa4f8c979828d1d3e17240394027805201d46208013256e1e2c02b841f1d3a000c6ea84892a563a7c15580251102009a02bc0131d3a000c02b94271d2e3a84014801300ea3104017809100061e4441d8e15148e375202bc0031baa015cad78e15036a3a6202bc029002601d4620802f1c2a3a840b4808b0f2241ecad784d71d3101560148e1127c6387a012c029083e032c155806b27c602d490c805500ae0094420861e80ef14c40ce932880e700a403a8c41002600bc8c040678052107c009807518823eac0128043263101367568eb51d72220c7524013809a00a403380a50025019e03b804d19aa012c0268003006256bc64e8cdb19a601cc033835d199901ce014804d0062012c6568003193a56bc669816d19b6107c06595c919ba11041de807501d6335c666858f0ae2)) (q (ReplayFast.packedGroup 5 0x4018804b01521c8c0098bc1000200c4391804b0152004c00a805501563ff400c810d14760b1454d401980961c8c01880a9002604343a0872715390056025800100aa00c439180151eda23c419580190156053c02781e88033000c37a401580021c8c02580a90062006404940018006012c0548723002a008c000801f00be1bcc3408092803f012c0118723000201545e080ab021a3ff400f82c50e8228ea011c00300961c8c29d80b2800f010c003401f80961c8c54d872700022a7200dc09500790066464815100550056391804c8023000c01e8142800f00440038a4e8023012c0548723002600060548039000202ca003ca490e4e1cb439a8a4d14963d4c521400380060044661400380063a740038055002a46ac73e401580aa001c82d87930a0a0054025838b02363a6c03395551d3e55f4750401180060022007c2e51af9001e01d804b000e00b4054808900b602547ab80d7016a01fc01e95bc800f02cc29780030012001c001809d1491000e025801503d6000c00f800f0a4601240118083087e483c028803f040e00640d180bf01c2033405b805328e1003e0598045002a004405c81eb009a010405480030bbe129c3568029015602fc00980250112003c09180652aa2006c05a8a2e80372a5c0478e9a801f003c54c8a97153a2a6c51786710036115a022c01503d6010417f82fd015602a405f80c509320232008c01f0152000c29780450ec20b24008804325d101160018041003e031c0218683063d010600c801f000602ac2da80c6803f00540f58003015621b4ad7807d009a02e400f801900e216ec034401f815607ac05f801f005e0394050807a807f148c9078051040e244404d81a2805302a40648bc107020dfc014871500ee174c05280cf2595007e05480ab002602fc5e08025155e013c35640158096028c70a4003809602cc01f84b5014a12f437786ed009602a405180d3002a17c400f8f6d05fa0bec10b82a5000500fe291804a803f007c01dc0a30095007e01a80190dda3e048c185f70dde14fc25e80ab0182007c05f82a5018900d6059804a80330064055804a80371ac44694019809601f41e880a9006a02cc29180d100761bbc25a84b9016200542f885bf0036023400c91d08077030c29180a3009a00a45e080a90182049401d80b91c6d00ee54a8a9d0c063c3201ac03500960f440618b850b22016401240358baa012c05d80d2805f02a401280270076025c0428063014a055c062400f803600d2006ccc30013012c74e800f0012011c01f800d00aa02cc01795af009a1bd402280b90e6e2a6a017c0550a7621b405080ad13e2190c750400d801a) (q (ReplayFast.packedGroup 4 0x42ef800f0012330c00c801f20b61e4c3ba800d1d32044c0058dd4801b003473e83b10002177c0048cc300321034241801c803f003400085df0012330c82d878b003204c473e95231d31003e01f800f19860034000905b0f16006474f8e7d014e3a62006c055007600042ef800d0002007c74d400f8002177c00440059f42009a000c0230032004c0f58cc3008a001401f812f009a00c4000400580aa3a64127803307d237549ff8d7d001e0012018c3330061006e00d804a802302bc008401f803e046a017c02f0095013e02d804a809302540254047aaca012a022c0af0181010e038804a80834d4c0254017802e012a001c00301d900feae4804a807b02bc044403ba8ca012a01cc01f03f900c600f8a768057000c753402980063a92000c0011bc1009e00f82c6804b02bc013402380063a5c000801f1d3a008c00380551c2a39f47508183256e1e4c3c587910fd2206483d80251d36095403a82c70c660a3474f807701b206b49288e98804b000400f804b1d4238541e8806726a6045c0408e9f1d3207f4237902909be06b40438dd4804746ac02a401f80260e2c02a401b8152006a00cc0031d2d00560008ea080273854003c04b000200d429a8ea08003012c0008013000e0844059400780260004003804b00de082c0594013802a) (ReplayFast.packedGroup 3 0x5000e002c009800100060024015801b00410026003801303063852002c01f0026001c00280191d323854287802328310016097801d001e0054000800d0012004c00b8049008e0104af1807f049200dc0088055000a0242010c01300aa00840144017801a004c74d801700aa00646ea863f006e09440bb8fa2802f002c74e401399860026004800b801600540008043007e005c01780131985008e7ec80388027006400f8013006a14240c18039150a1f0a00fc1ad001d0036146800c803b002c01e400f80160092006c001009d002e0168001802a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31210 : (runProg 6 (evenMask 217) (s31210,get4 s31210 0) p31210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h34 h36 h38 h44 h72 h82 h85 h94 h98 h102 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6541 u34 34) u44 44) u98 98) u108 108)
  have u89 := (R (R (R (R Z6542 u34 34) u44 44) u98 98) u108 108)
  have u59 := (R (R (R (R Z6543 u34 34) u44 44) u98 98) u108 108)
  have u123 := (R (R (R (R Z6544 u34 34) u44 44) u98 98) u108 108)
  have u30 := (R (R (R (R (R Z7690 u34 34) u44 44) u94 94) u98 98) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u22 := (R u30 (R u21 (R u18 Z1100 18) 21) 30)
  have good : Claims4 f s31210 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z804,(R (R Z4757 u8 8) u72 72),Z804,Z804⟩,⟨(R (R u101 Z1904 101) u102 102),Z6756,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2808,Z7388,Z2808,Z2808⟩⟩,⟨⟨(R Z193 u72 72),Z3841,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R (R Z1142 u82 82) u85 85) u94 94),(R (R Z4844 u8 8) u72 72),(R (R (R Z1142 u82 82) u85 85) u94 94),(R (R (R Z1142 u82 82) u85 85) u94 94)⟩,⟨Z2276,Z6886,Z2276,Z2276⟩,⟨(R u121 Z2973 121),(R (R Z7736 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z512,Z4128,Z512,Z512⟩,⟨(R u91 Z1387 91),Z5067,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2431,Z7062,Z2431,Z2431⟩,⟨(R Z3233 u59 59),(R (R Z7825 u44 44) u108 108),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨(R u30 Z685 30),Z4512,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1598 91),(R Z5408 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2627,(R (R Z7252 u34 34) u98 98),Z2627,Z2627⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z872 65),(R (R Z4781 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 Z1995 101),Z6777,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2855 u120 120),(R (R Z7452 u34 34) u98 98),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3883,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1173,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1173,Z1173⟩,⟨(R u101 Z2320 101),Z6927,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3093,(R (R (R (R Z7753 u34 34) u44 44) u98 98) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z576,Z4210,Z576,Z576⟩,⟨(R u91 Z1424 91),(R Z5134 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2461 u44 44),(R (R (R (R Z7130 u34 34) u44 44) u98 98) u108 108),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨(R Z3263 u123 123),Z7852,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z715,(R Z4580 u36 36),Z715,Z715⟩,⟨Z1652,(R Z5475 u22 22),Z1652,Z1652⟩,⟨Z2658,(R (R Z7276 u44 44) u108 108),Z2658,Z2658⟩,Z3403⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3750,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u91 Z979 91),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u120 120),(R (R (R (R Z6841 u34 34) u44 44) u98 98) u108 108),(R (R (R Z2060 u72 72) u102 102) u120 120),(R (R (R Z2060 u72 72) u102 102) u120 120)⟩,⟨Z2873,Z7482,Z2873,Z2873⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4000 u8 8) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1208,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1208,Z1208⟩,⟨(R Z2376 u102 102),(R (R Z6993 u34 34) u98 98),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3136 121),(R (R Z7769 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z618,(R Z4316 u22 22),Z618,Z618⟩,⟨(R u30 Z1503 30),Z5180,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R Z2487 u108 108),(R (R Z7156 u44 44) u108 108),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3279⟩,⟨⟨Z747,Z4688,Z747,Z747⟩,⟨(R Z1788 u36 36),(R Z5747 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2696 u120 120),(R (R Z7333 u34 34) u98 98),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3469⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨Z1032,(R (R Z4825 u8 8) u72 72),Z1032,Z1032⟩,⟨(R Z2140 u44 44),(R (R Z6865 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2931 121),Z7665,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z488,(R (R Z4032 u8 8) u72 72),Z488,Z488⟩,⟨Z1307,(R (R Z4962 u22 22) u120 120),Z1307,Z1307⟩,⟨Z2406,Z7023,Z2406,Z2406⟩,⟨Z3179,Z7795,Z3179,Z3179⟩⟩,⟨⟨Z669,(R Z4408 u120 120),Z669,Z669⟩,⟨(R u27 Z1559 27),(R Z5348 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2578,Z7186,Z2578,Z2578⟩,(R Z3311 u120 120)⟩,⟨⟨Z772,(R (R (R Z4736 u8 8) u22 22) u72 72),Z772,Z772⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5869 u120 120),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2755,(R (R Z7361 u34 34) u98 98),Z2755,Z2755⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z810,(R (R Z4762 u8 8) u72 72),Z810,Z810⟩,⟨(R u37 Z1961 37),Z6760,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2819,Z7394,Z2819,Z2819⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨(R (R (R Z1146 u82 82) u85 85) u94 94),(R (R Z4848 u8 8) u72 72),(R (R (R Z1146 u82 82) u85 85) u94 94),(R (R (R Z1146 u82 82) u85 85) u94 94)⟩,⟨(R u37 Z2285 37),Z6899,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2977 121),(R (R Z7740 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4143,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1394,Z5076,Z1394,Z1394⟩,⟨Z2435,Z7067,Z2435,Z2435⟩,⟨Z3240,(R (R Z7830 u44 44) u108 108),Z3240,Z3240⟩⟩,⟨⟨Z689,Z4528,Z689,Z689⟩,⟨(R u30 Z1618 30),(R (R Z5427 u22 22) u120 120),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R Z2641 u123 123),(R (R Z7256 u34 34) u98 98),(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R Z4785 u8 8) u72 72),(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R u18 (R Z906 u17 17) 18) u22 22)⟩,⟨(R u101 Z1999 101),(R (R Z6786 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2861,Z7463,Z2861,Z2861⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z3976 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1183,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1183,Z1183⟩,⟨Z2341,Z6934,Z2341,Z2341⟩,⟨(R (R Z3101 u108 108) u123 123),(R (R Z7757 u34 34) u98 98),(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z593,Z4263,Z593,Z593⟩,⟨(R u91 Z1428 91),Z5139,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2469,(R (R Z7134 u34 34) u98 98),Z2469,Z2469⟩,Z3267⟩,⟨⟨(R Z722 u94 94),(R Z4608 u120 120),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1656 u94 94),(R Z5493 u22 22),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2675,Z7284,Z2675,Z2675⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3757,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z989,(R (R (R (R Z4809 u8 8) u22 22) u72 72) u120 120),Z989,Z989⟩,⟨(R u57 Z2076 57),(R (R Z6845 u34 34) u98 98),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2877,(R (R Z7646 u34 34) u98 98),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4006 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z4897 u8 8) u72 72),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R Z2381 u102 102),(R (R Z6997 u34 34) u98 98),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3143 121),(R (R Z7777 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4328 u22 22),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u30 Z1510 30),(R Z5187 u120 120),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u121 Z2519 121),Z7164,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3284⟩,⟨⟨Z754,(R Z4710 u120 120),Z754,Z754⟩,⟨Z1812,(R Z5776 u36 36),Z1812,Z1812⟩,⟨(R u37 Z2703 37),Z7337,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3818,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1036 u82 82),(R (R Z4831 u8 8) u72 72),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6869,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2940 121),(R (R Z7670 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z497,(R (R Z4038 u8 8) u72 72),Z497,Z497⟩,⟨(R (R (R Z1354 u82 82) u89 89) u94 94),(R Z4981 u36 36),(R (R (R Z1354 u82 82) u89 89) u94 94),(R (R (R Z1354 u82 82) u89 89) u94 94)⟩,⟨Z2411,(R (R Z7043 u34 34) u98 98),Z2411,Z2411⟩,⟨Z3195,(R (R Z7802 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z673,Z4428,Z673,Z673⟩,⟨(R u27 Z1566 27),(R Z5369 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2591 u82 82) u98 98),Z7196,(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,(R Z3316 u120 120)⟩,⟨⟨Z776,(R (R Z4740 u8 8) u72 72),Z776,Z776⟩,⟨(R u37 Z1883 37),(R (R Z6724 u44 44) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7367,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z819,(R (R Z4767 u8 8) u72 72),Z819,Z819⟩,⟨(R u37 Z1971 37),Z6767,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2830,(R (R Z7444 u34 34) u98 98),Z2830,Z2830⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3864,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u21 Z1152 21),(R (R Z4852 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2299,(R (R Z6910 u44 44) u108 108),Z2299,Z2299⟩,⟨(R u121 Z2981 121),(R (R Z7744 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4160,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1400 27),Z5102,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2443,Z7109,Z2443,Z2443⟩,⟨Z3247,Z7836,Z3247,Z3247⟩⟩,⟨⟨Z699,Z4544,Z699,Z699⟩,⟨Z1626,(R Z5443 u22 22),Z1626,Z1626⟩,⟨(R Z2646 u123 123),Z7264,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z945 27),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6821,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2865,(R (R Z7470 u44 44) u108 108),Z2865,Z2865⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z3984 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1195 u85 85),(R (R Z4876 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2351 u38 38),Z6941,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3106 57),(R (R Z7761 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z605,(R Z4276 u36 36),Z605,Z605⟩,⟨Z1447,Z5165,Z1447,Z1447⟩,⟨Z2476,Z7141,Z2476,Z2476⟩,Z3271⟩,⟨⟨Z726,(R Z4660 u120 120),Z726,Z726⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5507 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2682,Z7295,Z2682,Z2682⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3775,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u18 Z1002 18),(R (R Z4813 u8 8) u72 72),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u121 Z2096 121),Z6850,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2884,(R (R Z7650 u34 34) u98 98),Z2884,Z2884⟩⟩,⟨⟨Z459,(R (R Z4016 u8 8) u72 72),Z459,Z459⟩,⟨Z1229,(R (R Z4901 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2389,(R (R Z7009 u44 44) u108 108),Z2389,Z2389⟩,⟨Z3155,(R (R Z7781 u44 44) u108 108),Z3155,Z3155⟩⟩,⟨⟨(R Z644 u5 5),(R Z4352 u22 22),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u30 Z1519 30),Z5191,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u121 Z2532 121),Z7171,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3294⟩,⟨⟨Z759,(R Z4720 u120 120),Z759,Z759⟩,⟨Z1850,(R (R Z5784 u36 36) u120 120),Z1850,Z1850⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7353 u34 34) u98 98),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3496⟩⟩,⟨⟨⟨Z176,Z3825,Z176,Z176⟩,⟨Z1040,(R (R Z4835 u8 8) u72 72),Z1040,Z1040⟩,⟨(R (R Z2193 u44 44) u59 59),Z6874,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u57 Z2947 57),Z7674,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z502,(R (R Z4046 u8 8) u72 72),Z502,Z502⟩,⟨(R (R (R Z1358 u82 82) u89 89) u94 94),Z5003,(R (R (R Z1358 u82 82) u89 89) u94 94),(R (R (R Z1358 u82 82) u89 89) u94 94)⟩,⟨Z2416,Z7048,Z2416,Z2416⟩,⟨(R Z3206 u94 94),Z7811,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u30 Z677 30),Z4464,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1584 91),(R (R Z5378 u36 36) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2600,(R (R Z7231 u44 44) u108 108),Z2600,Z2600⟩,Z3322⟩,⟨⟨Z783,(R (R (R Z4747 u8 8) u72 72) u120 120),Z783,Z783⟩,⟨(R u101 Z1895 101),Z6739,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2788,(R (R Z7377 u44 44) u108 108),Z2788,Z2788⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z826,(R (R Z4776 u8 8) u72 72),Z826,Z826⟩,⟨(R u101 Z1985 101),(R (R Z6772 u44 44) u108 108),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2850,(R (R Z7448 u34 34) u98 98),Z2850,Z2850⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3875,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u21 Z1163 21),(R (R Z4856 u8 8) u72 72),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z2311 101),Z6920,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3074 u59 59),(R (R (R (R Z7749 u34 34) u44 44) u98 98) u108 108),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4176 u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1404 27),(R Z5123 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2450,Z7114,Z2450,Z2450⟩,⟨(R Z3258 u123 123),Z7847,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z706,(R Z4568 u36 36),Z706,Z706⟩,⟨Z1642,(R (R Z5467 u22 22) u36 36),Z1642,Z1642⟩,⟨Z2651,(R (R Z7272 u44 44) u108 108),Z2651,Z2651⟩,Z3384⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3743,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u91 Z970 91),(R (R Z4796 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6825,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2869,Z7474,Z2869,Z2869⟩⟩,⟨⟨Z406,(R (R (R Z3991 u8 8) u22 22) u72 72),Z406,Z406⟩,⟨Z1199,(R (R (R Z4885 u8 8) u72 72) u120 120),Z1199,Z1199⟩,⟨Z2367,(R (R Z6972 u34 34) u98 98),Z2367,Z2367⟩,⟨(R u57 Z3118 57),(R (R Z7765 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4300 u120 120),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1496 u89 89) u94 94),Z5175,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R Z2483 u108 108),(R (R Z7152 u44 44) u108 108),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3275⟩,⟨⟨Z732,Z4672,Z732,Z732⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5689 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2689,Z7303,Z2689,Z2689⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3787,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1014,(R (R Z4821 u8 8) u72 72),Z1014,Z1014⟩,⟨(R u121 Z2109 121),(R (R Z6856 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2917 57),Z7655,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z475,(R (R Z4023 u8 8) u72 72),Z475,Z475⟩,⟨(R (R Z1250 u72 72) u120 120),Z4910,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2398,(R (R Z7019 u44 44) u108 108),Z2398,Z2398⟩,⟨(R u30 Z3173 30),Z7787,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z654,Z4372,Z654,Z654⟩,⟨(R u30 (R Z1526 u22 22) 30),(R Z5210 u22 22),(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨(R u18 Z2554 18),(R (R Z7181 u44 44) u108 108),(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3302⟩,⟨⟨Z765,Z4732,Z765,Z765⟩,⟨(R (R Z1865 u98 98) u108 108),Z5854,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u101 Z2738 101),(R (R Z7357 u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3519⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3830,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R (R Z4839 u8 8) u36 36) u72 72),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R Z2219 u108 108) u123 123),Z6880,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u57 Z2951 57),Z7682,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z508,Z4096,Z508,Z508⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z5053 u120 120),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2424,Z7052,Z2424,Z2424⟩,⟨(R Z3210 u94 94),(R (R Z7821 u44 44) u108 108),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u30 Z681 30),Z4480,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1591 91),(R Z5386 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2619 u59 59),(R (R Z7248 u34 34) u98 98),(R Z2619 u59 59),(R Z2619 u59 59)⟩,Z3337⟩,⟨⟨(R Z798 u8 8),(R (R Z4752 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 Z1899 101),Z6744,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z7381 u44 44) u108 108),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z806,(R (R (R Z4758 u8 8) u36 36) u72 72),Z806,Z806⟩,⟨Z1958,(R (R Z6757 u44 44) u108 108),Z1958,Z1958⟩,⟨Z2811,Z7389,Z2811,Z2811⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3854,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u94 94),(R (R (R Z4845 u8 8) u72 72) u120 120),(R (R (R Z1143 u82 82) u85 85) u94 94),(R (R (R Z1143 u82 82) u85 85) u94 94)⟩,⟨(R u37 Z2278 37),Z6889,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2974 121),(R (R Z7737 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4132 u22 22),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1388 91),Z5071,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2432,Z7063,Z2432,Z2432⟩,⟨(R Z3234 u59 59),(R (R Z7826 u44 44) u108 108),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z686,Z4520,Z686,Z686⟩,⟨Z1603,Z5409,Z1603,Z1603⟩,⟨Z2630,(R (R Z7253 u34 34) u98 98),Z2630,Z2630⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R (R Z4782 u8 8) u72 72),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨(R u101 Z1996 101),Z6778,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2856 u120 120),(R (R Z7454 u44 44) u108 108),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3884,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1180,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1180,Z1180⟩,⟨(R u101 Z2322 101),Z6928,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3096,(R (R Z7754 u34 34) u98 98),Z3096,Z3096⟩⟩,⟨⟨Z582,Z4228,Z582,Z582⟩,⟨(R u91 Z1425 91),Z5135,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2463,(R (R Z7131 u34 34) u98 98),Z2463,Z2463⟩,Z3264⟩,⟨⟨(R Z718 u94 94),(R Z4584 u36 36),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1653 u94 94),(R Z5488 u22 22),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2660,(R (R Z7277 u44 44) u108 108),Z2660,Z2660⟩,Z3410⟩⟩,⟨⟨⟨Z88,Z3752,Z88,Z88⟩,⟨(R u91 Z980 91),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u120 120),(R (R Z6842 u34 34) u98 98),(R (R (R Z2061 u72 72) u102 102) u120 120),(R (R (R Z2061 u72 72) u102 102) u120 120)⟩,⟨Z2874,(R (R Z7643 u34 34) u98 98),Z2874,Z2874⟩⟩,⟨⟨(R Z429 u25 25),(R (R Z4002 u8 8) u72 72),(R Z429 u25 25),(R Z429 u25 25)⟩,⟨Z1210,(R (R Z4891 u8 8) u72 72),Z1210,Z1210⟩,⟨(R Z2377 u102 102),(R (R (R (R Z6994 u34 34) u44 44) u98 98) u108 108),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3137 121),Z7771,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z621,(R Z4320 u22 22),Z621,Z621⟩,⟨(R u30 Z1504 30),Z5181,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u57 Z2490 57),(R (R Z7157 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3281⟩,⟨⟨Z751,Z4692,Z751,Z751⟩,⟨Z1799,Z5750,Z1799,Z1799⟩,⟨(R Z2698 u120 120),Z7334,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3470⟩⟩,⟨⟨⟨Z149,Z3814,Z149,Z149⟩,⟨Z1033,(R (R Z4826 u8 8) u72 72),Z1033,Z1033⟩,⟨Z2150,(R (R Z6866 u44 44) u108 108),Z2150,Z2150⟩,⟨(R u121 Z2932 121),(R (R Z7667 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z491,(R (R (R Z4034 u8 8) u72 72) u120 120),Z491,Z491⟩,⟨(R u18 Z1321 18),(R Z4964 u22 22),(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z2407,Z7029,Z2407,Z2407⟩,⟨Z3186,(R (R Z7797 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨Z670,Z4412,Z670,Z670⟩,⟨(R u27 Z1560 27),Z5352,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2588 u98 98),Z7187,(R Z2588 u98 98),(R Z2588 u98 98)⟩,(R Z3312 u120 120)⟩,⟨⟨Z773,(R (R Z4737 u8 8) u72 72),Z773,Z773⟩,⟨(R u37 Z1879 37),(R Z5870 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2764,(R (R Z7363 u44 44) u108 108),Z2764,Z2764⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3644,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z813,(R (R (R Z4764 u8 8) u72 72) u120 120),Z813,Z813⟩,⟨(R u37 Z1962 37),Z6761,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2824,Z7395,Z2824,Z2824⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3861,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1147 u82 82) u94 94),(R (R (R Z4849 u8 8) u36 36) u72 72),(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨(R u37 Z2291 37),Z6901,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2978 121),(R (R (R (R Z7741 u34 34) u44 44) u98 98) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4146,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1396 27),(R Z5078 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2437,(R (R Z7072 u34 34) u98 98),Z2437,Z2437⟩,⟨Z3241,(R (R Z7831 u44 44) u108 108),Z3241,Z3241⟩⟩,⟨⟨(R u30 Z690 30),Z4532,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1620 30),(R Z5431 u22 22),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2642 u123 123),(R (R Z7258 u44 44) u108 108),(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R Z4786 u8 8) u72 72),(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R u18 (R Z908 u17 17) 18) u22 22)⟩,⟨(R u101 Z2000 101),Z6789,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2862,Z7467,Z2862,Z2862⟩⟩,⟨⟨Z343,(R (R Z3978 u8 8) u72 72),Z343,Z343⟩,⟨Z1184,(R (R Z4869 u8 8) u72 72),Z1184,Z1184⟩,⟨Z2342,(R (R Z6936 u34 34) u98 98),Z2342,Z2342⟩,⟨(R (R Z3102 u108 108) u123 123),(R (R Z7758 u34 34) u98 98),(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z596,Z4264,Z596,Z596⟩,⟨(R u91 Z1429 91),(R Z5148 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2470,(R (R Z7135 u34 34) u98 98),Z2470,Z2470⟩,Z3268⟩,⟨⟨(R Z723 u94 94),Z4620,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1657,(R Z5497 u22 22),Z1657,Z1657⟩,⟨Z2676,Z7285,Z2676,Z2676⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u18 Z992 18),(R (R (R Z4810 u8 8) u22 22) u72 72),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u57 Z2080 57),(R (R Z6846 u34 34) u98 98),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2878,(R (R Z7647 u34 34) u98 98),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4008 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R (R Z4898 u8 8) u72 72) u120 120),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2382,(R (R Z6999 u34 34) u98 98),Z2382,Z2382⟩,⟨(R u121 Z3144 121),(R (R Z7778 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4343 u22 22),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u30 Z1512 30),(R Z5188 u120 120),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u121 Z2523 121),Z7165,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3290⟩,⟨⟨Z755,(R Z4712 u120 120),Z755,Z755⟩,⟨Z1813,(R (R Z5779 u36 36) u120 120),Z1813,Z1813⟩,⟨(R u37 Z2708 37),Z7338,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3491⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3820,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1037 u82 82),(R (R Z4832 u8 8) u72 72),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6870,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2942 121),(R (R Z7671 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z498,(R (R Z4040 u8 8) u72 72),Z498,Z498⟩,⟨(R (R (R Z1355 u82 82) u89 89) u94 94),(R Z4987 u120 120),(R (R (R Z1355 u82 82) u89 89) u94 94),(R (R (R Z1355 u82 82) u89 89) u94 94)⟩,⟨Z2412,Z7044,Z2412,Z2412⟩,⟨Z3196,Z7803,Z3196,Z3196⟩⟩,⟨⟨(R u30 Z674 30),Z4444,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1570 27),(R Z5373 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2592 u82 82) u98 98),Z7197,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,Z3317⟩,⟨⟨Z777,(R (R (R Z4741 u8 8) u36 36) u72 72),Z777,Z777⟩,⟨(R u37 Z1885 37),Z6731,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7370 u44 44) u108 108),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z822,(R (R Z4770 u8 8) u72 72),Z822,Z822⟩,⟨(R u37 Z1972 37),(R (R Z6769 u34 34) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2831,(R (R Z7445 u34 34) u98 98),Z2831,Z2831⟩⟩,⟨⟨Z290,Z3866,Z290,Z290⟩,⟨Z1158,(R (R Z4853 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u101 Z2304 101),Z6911,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2982 121),(R (R Z7745 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4164,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1401 27),Z5113,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2444,Z7110,Z2444,Z2444⟩,⟨Z3251,Z7839,Z3251,Z3251⟩⟩,⟨⟨Z701,Z4548,Z701,Z701⟩,⟨Z1631,(R Z5447 u22 22),Z1631,Z1631⟩,⟨Z2647,(R (R Z7265 u44 44) u108 108),Z2647,Z2647⟩,Z3378⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3724,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u27 Z954 27),(R (R Z4792 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6822 u44 44) u108 108),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2866,(R (R Z7471 u44 44) u108 108),Z2866,Z2866⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z3986 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1196 u85 85),(R (R Z4881 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2353 u38 38),Z6942,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3111 57),(R (R Z7762 u34 34) u98 98),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z608,Z4288,Z608,Z608⟩,⟨(R u30 (R u21 Z1455 21) 30),Z5171,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2477,Z7144,Z2477,Z2477⟩,Z3272⟩,⟨⟨Z727,Z4664,Z727,Z727⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5546 u36 36),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2683,(R (R Z7297 u34 34) u98 98),Z2683,Z2683⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3780,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z1003 18),(R (R Z4814 u8 8) u72 72),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u121 Z2100 121),Z6851,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2885,(R (R Z7651 u34 34) u98 98),Z2885,Z2885⟩⟩,⟨⟨Z462,(R (R Z4018 u8 8) u72 72),Z462,Z462⟩,⟨Z1232,(R (R Z4902 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2392,(R (R Z7016 u44 44) u108 108),Z2392,Z2392⟩,⟨Z3158,Z7782,Z3158,Z3158⟩⟩,⟨⟨Z645,(R (R Z4356 u22 22) u120 120),Z645,Z645⟩,⟨(R u30 (R Z1521 u22 22) 30),Z5192,(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨Z2537,Z7173,Z2537,Z2537⟩,Z3296⟩,⟨⟨Z760,Z4724,Z760,Z760⟩,⟨Z1851,(R Z5848 u120 120),Z1851,Z1851⟩,⟨(R u101 Z2729 101),(R (R Z7354 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3510⟩⟩,⟨⟨⟨Z177,Z3826,Z177,Z177⟩,⟨(R Z1041 u82 82),(R (R Z4836 u8 8) u72 72),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2207,Z6875,Z2207,Z2207⟩,⟨(R u57 Z2948 57),Z7676,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z504,(R (R Z4048 u8 8) u72 72),Z504,Z504⟩,⟨(R u27 Z1364 27),(R Z5008 u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2418,Z7049,Z2418,Z2418⟩,⟨(R Z3207 u94 94),(R (R Z7818 u44 44) u108 108),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z678,Z4468,Z678,Z678⟩,⟨(R u91 Z1585 91),(R Z5379 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2606,Z7232,Z2606,Z2606⟩,Z3325⟩,⟨⟨Z784,(R (R Z4749 u8 8) u72 72),Z784,Z784⟩,⟨(R u101 Z1896 101),Z6740,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2797,(R (R Z7378 u44 44) u108 108),Z2797,Z2797⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3668,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z827 u72 72),(R (R Z4777 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u101 Z1986 101),Z6773,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2852,(R (R Z7449 u34 34) u98 98),Z2852,Z2852⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3879,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u21 Z1164 21),(R (R Z4857 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z2313 101),(R (R Z6922 u34 34) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R (R Z3075 u44 44) u59 59),(R (R (R (R Z7750 u34 34) u44 44) u98 98) u108 108),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z560,Z4180,Z560,Z560⟩,⟨(R u91 Z1421 91),Z5126,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2451,Z7116,Z2451,Z2451⟩,⟨(R Z3259 u123 123),Z7849,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z708,(R Z4572 u36 36),Z708,Z708⟩,⟨Z1649,(R (R Z5468 u22 22) u36 36),Z1649,Z1649⟩,⟨Z2652,(R (R Z7273 u44 44) u108 108),Z2652,Z2652⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3746,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z971 91),(R (R Z4797 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2042,Z6827,Z2042,Z2042⟩,⟨Z2870,Z7475,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z3992 u8 8) u22 22) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1200 u85 85),(R (R Z4886 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2368,Z6977,Z2368,Z2368⟩,⟨(R u57 Z3123 57),(R (R Z7766 u34 34) u98 98),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z615 u108 108),Z4304,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R (R Z1498 u85 85) u89 89) u94 94),Z5176,(R (R (R Z1498 u85 85) u89 89) u94 94),(R (R (R Z1498 u85 85) u89 89) u94 94)⟩,⟨(R Z2484 u108 108),(R (R Z7153 u44 44) u108 108),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3276⟩,⟨⟨Z733,Z4676,Z733,Z733⟩,⟨Z1765,(R (R Z5713 u36 36) u120 120),Z1765,Z1765⟩,⟨Z2693,Z7304,Z2693,Z2693⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3792,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1021,(R (R (R Z4822 u8 8) u72 72) u120 120),Z1021,Z1021⟩,⟨Z2112,Z6858,Z2112,Z2112⟩,⟨(R u57 Z2923 57),Z7656,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z478,(R (R Z4024 u8 8) u72 72),Z478,Z478⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4911 u36 36),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2401,(R (R Z7020 u44 44) u108 108),Z2401,Z2401⟩,⟨(R u30 Z3174 30),Z7788,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z665,Z4376,Z665,Z665⟩,⟨Z1553,(R Z5315 u22 22),Z1553,Z1553⟩,⟨(R u18 Z2559 18),Z7182,(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3303⟩,⟨⟨Z768,(R (R Z4733 u8 8) u72 72),Z768,Z768⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5857 u120 120),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u101 Z2740 101),(R (R Z7358 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3521⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3835,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R Z4840 u8 8) u72 72),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R (R Z2220 u108 108) u123 123),Z6881,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u57 Z2952 57),(R (R Z7733 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z509,(R Z4108 u120 120),Z509,Z509⟩,⟨(R u91 Z1379 91),Z5061,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2427,(R (R Z7058 u34 34) u98 98),Z2427,Z2427⟩,⟨Z3211,(R (R Z7822 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z682,Z4496,Z682,Z682⟩,⟨(R u91 Z1592 91),Z5403,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2621,(R (R Z7249 u34 34) u98 98),Z2621,Z2621⟩,Z3339⟩,⟨⟨(R Z799 u8 8),(R (R Z4754 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z1901 101),Z6745,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z7382 u44 44) u108 108),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z807,(R (R Z4759 u8 8) u72 72),Z807,Z807⟩,⟨(R u37 Z1959 37),Z6758,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2813,Z7390,Z2813,Z2813⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3858,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z4846 u8 8) u72 72),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 Z2281 37),(R (R Z6891 u34 34) u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2975 121),(R (R Z7738 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4139,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1390 91),Z5072,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2433,Z7064,Z2433,Z2433⟩,⟨(R Z3236 u59 59),(R (R Z7828 u44 44) u108 108),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R u30 Z687 30),Z4524,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨Z1606,(R Z5412 u120 120),Z1606,Z1606⟩,⟨Z2632,(R (R Z7254 u34 34) u98 98),Z2632,Z2632⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3692,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z898 18),(R (R Z4783 u8 8) u72 72),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u101 Z1997 101),(R (R Z6783 u34 34) u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2857 u120 120),(R (R Z7461 u44 44) u108 108),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3891,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1181,(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),Z1181,Z1181⟩,⟨Z2325,Z6929,Z2325,Z2325⟩,⟨(R (R Z3099 u108 108) u123 123),(R (R Z7755 u34 34) u98 98),(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4240 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1426 91),Z5136,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2464,(R (R Z7132 u34 34) u98 98),Z2464,Z2464⟩,Z3265⟩,⟨⟨(R Z720 u94 94),(R Z4588 u36 36),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1654 u94 94),(R (R Z5490 u22 22) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2662,Z7280,Z2662,Z2662⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3754,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z982 91),(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R Z6843 u34 34) u98 98),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨Z2875,(R (R Z7644 u34 34) u98 98),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4003 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1219,(R (R Z4892 u8 8) u72 72),Z1219,Z1219⟩,⟨(R Z2379 u102 102),(R (R Z6995 u34 34) u98 98),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3138 121),Z7774,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z634,(R Z4322 u22 22),Z634,Z634⟩,⟨(R u30 Z1506 30),Z5182,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u57 Z2499 57),Z7158,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3282⟩,⟨⟨Z752,(R Z4696 u120 120),Z752,Z752⟩,⟨Z1801,(R (R Z5770 u36 36) u120 120),Z1801,Z1801⟩,⟨(R Z2699 u120 120),Z7335,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3472⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3816,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1034,(R (R Z4827 u8 8) u72 72),Z1034,Z1034⟩,⟨Z2162,(R (R Z6867 u44 44) u108 108),Z2162,Z2162⟩,⟨(R u121 Z2933 121),(R (R Z7668 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z492,(R (R (R Z4035 u8 8) u72 72) u120 120),Z492,Z492⟩,⟨(R u30 (R u18 Z1324 18) 30),Z4978,(R u30 (R u18 Z1324 18) 30),(R u30 (R u18 Z1324 18) 30)⟩,⟨Z2408,Z7037,Z2408,Z2408⟩,⟨Z3187,(R (R Z7798 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z671,Z4416,Z671,Z671⟩,⟨(R u27 Z1564 27),(R Z5353 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2589 u82 82),(R (R Z7192 u34 34) u98 98),(R Z2589 u82 82),(R Z2589 u82 82)⟩,(R Z3314 u120 120)⟩,⟨⟨Z774,(R (R Z4738 u8 8) u72 72),Z774,Z774⟩,⟨(R u37 Z1880 37),(R Z5871 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2774 u38 38),Z7365,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z815,(R (R Z4765 u8 8) u72 72),Z815,Z815⟩,⟨(R u37 Z1969 37),Z6762,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2827,(R (R Z7424 u34 34) u98 98),Z2827,Z2827⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3862,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1148,(R (R Z4850 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u37 Z2294 37),Z6902,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2979 121),(R (R Z7742 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4148,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1398 27),Z5081,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2438,(R (R Z7075 u44 44) u108 108),Z2438,Z2438⟩,⟨Z3245,(R (R Z7832 u44 44) u108 108),Z3245,Z3245⟩⟩,⟨⟨(R u30 Z691 30),Z4536,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1621 30),(R Z5432 u22 22),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R Z2644 u123 123),Z7260,(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3373⟩⟩,⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨Z936,(R (R Z4787 u8 8) u72 72),Z936,Z936⟩,⟨Z2009,(R (R Z6819 u34 34) u98 98),Z2009,Z2009⟩,⟨Z2863,(R (R Z7468 u44 44) u108 108),Z2863,Z2863⟩⟩,⟨⟨Z346,(R (R Z3980 u8 8) u72 72),Z346,Z346⟩,⟨Z1193,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1193,Z1193⟩,⟨Z2345,(R (R Z6939 u44 44) u108 108),Z2345,Z2345⟩,⟨(R (R Z3103 u108 108) u123 123),(R (R Z7759 u34 34) u98 98),(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z602,Z4268,Z602,Z602⟩,⟨(R u91 Z1430 91),Z5159,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2471,(R (R Z7138 u44 44) u108 108),Z2471,Z2471⟩,Z3269⟩,⟨⟨Z724,(R Z4636 u120 120),Z724,Z724⟩,⟨(R Z1658 u94 94),(R (R Z5503 u22 22) u120 120),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2677,Z7287,Z2677,Z2677⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3762,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z995,(R (R (R Z4811 u8 8) u22 22) u72 72),Z995,Z995⟩,⟨(R u57 Z2083 57),(R (R Z6847 u34 34) u98 98),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2879,(R (R Z7648 u34 34) u98 98),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R (R Z4899 u8 8) u72 72) u120 120),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2383,(R (R Z7002 u44 44) u108 108),Z2383,Z2383⟩,⟨(R u121 Z3149 121),(R (R Z7779 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4344 u22 22),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u30 Z1513 30),(R Z5189 u120 120),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u121 Z2525 121),Z7167,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3291⟩,⟨⟨Z757,(R Z4716 u120 120),Z757,Z757⟩,⟨Z1814,(R Z5782 u36 36),Z1814,Z1814⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7339,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3493⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3823,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1038 u82 82),(R (R Z4833 u8 8) u72 72),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R (R Z2169 u98 98) u108 108),Z6871,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7672 u44 44) u108 108),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z499,(R (R Z4042 u8 8) u72 72),Z499,Z499⟩,⟨(R (R Z1356 u89 89) u94 94),Z4989,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨Z2414,(R (R Z7046 u44 44) u108 108),Z2414,Z2414⟩,⟨Z3198,Z7807,Z3198,Z3198⟩⟩,⟨⟨Z675,(R Z4456 u120 120),Z675,Z675⟩,⟨(R u27 Z1571 27),(R Z5375 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z7228 u34 34) u98 98),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3319⟩,⟨⟨Z778,(R (R Z4742 u8 8) u72 72),Z778,Z778⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6732,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7371,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z824 u72 72),(R (R Z4773 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u37 Z1973 37),Z6770,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2845,(R (R (R (R Z7446 u34 34) u44 44) u98 98) u108 108),Z2845,Z2845⟩⟩,⟨⟨(R Z294 u72 72),Z3868,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u21 Z1160 21),(R (R Z4854 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z2307 101),Z6912,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3052,(R (R Z7746 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z555 91),Z4168,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1402 27),Z5116,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2445,(R (R Z7111 u44 44) u108 108),Z2445,Z2445⟩,⟨Z3252,Z7840,Z3252,Z3252⟩⟩,⟨⟨Z702,Z4552,Z702,Z702⟩,⟨Z1640,(R Z5452 u22 22),Z1640,Z1640⟩,⟨Z2648,Z7266,Z2648,Z2648⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z964 91),(R (R Z4793 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6823,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2867,(R (R Z7472 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z3988 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1197 u85 85),(R (R Z4882 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2358,Z6943,Z2358,Z2358⟩,⟨(R u57 Z3112 57),(R (R Z7763 u34 34) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z612,Z4292,Z612,Z612⟩,⟨(R (R (R Z1494 u85 85) u89 89) u94 94),Z5172,(R (R (R Z1494 u85 85) u89 89) u94 94),(R (R (R Z1494 u85 85) u89 89) u94 94)⟩,⟨Z2481,(R (R Z7145 u44 44) u108 108),Z2481,Z2481⟩,Z3273⟩,⟨⟨Z728,Z4668,Z728,Z728⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5599,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2687,(R (R Z7300 u44 44) u108 108),Z2687,Z2687⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3784,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u18 Z1005 18),(R (R Z4815 u8 8) u72 72),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u121 Z2102 121),Z6852,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2915 57),(R (R Z7653 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z471,(R (R Z4020 u8 8) u72 72),Z471,Z471⟩,⟨Z1238,(R (R Z4903 u8 8) u72 72),Z1238,Z1238⟩,⟨Z2394,(R (R Z7017 u44 44) u108 108),Z2394,Z2394⟩,⟨(R u30 Z3168 30),Z7784,(R u30 Z3168 30),(R u30 Z3168 30)⟩⟩,⟨⟨Z647,(R Z4360 u22 22),Z647,Z647⟩,⟨(R u30 (R Z1524 u22 22) 30),Z5196,(R u30 (R Z1524 u22 22) 30),(R u30 (R Z1524 u22 22) 30)⟩,⟨Z2541,Z7176,Z2541,Z2541⟩,Z3297⟩,⟨⟨Z761,Z4726,Z761,Z761⟩,⟨Z1854,(R Z5849 u120 120),Z1854,Z1854⟩,⟨(R u101 Z2732 101),(R (R (R (R Z7355 u34 34) u44 44) u98 98) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3512⟩⟩,⟨⟨⟨Z183,Z3828,Z183,Z183⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R Z4837 u8 8) u72 72),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨Z2214,Z6876,Z2214,Z2214⟩,⟨(R u57 Z2949 57),Z7678,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z506,Z4051,Z506,Z506⟩,⟨(R u27 Z1371 27),Z5048,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2420,Z7050,Z2420,Z2420⟩,⟨(R Z3208 u94 94),(R (R Z7819 u44 44) u108 108),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u30 Z679 30),Z4472,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1586 91),(R Z5380 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2613,Z7233,Z2613,Z2613⟩,Z3326⟩,⟨⟨Z787,(R (R Z4750 u8 8) u72 72),Z787,Z787⟩,⟨(R u101 Z1897 101),(R (R Z6741 u44 44) u108 108),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7379 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3670,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z828 u72 72),(R (R Z4778 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 Z1987 101),Z6774,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2853 u120 120),(R (R Z7450 u34 34) u98 98),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z298 u102 102),Z3880,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1167,(R (R Z4858 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u101 Z2316 101),(R (R Z6925 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R (R Z3076 u44 44) u59 59),(R (R (R (R Z7751 u34 34) u44 44) u98 98) u108 108),(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨Z565,Z4183,Z565,Z565⟩,⟨(R u91 Z1422 91),Z5131,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2455,(R (R Z7128 u34 34) u98 98),Z2455,Z2455⟩,⟨(R Z3260 u123 123),Z7850,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z710,(R (R Z4576 u36 36) u120 120),Z710,Z710⟩,⟨Z1650,(R (R (R Z5469 u22 22) u36 36) u120 120),Z1650,Z1650⟩,⟨Z2654,(R (R Z7274 u44 44) u108 108),Z2654,Z2654⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3747,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z973 91),(R (R Z4798 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z2058 u102 102) u120 120),(R (R Z6839 u34 34) u98 98),(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,⟨Z2871,Z7478,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z3994 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1201,(R (R Z4887 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2371,Z6978,Z2371,Z2371⟩,⟨(R u57 Z3124 57),(R (R Z7767 u34 34) u98 98),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4308,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1499 u85 85) u89 89),Z5177,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2485,(R (R Z7154 u44 44) u108 108),Z2485,Z2485⟩,Z3277⟩,⟨⟨Z734,(R Z4680 u120 120),Z734,Z734⟩,⟨(R Z1786 u36 36),(R Z5734 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2694 u120 120),Z7305,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1022,(R (R Z4823 u8 8) u72 72),Z1022,Z1022⟩,⟨Z2117,(R (R Z6863 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u57 Z2926 57),Z7662,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z480,(R (R Z4028 u8 8) u72 72),Z480,Z480⟩,⟨(R (R Z1252 u72 72) u120 120),Z4926,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2403,(R (R Z7021 u44 44) u108 108),Z2403,Z2403⟩,⟨(R u30 Z3177 30),Z7789,(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩,⟨⟨Z666,Z4380,Z666,Z666⟩,⟨(R u27 Z1554 27),Z5328,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2562 u34 34),Z7183,(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3306⟩,⟨⟨Z770,(R (R Z4734 u8 8) u72 72),Z770,Z770⟩,⟨(R Z1867 u98 98),(R Z5858 u120 120),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2748 u85 85),(R (R Z7359 u34 34) u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3522⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3839,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R (R Z4842 u8 8) u72 72),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R (R Z2221 u108 108) u123 123),Z6882,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u57 Z2954 57),(R (R (R (R Z7734 u34 34) u44 44) u98 98) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z510,Z4124,Z510,Z510⟩,⟨(R u91 Z1380 91),Z5065,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2429,Z7059,Z2429,Z2429⟩,⟨Z3219,(R (R Z7823 u44 44) u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u30 Z683 30),(R Z4500 u120 120),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1596 91),(R Z5404 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2623,(R (R (R (R Z7250 u34 34) u44 44) u98 98) u108 108),Z2623,Z2623⟩,Z3341⟩,⟨⟨(R Z801 u8 8),(R (R Z4755 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 Z1902 101),Z6752,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2806,Z7383,Z2806,Z2806⟩,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3620,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z809,(R (R Z4761 u8 8) u72 72),Z809,Z809⟩,⟨(R u37 Z1960 37),Z6759,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2815,Z7392,Z2815,Z2815⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3859,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1145 u85 85) u94 94),(R (R Z4847 u8 8) u72 72),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u37 Z2284 37),(R (R Z6894 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2976 121),(R (R Z7739 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4140,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5075,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2434,Z7065,Z2434,Z2434⟩,⟨Z3239,(R (R Z7829 u44 44) u108 108),Z3239,Z3239⟩⟩,⟨⟨(R u30 Z688 30),Z4527,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1609 30),(R Z5413 u120 120),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2639,(R (R Z7255 u34 34) u98 98),Z2639,Z2639⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3694,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R (R Z4784 u8 8) u22 22) u72 72),(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R u18 (R Z904 u17 17) 18) u22 22)⟩,⟨(R u101 Z1998 101),Z6785,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2860,Z7462,Z2860,Z2860⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z3974 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1182,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1182,Z1182⟩,⟨Z2329,Z6930,Z2329,Z2329⟩,⟨(R Z3100 u123 123),(R (R Z7756 u34 34) u98 98),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z592,(R Z4256 u22 22),Z592,Z592⟩,⟨(R u91 Z1427 91),Z5137,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2465,(R (R Z7133 u34 34) u98 98),Z2465,Z2465⟩,Z3266⟩,⟨⟨(R Z721 u94 94),Z4596,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1655 u94 94),(R Z5491 u22 22),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2665,Z7281,Z2665,Z2665⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z985,(R (R (R Z4808 u8 8) u22 22) u72 72),Z985,Z985⟩,⟨(R u57 Z2067 57),(R (R Z6844 u34 34) u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2876,(R (R (R (R Z7645 u34 34) u44 44) u98 98) u108 108),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4004 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z4896 u8 8) u72 72),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R Z2380 u102 102),(R (R Z6996 u34 34) u98 98),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3142 121),(R (R Z7776 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z637,(R Z4324 u22 22),Z637,Z637⟩,⟨(R u30 Z1507 30),(R Z5183 u120 120),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u121 Z2516 121),Z7160,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3283⟩,⟨⟨Z753,Z4700,Z753,Z753⟩,⟨Z1811,(R (R Z5775 u36 36) u120 120),Z1811,Z1811⟩,⟨Z2700,(R (R Z7336 u44 44) u108 108),Z2700,Z2700⟩,Z3475⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3817,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1035,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1035,Z1035⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6868 u44 44) u108 108),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2939 121),(R (R Z7669 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z496,(R (R (R Z4036 u8 8) u72 72) u120 120),Z496,Z496⟩,⟨Z1349,Z4980,Z1349,Z1349⟩,⟨Z2409,Z7038,Z2409,Z2409⟩,⟨Z3192,(R (R Z7801 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨Z672,Z4424,Z672,Z672⟩,⟨(R u27 Z1565 27),Z5366,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2590 u82 82) u98 98),(R (R Z7195 u44 44) u108 108),(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,(R Z3315 u120 120)⟩,⟨⟨Z775,(R (R Z4739 u8 8) u72 72),Z775,Z775⟩,⟨(R u37 Z1882 37),Z6719,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7366,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z816,(R (R Z4766 u8 8) u72 72),Z816,Z816⟩,⟨(R u37 Z1970 37),Z6763,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2829,(R (R Z7427 u44 44) u108 108),Z2829,Z2829⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3863,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 Z1151 21),(R (R Z4851 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z2296 37),(R (R Z6907 u34 34) u98 98),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2980 121),(R (R Z7743 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4156,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1399 27),(R Z5084 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2439,(R (R Z7108 u34 34) u98 98),Z2439,Z2439⟩,⟨Z3246,Z7834,Z3246,Z3246⟩⟩,⟨⟨Z698,(R Z4540 u120 120),Z698,Z698⟩,⟨(R u30 Z1622 30),(R Z5441 u22 22),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R Z2645 u123 123),Z7261,(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z941 27),(R (R Z4788 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2011,Z6820,Z2011,Z2011⟩,⟨Z2864,(R (R Z7469 u44 44) u108 108),Z2864,Z2864⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z3982 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1194,(R (R Z4874 u8 8) u72 72),Z1194,Z1194⟩,⟨Z2348,Z6940,Z2348,Z2348⟩,⟨Z3105,(R (R Z7760 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z603,Z4272,Z603,Z603⟩,⟨Z1446,Z5162,Z1446,Z1446⟩,⟨Z2475,Z7140,Z2475,Z2475⟩,Z3270⟩,⟨⟨Z725,Z4652,Z725,Z725⟩,⟨Z1659,(R (R Z5505 u22 22) u120 120),Z1659,Z1659⟩,⟨Z2681,Z7290,Z2681,Z2681⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 Z1001 18),(R (R (R Z4812 u8 8) u22 22) u72 72),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u121 Z2093 121),(R (R Z6849 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2881,(R (R Z7649 u34 34) u98 98),Z2881,Z2881⟩⟩,⟨⟨(R Z455 u89 89),(R (R Z4014 u8 8) u72 72),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1228,(R (R (R Z4900 u8 8) u72 72) u120 120),Z1228,Z1228⟩,⟨Z2388,Z7004,Z2388,Z2388⟩,⟨(R u121 Z3150 121),(R (R Z7780 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4348 u22 22),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u30 Z1516 30),Z5190,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u121 Z2529 121),Z7169,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3293⟩,⟨⟨Z758,(R Z4718 u120 120),Z758,Z758⟩,⟨Z1817,(R (R Z5783 u36 36) u120 120),Z1817,Z1817⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7341,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3495⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3824,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1039 u82 82),(R (R (R Z4834 u8 8) u72 72) u120 120),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z2170,Z6873,Z2170,Z2170⟩,⟨Z2946,Z7673,Z2946,Z2946⟩⟩,⟨⟨Z501,(R (R Z4044 u8 8) u72 72),Z501,Z501⟩,⟨(R (R Z1357 u82 82) u89 89),(R Z4998 u120 120),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2415,Z7047,Z2415,Z2415⟩,⟨Z3201,Z7810,Z3201,Z3201⟩⟩,⟨⟨Z676,Z4460,Z676,Z676⟩,⟨(R u91 Z1580 91),(R Z5376 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2594,Z7230,Z2594,Z2594⟩,Z3321⟩,⟨⟨Z780,(R (R Z4745 u8 8) u72 72),Z780,Z780⟩,⟨(R u101 Z1894 101),(R (R Z6738 u34 34) u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2784,Z7372,Z2784,Z2784⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z825 u72 72),(R (R Z4775 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u37 Z1974 37),Z6771,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2847,(R (R Z7447 u34 34) u98 98),Z2847,Z2847⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3874,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u21 Z1162 21),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z2310 101),Z6917,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R (R Z3073 u44 44) u59 59),(R (R (R (R Z7748 u34 34) u44 44) u98 98) u108 108),(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩,⟨⟨(R u91 Z557 91),Z4172,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1403 27),(R Z5117 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2449,Z7113,Z2449,Z2449⟩,⟨Z3257,Z7846,Z3257,Z3257⟩⟩,⟨⟨Z704,(R Z4564 u36 36),Z704,Z704⟩,⟨Z1641,(R Z5462 u22 22),Z1641,Z1641⟩,⟨Z2649,Z7267,Z2649,Z2649⟩,Z3382⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3742,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u91 Z967 91),(R (R (R Z4795 u8 8) u72 72) u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6824,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2868,(R (R Z7473 u44 44) u108 108),Z2868,Z2868⟩⟩,⟨⟨Z352,(R (R (R Z3990 u8 8) u22 22) u72 72),Z352,Z352⟩,⟨(R Z1198 u85 85),(R (R Z4883 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2359,Z6944,Z2359,Z2359⟩,⟨(R u57 Z3117 57),(R (R Z7764 u34 34) u98 98),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z613 u108 108),Z4296,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R (R Z1495 u85 85) u89 89) u94 94),(R Z5174 u120 120),(R (R (R Z1495 u85 85) u89 89) u94 94),(R (R (R Z1495 u85 85) u89 89) u94 94)⟩,⟨(R Z2482 u108 108),Z7147,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3274⟩,⟨⟨Z729,Z4671,Z729,Z729⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5659 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2688,Z7301,Z2688,Z2688⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3786,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1008,(R (R Z4819 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u121 Z2106 121),Z6855,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2916 57),Z7654,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z472,(R (R Z4022 u8 8) u72 72),Z472,Z472⟩,⟨(R Z1249 u120 120),Z4908,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2395,(R (R Z7018 u44 44) u108 108),Z2395,Z2395⟩,⟨Z3172,Z7786,Z3172,Z3172⟩⟩,⟨⟨Z648,(R Z4368 u22 22),Z648,Z648⟩,⟨(R u30 (R Z1525 u22 22) 30),(R Z5209 u22 22),(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨(R u18 Z2548 18),(R (R Z7178 u34 34) u98 98),(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3300⟩,⟨⟨Z764,Z4728,Z764,Z764⟩,⟨Z1863,(R Z5853 u120 120),Z1863,Z1863⟩,⟨(R u101 Z2734 101),(R (R Z7356 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3517⟩⟩,⟨⟨⟨Z187,Z3829,Z187,Z187⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R Z4838 u8 8) u72 72),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R (R Z2217 u108 108) u123 123),Z6877,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u57 Z2950 57),Z7680,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z507,Z4067,Z507,Z507⟩,⟨(R u27 Z1374 27),Z5050,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2421,Z7051,Z2421,Z2421⟩,⟨(R Z3209 u94 94),(R (R Z7820 u44 44) u108 108),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z680,(R Z4474 u36 36),Z680,Z680⟩,⟨(R u91 Z1590 91),(R Z5381 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2616 u59 59),Z7234,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3327⟩,⟨⟨Z796,(R (R Z4751 u8 8) u72 72),Z796,Z796⟩,⟨(R u101 Z1898 101),Z6743,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7380 u44 44) u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3689,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z829 u72 72),(R (R (R Z4780 u8 8) u72 72) u120 120),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 Z1988 101),Z6775,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2854 u120 120),(R (R Z7451 u34 34) u98 98),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨Z1168,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1168,Z1168⟩,⟨(R u101 Z2317 101),Z6926,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3089,(R (R (R (R Z7752 u34 34) u44 44) u98 98) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z570,Z4184,Z570,Z570⟩,⟨(R u91 Z1423 91),Z5132,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2458 u44 44),(R (R Z7129 u34 34) u98 98),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R Z3262 u123 123),Z7851,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z712,(R Z4578 u36 36),Z712,Z712⟩,⟨Z1651,(R (R Z5470 u22 22) u36 36),Z1651,Z1651⟩,⟨Z2656,(R (R Z7275 u44 44) u108 108),Z2656,Z2656⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3749,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z977 91),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z2059 u72 72) u102 102),(R (R Z6840 u34 34) u98 98),(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨Z2872,Z7481,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z3996 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1206,(R (R Z4888 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2374,(R (R Z6992 u34 34) u98 98),Z2374,Z2374⟩,⟨(R u121 Z3132 121),(R (R Z7768 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z617 u108 108),Z4312,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u30 Z1501 30),(R Z5179 u120 120),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2486 u108 108),(R (R Z7155 u44 44) u108 108),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3278⟩,⟨⟨Z739,Z4684,Z739,Z739⟩,⟨(R Z1787 u36 36),Z5744,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2695 u120 120),Z7306,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,(R (R Z4824 u8 8) u72 72),Z1025,Z1025⟩,⟨Z2124,(R (R Z6864 u44 44) u108 108),Z2124,Z2124⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7663,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z486,(R (R Z4030 u8 8) u72 72),Z486,Z486⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z4960 u22 22),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2404,Z7022,Z2404,Z2404⟩,⟨(R u30 Z3178 30),Z7790,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z668,Z4400,Z668,Z668⟩,⟨(R u27 Z1558 27),Z5345,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2568,Z7184,Z2568,Z2568⟩,Z3309⟩,⟨⟨Z771,(R (R Z4735 u8 8) u72 72),Z771,Z771⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5863 u120 120),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2753,(R (R Z7360 u34 34) u98 98),Z2753,Z2753⟩,Z3524⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3840,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1137,(R (R Z4843 u8 8) u72 72),Z1137,Z1137⟩,⟨(R Z2222 u123 123),Z6885,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u57 Z2955 57),(R (R Z7735 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z511,Z4127,Z511,Z511⟩,⟨(R u91 Z1381 91),Z5066,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2430,(R (R Z7061 u44 44) u108 108),Z2430,Z2430⟩,⟨Z3231,(R (R Z7824 u44 44) u108 108),Z3231,Z3231⟩⟩,⟨⟨Z684,Z4504,Z684,Z684⟩,⟨(R u91 Z1597 91),Z5405,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2626,(R (R Z7251 u34 34) u98 98),Z2626,Z2626⟩,Z3351⟩,⟨⟨(R Z803 u8 8),(R (R Z4756 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1903 101),(R (R Z6754 u34 34) u98 98),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2807,Z7384,Z2807,Z2807⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31210 ok31210)
