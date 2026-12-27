import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s25839 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155772432480) (lf 57349) (lf 57349)) (node (lf 10920724719606218145800) (lf 9372063014101892137072) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 16040714439) (lf 999883785980035086) (lf 16040714439) (lf 16040714439)) (lf 16443416757)) (node (node (lf 17985536013) (lf 1117024658312331376) (lf 17985536013) (lf 17985536013)) (node (lf 130854635823270) (lf 12013830180) (lf 130854635823270) (lf 130854635823270)) (node (lf 16846151899) (lf 108861583835156) (lf 16846151899) (lf 16846151899)) (lf 141304358985951)) (node (node (lf 18143619751945) (lf 963857192145567774) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362543145) (lf 6936642379230459625480) (lf 4362543145) (lf 4362543145)) (node (lf 15101304993) (lf 8707655926492527198244) (lf 15101304993) (lf 15101304993)) (lf 3293453)) (node (node (lf 1318945) (lf 9297996777246626889772) (lf 1318945) (lf 1318945)) (node (lf 12953575583) (lf 9445399575458545303564) (lf 12953575583) (lf 12953575583)) (node (lf 110621361578709332567834670) (lf 122060555403356) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3227993))) (node (node (node (lf 1335431) (lf 1134993976845107230) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 806232303625043980) (lf 1417261) (lf 1417261)) (node (lf 14832804051) (lf 990882084149297166) (lf 14832804051) (lf 14832804051)) (lf 8523849851)) (node (node (lf 1450121) (lf 1116978479696379928) (lf 1450121) (lf 1450121)) (node (lf 11879702697) (lf 12617932860) (lf 11879702697) (lf 11879702697)) (node (lf 139103322218709) (lf 6493974574551758274586) (lf 139103322218709) (lf 139103322218709)) (lf 70927023808625)) (node (node (lf 1270064576834265106) (lf 837768497206870068) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 105016045559963) (lf 8707583853505326350344) (lf 105016045559963) (lf 105016045559963)) (node (lf 15369789605) (lf 130852890460196) (lf 15369789605) (lf 15369789605)) (lf 3277083)) (node (node (lf 10805813401) (lf 7084360467899201519662) (lf 10805813401) (lf 10805813401)) (node (lf 96718788228421268288241696) (lf 90169349013516) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 9372022478413690945710) (lf 3195245))) (node (node (node (lf 11074117765) (lf 864786795295408174) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416781) (lf 103366105989134) (lf 59926672416781) (lf 59926672416781)) (node (lf 1108007568553853078) (lf 14764703758) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 70926889492573)) (node (node (lf 10182836929063844724740) (lf 7822194189957278826520) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1532083) (lf 1153042462899437660) (lf 1532083) (lf 1532083)) (node (lf 123710025195735) (lf 8781541976481743814682) (lf 123710025195735) (lf 123710025195735)) (lf 141304359002353)) (node (node (lf 121508719730843) (lf 1144037461124431968) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311925) (lf 7305757404690416893960) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040960235) (lf 9445723854422925869104) (lf 16040960235) (lf 16040960235)) (lf 3162411)) (node (node (lf 88253503491431971867082756) (lf 9297996781644673400884) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15302557828) (lf 8117459182130410602508) (lf 15302557828) (lf 15302557828)) (lf 111830139851395718072385586) (lf 3391869))) (node (node (node (lf 13356032135) (lf 1080969473014235200) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877965025420) (lf 12013699092) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8120868889) (lf 87970862596116) (lf 8120868889) (lf 8120868889)) (lf 139104664527069)) (node (node (lf 7822230220957683957892) (lf 8265105198911463276568) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515687) (lf 7305541231908302716936) (lf 1515687) (lf 1515687)) (node (lf 70925010329693) (lf 96767761055776) (lf 70925010329693) (lf 70925010329693)) (lf 141303419248833)) (node (node (lf 52229017165851) (lf 9297942731852075089960) (lf 52229017165851) (lf 52229017165851)) (node (lf 103915996946589) (lf 8707863076682223829000) (lf 103915996946589) (lf 103915996946589)) (node (lf 139104127639781) (lf 130854501072956) (lf 139104127639781) (lf 139104127639781)) (lf 3408183)) (node (node (lf 3154452519) (lf 9372062987713613070400) (lf 3154452519) (lf 3154452519)) (node (lf 1695883) (lf 140746884644876) (lf 1695883) (lf 1695883)) (lf 9224480056518695862450) (lf 837753102903230488)))) (node (node (node (node (lf 155655) (lf 139648446849150) (lf 155655) (lf 155655)) (node (lf 828759099802173604) (lf 1112470480947937288) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1974497) (lf 1153006175592333326) (lf 1974497) (lf 1974497)) (lf 2040055)) (node (node (lf 43433863667727) (lf 1144050654123114616) (lf 43433863667727) (lf 43433863667727)) (node (lf 62125695688745) (lf 1112497971423395888) (lf 62125695688745) (lf 62125695688745)) (node (lf 9224371956933029675162) (lf 120956211920916) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 140204578693311)) (node (node (lf 84122774184073) (lf 774711505353801768) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622761) (lf 81372987424776) (lf 12416622761) (lf 12416622761)) (node (lf 6778806307) (lf 8707709969688055742500) (lf 6778806307) (lf 6778806307)) (lf 3244303)) (node (node (lf 53330676293657) (lf 9150449846254446313516) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325179) (lf 8117261023746805940236) (lf 17114325179) (lf 17114325179)) (node (lf 140203907735787) (lf 130856648556636) (lf 140203907735787) (lf 140203907735787)) (lf 3277149))) (node (node (node (lf 729663413244969092) (lf 864783496760524840) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 7315267629) (lf 999897532962947084) (lf 7315267629) (lf 7315267629)) (node (lf 14832803989) (lf 999895880608120846) (lf 14832803989) (lf 14832803989)) (lf 16980599019)) (node (node (lf 1543675923) (lf 6641539518842936737816) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766697) (lf 13288128563) (lf 106114751766697) (lf 106114751766697)) (node (lf 1135030266232520916) (lf 8781388854094412939290) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70927023743041)) (node (node (lf 8043618172539944263818) (lf 1008908581582143546) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126004373065261234) (lf 8191093033839028895752) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16443547813) (lf 103365904662576) (lf 16443547813) (lf 16443547813)) (lf 3178785)) (node (node (lf 12953329817) (lf 9150422825756193669166) (lf 12953329817) (lf 12953329817)) (node (lf 141300197728433) (lf 7305703363693911605260) (lf 141300197728433) (lf 141300197728433)) (lf 70926084202545) (lf 3285391))) (node (node (node (lf 1351813) (lf 1116988374428614702) (lf 1351813) (lf 1351813)) (node (lf 103915728511141) (lf 1466382) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839167513) (lf 15838576654) (lf 5839167513) (lf 5839167513)) (lf 68726792364093)) (node (node (lf 10182981059645284720644) (lf 9150359763266782461976) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33538661720085) (lf 15839158380) (lf 33538661720085) (lf 33538661720085)) (node (lf 140202833862863) (lf 8707863086577828479002) (lf 140202833862863) (lf 140202833862863)) (lf 141304358969569)) (node (node (lf 121508719763613) (lf 6420241643651337650206) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187765) (lf 8117459179931387346952) (lf 106115557187765) (lf 106115557187765)) (node (lf 16846282987) (lf 129754184122416) (lf 16846282987) (lf 16846282987)) (lf 3326251)) (node (node (lf 125905424130211) (lf 8265006138411358617658) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023044231) (lf 8781541968785162420236) (lf 127008023044231) (lf 127008023044231)) (lf 2007251) (lf 3383707))) (node (node (node (lf 9740061028098481635332) (lf 1008922874092453972) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288719375) (lf 1153019920830693396) (lf 3288719375) (lf 3288719375)) (node (lf 991257) (lf 7305649324896429572116) (lf 991257) (lf 991257)) (lf 9445872513900345131228)) (node (node (lf 10671562903) (lf 8412724187497681911832) (lf 10671562903) (lf 10671562903)) (node (lf 1466535) (lf 9445363544462503018504) (lf 1466535) (lf 1466535)) (node (lf 70925010329633) (lf 8191246169420499304480) (lf 70925010329633) (lf 70925010329633)) (lf 9482770504547611443392)) (node (node (lf 17044242358287) (lf 8264925065921484406828) (lf 17044242358287) (lf 17044242358287)) (node (lf 7084401006900703232156) (lf 130851011411976) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 132507057823917) (lf 8707854103567829532742) (lf 132507057823917) (lf 132507057823917)) (lf 3440955)) (node (node (lf 11342766215) (lf 9150593983432754987092) (lf 11342766215) (lf 11342766215)) (node (lf 128657491869834) (lf 720657306387382286) (lf 128657491869834) (lf 128657491869834)) (lf 8389566565) (lf 1080947482781679640)))) (node (node (node (node (lf 548899) (lf 810734803673841694) (lf 548899) (lf 548899)) (node (lf 3959808045) (lf 846775145363636232) (lf 3959808045) (lf 3959808045)) (node (lf 14295916691) (lf 990879885126008846) (lf 14295916691) (lf 14295916691)) (lf 8658034805)) (node (node (lf 1216014783430770703) (lf 774704908015599640) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 62126769446957) (lf 16577331248) (lf 62126769446957) (lf 62126769446957)) (node (lf 12839492374438441861204) (lf 8707863083279293595668) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445881521099733975230)) (node (node (lf 828746454143238280) (lf 1080956280015552552) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526425) (lf 6493947543058389352456) (lf 12953526425) (lf 12953526425)) (node (lf 15772475619) (lf 8707755005684329529380) (lf 15772475619) (lf 15772475619)) (lf 3178773)) (node (node (lf 10625756967207516225560) (lf 8855446056262632734764) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1581121) (lf 8781343810401557757964) (lf 1581121) (lf 1581121)) (node (lf 140203907735727) (lf 130856782774366) (lf 140203907735727) (lf 140203907735727)) (lf 3211615))) (node (node (node (lf 2483101701) (lf 837764098019508268) (lf 2483101701) (lf 2483101701)) (node (lf 4094009357) (lf 1112518859728715788) (lf 4094009357) (lf 4094009357)) (node (lf 1761367) (lf 1153018270220419086) (lf 1761367) (lf 1761367)) (lf 17114816731)) (node (node (lf 10403094675) (lf 8264852997332330070040) (lf 10403094675) (lf 10403094675)) (node (lf 16174686381) (lf 1112519963132674118) (lf 16174686381) (lf 16174686381)) (node (lf 1135030266232471708) (lf 8781442897289941483546) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70926889590849)) (node (node (lf 88521223397517) (lf 1008911880117026880) (lf 88521223397517) (lf 88521223397517)) (node (lf 1548349) (lf 9445471630853560107016) (lf 1548349) (lf 1548349)) (node (lf 131407143297191) (lf 8191246178216592326704) (lf 131407143297191) (lf 131407143297191)) (lf 3178789)) (node (node (lf 303139) (lf 9298023799943902789678) (lf 303139) (lf 303139)) (node (lf 9445602264933595545760) (lf 8707655913298387664908) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 132507192107185) (lf 3391859))) (node (node (node (lf 2617319431) (lf 1008905281906409524) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577741) (lf 135805658841102) (lf 130304007577741) (lf 130304007577741)) (node (lf 991319) (lf 1153052355081388046) (lf 991319) (lf 991319)) (lf 141304224768221)) (node (node (lf 99516339658901) (lf 8264925054926368129048) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996881045) (lf 17181335680) (lf 103915996881045) (lf 103915996881045)) (node (lf 9371954918371161194702) (lf 140747824168986) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358772929)) (node (node (lf 121508719730829) (lf 8855301933377975222302) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399665325) (lf 8781541966586139164680) (lf 103916399665325) (lf 103916399665325)) (node (lf 68727060930605) (lf 9445804919216218685488) (lf 68727060930605) (lf 68727060930605)) (lf 3309873)) (node (node (lf 125905424130181) (lf 8855446067257749012544) (lf 125905424130181) (lf 125905424130181)) (node (lf 126458200121478) (lf 8707854071681992327180) (lf 126458200121478) (lf 126458200121478)) (lf 2023635) (lf 10470121539))) (node (node (node (lf 11342651529) (lf 1035945571368353878) (lf 11342651529) (lf 11342651529)) (node (lf 61026184060943) (lf 1062947928685772826) (lf 61026184060943) (lf 61026184060943)) (node (lf 8255152219) (lf 8117360107336654782484) (lf 8255152219) (lf 8255152219)) (lf 9335178535360133824700)) (node (node (lf 14429642899) (lf 9150666008041444212760) (lf 14429642899) (lf 14429642899)) (node (lf 2023615) (lf 792708304429236232) (lf 2023615) (lf 2023615)) (node (lf 8657838113) (lf 129753110380576) (lf 8657838113) (lf 8657838113)) (lf 3383707)) (node (node (lf 122606352326811) (lf 9371729710346070769708) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564735) (lf 9445804897225986129928) (lf 1564735) (lf 1564735)) (node (lf 1080994218402152620) (lf 8707863110767084290118) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3408193)) (node (node (lf 15503515783) (lf 8855473100950141190230) (lf 15503515783) (lf 15503515783)) (node (lf 5302181903) (lf 9932275726) (lf 5302181903) (lf 5302181903)) (lf 16712114405) (lf 86871888715806)))) (node (node (node (node (lf 1204357) (lf 963857191004717086) (lf 1204357) (lf 1204357)) (node (lf 1342130966160048162) (lf 16577003528) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1744981) (lf 1071944679626637326) (lf 1744981) (lf 1744981)) (lf 1153058410315284664)) (node (node (lf 1319053) (lf 954848893110747160) (lf 1319053) (lf 1319053)) (node (lf 11216124835161333678124) (lf 1153018270221000752) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 123709890978005) (lf 130851816718356) (lf 123709890978005) (lf 123709890978005)) (lf 70927023841401)) (node (node (lf 50031738740763) (lf 837765198671986734) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622809) (lf 8707556831907562078216) (lf 16711622809) (lf 16711622809)) (node (lf 59930162520101) (lf 122056797306916) (lf 59930162520101) (lf 59930162520101)) (lf 3326229)) (node (node (lf 10805829785) (lf 9150666019036560490540) (lf 10805829785) (lf 10805829785)) (node (lf 35737953509409) (lf 8707583855704349605900) (lf 35737953509409) (lf 35737953509409)) (node (lf 9372026984762366017710) (lf 130857722298476) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3391845))) (node (node (node (lf 10000343173) (lf 1116987274916986924) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 98416222961678) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976533143) (lf 13288128526) (lf 122609976533143) (lf 122609976533143)) (lf 9372081034554964132026)) (node (node (lf 7748434236364146507923) (lf 8264898033328603856920) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 434227) (lf 1062970470351863900) (lf 434227) (lf 434227)) (node (lf 69825498701855) (lf 8781496940485470027802) (lf 69825498701855) (lf 69825498701855)) (lf 70926621089857)) (node (node (lf 103914386186389) (lf 1008923974744932438) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064504365) (lf 96766150443016) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925227) (lf 8191345257408394657840) (lf 1925227) (lf 1925227)) (lf 3326245)) (node (node (lf 1351717) (lf 9298194936729743179822) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 8117414146134136815628) (lf 581699) (lf 581699)) (lf 141303419347121) (lf 3449251))) (node (node (node (lf 10134560903) (lf 1135009370007896122) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884109) (lf 1112497969544347668) (lf 130304812884109) (lf 130304812884109)) (node (lf 8120967253) (lf 8707556838504631844884) (lf 8120967253) (lf 8120967253)) (lf 141304224719085)) (node (node (lf 117110136348821) (lf 8265006119719660945432) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 5460866824533992112136) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9371954918370892693662) (lf 90170691190816) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224686273)) (node (node (lf 8117414157133615939724) (lf 6420241649148895789096) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557138605) (lf 8707854069482969071624) (lf 106115557138605) (lf 106115557138605)) (node (lf 13429788193594314358828) (lf 120958896275516) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3424565)) (node (node (lf 8412526037914533249156) (lf 9150666030031676768320) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876635) (lf 8707863078881247084556) (lf 876635) (lf 876635)) (lf 2056371) (lf 711652308504789016))) (node (node (node (lf 1155085) (lf 1035951068926492768) (lf 1155085) (lf 1155085)) (node (lf 104465417232550) (lf 16577200160) (lf 104465417232550) (lf 104465417232550)) (node (lf 14832853203) (lf 9445525680646158417940) (lf 14832853203) (lf 14832853203)) (lf 115457138711704186634747998)) (node (node (lf 1253401) (lf 756691609286148126) (lf 1253401) (lf 1253401)) (node (lf 9076653869361316282518) (lf 1071931485486956552) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 17248821471) (lf 6936768495413189017636) (lf 17248821471) (lf 17248821471)) (lf 3178765)) (node (node (lf 999887088878043286) (lf 9297969755648862617644) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8523358271) (lf 8117234002149041668108) (lf 8523358271) (lf 8523358271)) (node (lf 1957999) (lf 130855172161606) (lf 1957999) (lf 1957999)) (lf 3162443)) (node (node (lf 26940786647049) (lf 9298276029010826690656) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695943) (lf 738675003700232206) (lf 1695943) (lf 1695943)) (lf 16980549845) (lf 102265051504698))))) (node (node (node (node (node (lf 155653) (lf 131951865454704) (lf 155653) (lf 155653)) (node (lf 97318121808009) (lf 9372081028500401651824) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040845519) (lf 10334978062) (lf 16040845519) (lf 16040845519)) (lf 991351)) (node (node (lf 147337511018500) (lf 1135039056821846128) (lf 147337511018500) (lf 147337511018500)) (node (lf 1450033) (lf 11006828580) (lf 1450033) (lf 1450033)) (node (lf 14967070875) (lf 8707754996888236507156) (lf 14967070875) (lf 14967070875)) (lf 141304358887647)) (node (node (lf 2214797333) (lf 1008893188419354654) (lf 2214797333) (lf 2214797333)) (node (lf 4362543129) (lf 7305577260705321746440) (lf 4362543129) (lf 4362543129)) (node (lf 17248821409) (lf 9445525689442251440164) (lf 17248821409) (lf 17248821409)) (lf 3326221)) (node (node (lf 35736342749209) (lf 7822284272944942678060) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114341567) (lf 6051225687487578062860) (lf 17114341567) (lf 17114341567)) (node (lf 110620845065368920025317422) (lf 8707863122861712195676) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3178845))) (node (node (node (lf 1204363) (lf 1144001176099864606) (lf 1204363) (lf 1204363)) (node (lf 3288703013) (lf 1112485874379390988) (lf 3288703013) (lf 3288703013)) (node (lf 121510330785941) (lf 999889283538255886) (lf 121510330785941) (lf 121510330785941)) (lf 8389615675)) (node (node (lf 1450145) (lf 1134992878205894680) (lf 1450145) (lf 1450145)) (node (lf 132503030849705) (lf 1112510067527876678) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709890928797) (lf 87971265249306) (lf 123709890928797) (lf 123709890928797)) (lf 70927023808609)) (node (node (lf 10404369013426501148690) (lf 864790094971142196) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 138001528627387) (lf 6493992579054663139336) (lf 138001528627387) (lf 138001528627387)) (node (lf 16443613413) (lf 140748495257636) (lf 16443613413) (lf 16443613413)) (lf 3293467)) (node (node (lf 12953329821) (lf 9150395804158429397038) (lf 12953329821) (lf 12953329821)) (node (lf 96718788228421268288176160) (lf 8707601870102859120652) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 1974385) (lf 3260781))) (node (node (node (lf 1155205) (lf 954858787842981934) (lf 1155205) (lf 1155205)) (node (lf 33538124849165) (lf 120958292295694) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510272597) (lf 14898937870) (lf 6510272597) (lf 6510272597)) (lf 70926889492541)) (node (node (lf 10182981044251920580612) (lf 8264916047727113371672) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1466531) (lf 14899634270) (lf 1466531) (lf 1466531)) (node (lf 140202833862875) (lf 120956614574106) (lf 140202833862875) (lf 140202833862875)) (lf 141304359002337)) (node (node (lf 88521223348365) (lf 1135043456009207928) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311917) (lf 8117414143935113560072) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906726115) (lf 122057602613296) (lf 15906726115) (lf 15906726115)) (lf 3195179)) (node (node (lf 88255274378863047984037892) (lf 8265006135112823734324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15302557828) (lf 8191246158425383026700) (lf 15302557828) (lf 15302557828)) (lf 2023669) (lf 3416479))) (node (node (node (lf 891803995751907463) (lf 1116998270033264704) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 1062952877763625100) (lf 9933086740) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 991329) (lf 8707583860102396117012) (lf 991329) (lf 991329)) (lf 139104664527037)) (node (node (lf 1237015) (lf 8855401009271242670104) (lf 1237015) (lf 1237015)) (node (lf 1515671) (lf 8190984947447971807240) (lf 1515671) (lf 1515671)) (node (lf 53332690051105) (lf 8781442900588476366880) (lf 53332690051105) (lf 53332690051105)) (lf 9482770506747171700928)) (node (node (lf 18144022421519) (lf 8265105207707556298792) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100905971885) (lf 8781650052977196253192) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307900350637) (lf 140750105870396) (lf 130307900350637) (lf 130307900350637)) (lf 3424567)) (node (node (lf 6912548903) (lf 9372081002112122585152) (lf 6912548903) (lf 6912548903)) (node (lf 1925339) (lf 8781713105571002810380) (lf 1925339) (lf 1925339)) (lf 8389599349) (lf 864774700667502616)))) (node (node (node (node (lf 286727) (lf 756691608145297438) (lf 286727) (lf 286727)) (node (lf 792726454291169416) (lf 806229004821676040) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16107962574) (lf 738678302235164686) (lf 16107962574) (lf 16107962574)) (lf 2089207)) (node (node (lf 1215997190170861574) (lf 1144052853146370172) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 62126769446959) (lf 1112510066051481648) (lf 62126769446959) (lf 62126769446959)) (node (lf 1810525) (lf 8707854076080038838292) (lf 1810525) (lf 1810525)) (lf 140203773386943)) (node (node (lf 101715094446217) (lf 783718704608559144) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 8707529810309797806088) (lf 12416622745) (lf 12416622745)) (node (lf 15504023779) (lf 8781496945983028166692) (lf 15504023779) (lf 15504023779)) (lf 3260687)) (node (node (lf 1297071879269629976) (lf 9298023798844391161900) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 12819226783) (lf 8191048000041778364428) (lf 12819226783) (lf 12819226783)) (node (lf 140203907735783) (lf 140752253354076) (lf 140203907735783) (lf 140203907735783)) (lf 3293533))) (node (node (node (lf 1089541) (lf 1008898684836642856) (lf 1089541) (lf 1089541)) (node (lf 4094009381) (lf 12013633548) (lf 4094009381) (lf 4094009381)) (node (lf 134705007206549) (lf 11811553294) (lf 134705007206549) (lf 134705007206549)) (lf 16980599003)) (node (node (lf 1812111379) (lf 6862900447727854010392) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833321) (lf 13289021510) (lf 132503030833321) (lf 132503030833321)) (node (lf 1008927827197329564) (lf 8117360110635189665818) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70927023611969)) (node (node (lf 8043618171440365453450) (lf 1116994972639232058) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 90169080578056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1099008066820260004) (lf 8707709976285125509168) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3211553)) (node (node (lf 15100813465) (lf 9297996778346138517550) (lf 15100813465) (lf 15100813465)) (node (lf 141300197728417) (lf 8117360102938608271372) (lf 141300197728417) (lf 141300197728417)) (lf 70926084186161) (lf 3309935))) (node (node (node (lf 1105927) (lf 1135002772938129454) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 974862) (lf 97318390243469) (lf 97318390243469)) (node (lf 794711) (lf 15972810766) (lf 794711) (lf 794711)) (lf 114852675792889672658419772)) (node (node (lf 86321931657363) (lf 9297933715856727310360) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593337380) (lf 15838666860) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140202833862815) (lf 8781650062872800903194) (lf 140202833862815) (lf 140202833862815)) (lf 141304358969537)) (node (node (lf 103914386137229) (lf 7895981169550786134046) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557187757) (lf 8191246156226359771144) (lf 106115557187757) (lf 106115557187757)) (node (lf 1126030764565946594) (lf 130853695766576) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3178801)) (node (node (lf 99517413499043) (lf 9298023806540972556346) (lf 99517413499043) (lf 99517413499043)) (node (lf 126458200178887) (lf 9445624755439914237964) (lf 126458200178887) (lf 126458200178887)) (lf 2007219) (lf 3408255))) (node (node (node (lf 10268778631) (lf 1117009265149542484) (lf 10268778631) (lf 10268778631)) (node (lf 7449485359) (lf 1112485875318915098) (lf 7449485359) (lf 7449485359)) (node (lf 12691900407449786155032) (lf 90169885884436) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 9445872513900345131196)) (node (node (lf 10268893319) (lf 8855446045267516456984) (lf 10268893319) (lf 10268893319)) (node (lf 1466519) (lf 693629111150690312) (lf 1466519) (lf 1466519)) (node (lf 8657838173) (lf 108862389141536) (lf 8657838173) (lf 8657838173)) (lf 3227907)) (node (node (lf 52228882915343) (lf 8855220876281263800364) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401697964) (lf 140746616209416) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 139104396091565) (lf 8781641079862801956934) (lf 139104396091565) (lf 139104396091565)) (lf 3309885)) (node (node (lf 15503532199) (lf 8486511197877514797142) (lf 15503532199) (lf 15503532199)) (node (lf 1695823) (lf 792714901499052046) (lf 1695823) (lf 1695823)) (lf 8389566517) (lf 1116976279800709144)))) (node (node (node (node (lf 9518817198302440767492) (lf 837756401438113822) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7181131821) (lf 990890333439754248) (lf 7181131821) (lf 7181131821)) (node (lf 14698602707) (lf 999887084514967566) (lf 14698602707) (lf 14698602707)) (lf 13872528070710259515448)) (node (node (lf 10805682313) (lf 783712107270357016) (lf 10805682313) (lf 10805682313)) (node (lf 62126769446953) (lf 1112519961656279088) (lf 62126769446953) (lf 62126769446953)) (node (lf 1567305453124927572) (lf 8781650059574266019860) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 9445881518900173848766)) (node (node (lf 828750302635278472) (lf 783720903631814700) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711688377) (lf 8117261021547782684680) (lf 16711688377) (lf 16711688377)) (node (lf 15504007331) (lf 8191345250811324891172) (lf 15504007331) (lf 15504007331)) (lf 3195157)) (node (node (lf 1297089473536073752) (lf 9150593961442522431532) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 35738221944865) (lf 9445426597056309575692) (lf 35738221944865) (lf 35738221944865)) (node (lf 140203773485287) (lf 140752387571806) (lf 140203773485287) (lf 140203773485287)) (lf 3277151))) (node (node (node (lf 1409392645) (lf 864785695783780396) (lf 1409392645) (lf 1409392645)) (node (lf 7315365933) (lf 1071955127001006092) (lf 7315365933) (lf 7315365933)) (node (lf 6376054855) (lf 990895278289027086) (lf 6376054855) (lf 6376054855)) (lf 17114816699)) (node (node (lf 14161191059) (lf 8855148807692109463576) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607913) (lf 14764703795) (lf 132504104607913) (lf 132504104607913)) (node (lf 1826911) (lf 9445525683944693301274) (lf 1826911) (lf 1826911)) (lf 70926889525313)) (node (node (lf 103914654638235) (lf 1080969474155085888) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026805) (lf 7305703361494888349704) (lf 35738222026805) (lf 35738222026805)) (node (lf 1108016365720846534) (lf 108863462883376) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3195173)) (node (node (lf 319523) (lf 8265105211006091182126) (lf 319523) (lf 319523)) (node (lf 9445602264933595480224) (lf 8781442889593360089100) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 17248952559) (lf 3252619))) (node (node (node (lf 1543626759) (lf 864793392365174842) (lf 1543626759) (lf 1543626759)) (node (lf 103915460010125) (lf 140749501890574) (lf 103915460010125) (lf 103915460010125)) (node (lf 712729) (lf 6493947549655459119124) (lf 712729) (lf 712729)) (lf 141304224768189)) (node (node (lf 117108525703317) (lf 8264952076524132401176) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759972) (lf 17181892736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8265145767599913156766) (lf 8781713113267584204826) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224751857)) (node (node (lf 6936696433977169445004) (lf 8265105202209998159902) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100906021045) (lf 9445624753240890982408) (lf 139100906021045) (lf 139100906021045)) (node (lf 13429734148749317144620) (lf 8117459208518689669180) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3326257)) (node (node (lf 125906229502117) (lf 9150593972437638709312) (lf 125906229502117) (lf 125906229502117)) (node (lf 581641) (lf 8781641047976964751372) (lf 581641) (lf 581641)) (lf 2023603) (lf 105562444947520))) (node (node (node (lf 756688309476966532) (lf 1080981567642140758) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3154436111) (lf 1112485875721568288) (lf 3154436111) (lf 3154436111)) (node (lf 6241869851) (lf 8191147083631627206676) (lf 6241869851) (lf 6241869851)) (lf 9445872510601273245884)) (node (node (lf 10671546503) (lf 9298239960631389061144) (lf 10671546503) (lf 10671546503)) (node (lf 1368215) (lf 846751500762988552) (lf 1368215) (lf 1368215)) (node (lf 15101321437) (lf 130852622024736) (lf 15101321437) (lf 15101321437)) (lf 3178761)) (node (node (lf 122608365609119) (lf 6862999537914772619308) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592315) (lf 9395355660) (lf 4362592315) (lf 4362592315)) (node (lf 1135039063399415980) (lf 8781650087062056714310) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3440961)) (node (node (lf 1384489) (lf 9150666042126304673878) (lf 1384489) (lf 1384489)) (node (lf 7449862223) (lf 1071938082556772366) (lf 7449862223) (lf 7449862223)) (lf 16712114389) (lf 94568470110252)))) (node (node (node (node (lf 1335429) (lf 1008893187278503966) (lf 1335429) (lf 1335429)) (node (lf 1342130966965370924) (lf 1153019920025387016) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 51132995624981) (lf 1153009474127265806) (lf 51132995624981) (lf 51132995624981)) (lf 136905708437688)) (node (node (lf 1450125) (lf 963856092365504536) (lf 1450125) (lf 1450125)) (node (lf 11216124835161333661736) (lf 1153057306105086000) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 139103322218715) (lf 140747421515796) (lf 139103322218715) (lf 139103322218715)) (lf 70927023841393)) (node (node (lf 1270046982769172498) (lf 864786796436258862) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1531963) (lf 8781343808202534502408) (lf 1531963) (lf 1531963)) (node (lf 1603345245797105700) (lf 8707863092075386617892) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3162395)) (node (node (lf 106113677910169) (lf 9372026947921477763116) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862534689) (lf 6493992581253686394892) (lf 70922862534689) (lf 70922862534689)) (node (lf 8855513644349823500462) (lf 140753327095916) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408231))) (node (node (node (lf 11074084997) (lf 1135001673426501676) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 98416625664014) (lf 59926672416805) (lf 59926672416805)) (node (lf 1108007568553951430) (lf 1071965570347876366) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2072701)) (node (node (lf 1220629) (lf 6420241640352802766872) (lf 1220629) (lf 1220629)) (node (lf 483379) (lf 1112518865097424988) (lf 483379) (lf 483379)) (node (lf 105785658228184424664186958) (lf 8191246166121964421146) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926620958785)) (node (node (lf 121506572230805) (lf 1080981568782991446) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860085) (lf 8707655911099364409352) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449976939) (lf 120958090969136) (lf 7449976939) (lf 7449976939)) (lf 3375401)) (node (node (lf 29140078370853) (lf 9298276001523035996206) (lf 29140078370853) (lf 29140078370853)) (node (lf 1867988) (lf 103363488743436) (lf 1867988) (lf 1867988)) (lf 16175177905) (lf 3187075))) (node (node (node (lf 11208302727) (lf 954868683447631936) (lf 11208302727) (lf 11208302727)) (node (lf 846773498580074636) (lf 999897533499818004) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6510256153) (lf 8781343814799604269076) (lf 6510256153) (lf 6510256153)) (lf 141304224719037)) (node (node (lf 6641530511650192507012) (lf 7896161310237346398232) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123072213014) (lf 5903588682303826657288) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9371950412022486253726) (lf 8707601881097975398432) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224555201)) (node (node (lf 8117414157133615890572) (lf 6641611585233067819048) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557138589) (lf 8781641045777941495816) (lf 106115557138589) (lf 106115557138589)) (node (lf 132507057873125) (lf 8781641074365243818044) (lf 132507057873125) (lf 132507057873125)) (lf 3473717)) (node (node (lf 8412526040113556504708) (lf 9298239982621621616704) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1486246157188972610) (lf 8781650055176219508748) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1859795) (lf 774702708119928856))) (node (node (node (lf 147337511018500) (lf 1117015862219309152) (lf 147337511018500) (lf 147337511018500)) (node (lf 130853696299174) (lf 1112518861070893088) (lf 130853696299174) (lf 130853696299174)) (node (lf 16846135515) (lf 8781496937186935144468) (lf 16846135515) (lf 16846135515)) (lf 115457138711704186634747966)) (node (node (lf 13745439023113) (lf 783713207050420254) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543157) (lf 5682263782215928414216) (lf 4362543157) (lf 4362543157)) (node (lf 15101321377) (lf 7305703376888051138596) (lf 15101321377) (lf 15101321377)) (lf 3195149)) (node (node (lf 999903581619609754) (lf 7084387488397454164012) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8523341855) (lf 81373255860236) (lf 8523341855) (lf 8523341855)) (node (lf 69826572574827) (lf 140750776959046) (lf 69826572574827) (lf 69826572574827)) (lf 3195211)) (node (node (lf 31338833158153) (lf 9372063005305799114848) (lf 31338833158153) (lf 31338833158153)) (node (lf 1827023) (lf 792718200033984526) (lf 1827023) (lf 1827023)) (lf 16980549813) (lf 105563586388032))))) (node (node (node (node (node (lf 286725) (lf 136349911965816) (lf 286725) (lf 286725)) (node (lf 101716168319113) (lf 9372081032898448162936) (lf 101716168319113) (lf 101716168319113)) (node (lf 16175079631) (lf 1062934181702746126) (lf 16175079631) (lf 16175079631)) (lf 1040503)) (node (node (lf 11611119757) (lf 1144046256076603504) (lf 11611119757) (lf 11611119757)) (node (lf 62125695688749) (lf 16577232932) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569883) (lf 8781541973183208931348) (lf 14698569883) (lf 14698569883)) (lf 141304358756543)) (node (node (lf 1677893641) (lf 1035914786183626782) (lf 1677893641) (lf 1677893641)) (node (lf 8120705081) (lf 8117233999950018412552) (lf 8120705081) (lf 8120705081)) (node (lf 1153045214564941984) (lf 8117414159328276348964) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162383)) (node (node (lf 53328528793625) (lf 7896071249239915102252) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325103) (lf 6493947545257412608012) (lf 12819325103) (lf 12819325103)) (node (lf 110621361578709332567638062) (lf 8781650099156684619868) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3195229))) (node (node (node (lf 1335435) (lf 774711504212951080) (lf 1335435) (lf 1335435)) (node (lf 4094042157) (lf 891811141905858572) (lf 4094042157) (lf 4094042157)) (node (lf 14295916693) (lf 11006148622) (lf 14295916693) (lf 14295916693)) (lf 8523833403)) (node (node (lf 96767761809544) (lf 6346391613663047041048) (lf 96767761809544) (lf 96767761809544)) (node (lf 12953460911) (lf 999907980940656710) (lf 12953460911) (lf 12953460911)) (node (lf 139103322218653) (lf 6493992588950267789338) (lf 139103322218653) (lf 139103322218653)) (lf 70927023808577)) (node (node (lf 6862900449933387776138) (lf 1135006072613863476) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001394393243) (lf 7305649318299359805448) (lf 138001394393243) (lf 138001394393243)) (node (lf 134706081079461) (lf 9445804912619148918820) (lf 134706081079461) (lf 134706081079461)) (lf 3326235)) (node (node (lf 15100813469) (lf 9297969756748374245422) (lf 15100813469) (lf 15100813469)) (node (lf 96718788228421268019740704) (lf 8781388846397831544844) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 70926084202605) (lf 3309933))) (node (node (node (lf 11074183301) (lf 1008901983371526190) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 122057803939854) (lf 59926403915789) (lf 59926403915789)) (node (lf 712789) (lf 1071978764487606286) (lf 712789) (lf 712789)) (lf 70926889361469)) (node (node (lf 10182981059645284720658) (lf 8412490000317058220056) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1466515) (lf 1071978769118249054) (lf 1466515) (lf 1466515)) (node (lf 140202833862871) (lf 8781641055673546145818) (lf 140202833862871) (lf 140202833862871)) (lf 141304359002305)) (node (node (lf 103914654638229) (lf 1144050655263965304) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570810925) (lf 103363220307976) (lf 68723570810925) (lf 68723570810925)) (node (lf 16846266603) (lf 8781650074967428808752) (lf 16846266603) (lf 16846266603)) (lf 3260715)) (node (node (lf 88255274414894044026257412) (lf 9298023803242437673012) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 108861046964236) (lf 1630279) (lf 1630279)) (lf 2056437) (lf 3539325))) (node (node (node (lf 1122313) (lf 1135012668542779456) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488437388) (lf 1062947928283119636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 794649) (lf 8781370836397368541204) (lf 794649) (lf 794649)) (lf 139104664395965)) (node (node (lf 5838675991) (lf 9150548914451132366872) (lf 5838675991) (lf 5838675991)) (node (lf 2023609) (lf 76974940848136) (lf 2023609) (lf 2023609)) (node (lf 8657838175) (lf 9445525687243228184608) (lf 8657838175) (lf 8657838175)) (lf 9482770506747171569856)) (node (node (lf 34636831121423) (lf 9150593959243499175976) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100905971869) (lf 9445732839631948070920) (lf 139100905971869) (lf 139100905971869)) (node (lf 139104127639725) (lf 8191345269503022563398) (lf 139104127639725) (lf 139104127639725)) (lf 3473719)) (node (node (lf 11342766243) (lf 8265105231896812109908) (lf 11342766243) (lf 11342766243)) (node (lf 1794187) (lf 9445795892225754628108) (lf 1794187) (lf 1794187)) (lf 8121131093) (lf 963853892469833752)))) (node (node (node (node (lf 286739) (lf 774706006654812190) (lf 286739) (lf 286739)) (node (lf 828759099802173576) (lf 1112473779482869768) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14430150867) (lf 792721498568917006) (lf 14430150867) (lf 14430150867)) (lf 2023655)) (node (node (lf 1216014782356905990) (lf 711654513232298008) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 35737416605737) (lf 1112511165563125808) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332555817045) (lf 8781641052375011262484) (lf 53332555817045) (lf 53332555817045)) (lf 9445881521099734106334)) (node (node (lf 720660063086346376) (lf 864783497901375528) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16711622837) (lf 8781316786604770230280) (lf 16711622837) (lf 16711622837)) (node (lf 15772459235) (lf 8117459195324550135844) (lf 15772459235) (lf 15772459235)) (lf 3293455)) (node (node (lf 1297089471455674392) (lf 8265096202707324796972) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 17114325167) (lf 84671790792716) (lf 17114325167) (lf 17114325167)) (node (lf 132507192058031) (lf 8781713149551467921500) (lf 132507192058031) (lf 132507192058031)) (lf 3342685))) (node (node (node (lf 872488965) (lf 1080956278874701864) (lf 872488965) (lf 872488965)) (node (lf 3020201997) (lf 16577036300) (lf 3020201997) (lf 3020201997)) (node (lf 16443416725) (lf 1062946276330831886) (lf 16443416725) (lf 16443416725)) (lf 16980598971)) (node (node (lf 5570207763) (lf 7084261376612771282968) (lf 5570207763) (lf 5570207763)) (node (lf 12953460909) (lf 13288529990) (lf 12953460909) (lf 12953460909)) (node (lf 1135030266232520860) (lf 8191147086930162090010) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70926889590897)) (node (node (lf 8043618172539877081226) (lf 1135009371148746810) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126003273486450842) (lf 8707601867903835865096) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 13208400238163494748198) (lf 9445579739234849751088) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3277089)) (node (node (lf 123708011454617) (lf 8855301942174068244526) (lf 123708011454617) (lf 123708011454617)) (node (lf 7121298999747529801888) (lf 8191147079233580695564) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1657395039200722992) (lf 3457393))) (node (node (node (lf 1006706695) (lf 1144009972192886830) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577765) (lf 2023438) (lf 130304007577765) (lf 130304007577765)) (node (lf 8120967255) (lf 17180917774) (lf 8120967255) (lf 8120967255)) (lf 114852675792889672658288700)) (node (node (lf 117108257235091) (lf 9371720692151699734552) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 15973376110) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 140202699612375) (lf 129752707727386) (lf 140202699612375) (lf 140202699612375)) (lf 141304358904033)) (node (node (lf 121506572181645) (lf 8264916051025648255006) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187741) (lf 108860778528776) (lf 106115557187741) (lf 106115557187741)) (node (lf 1941613) (lf 140749300564016) (lf 1941613) (lf 1941613)) (lf 3211569)) (node (node (lf 125905692598437) (lf 8265105220901695832128) (lf 125905692598437) (lf 125905692598437)) (node (lf 117661570228358) (lf 8191345237617185357836) (lf 117661570228358) (lf 117661570228358)) (lf 2056439) (lf 3473791))) (node (node (node (lf 92919001325703) (lf 1135023663659057236) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026184060967) (lf 990890334647713818) (lf 61026184060967) (lf 61026184060967)) (node (lf 1794139) (lf 8707601874500905631764) (lf 1794139) (lf 1794139)) (lf 9445872513900345000124)) (node (node (lf 14429659287) (lf 9150593950447406153752) (lf 14429659287) (lf 14429659287)) (node (lf 1564839) (lf 720650709317566472) (lf 1564839) (lf 1564839)) (node (lf 6510321697) (lf 120957017227296) (lf 6510321697) (lf 6510321697)) (lf 3318163)) (node (node (lf 86441664369572064459407374) (lf 9150368781461153497132) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9298023808194401697948) (lf 8781713103371979554824) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139104127590573) (lf 9445723866517553774662) (lf 139104127590573) (lf 139104127590573)) (lf 3350935)) (node (node (lf 15503515811) (lf 8855446079352376918102) (lf 15503515811) (lf 15503515811)) (node (lf 6375989319) (lf 990873288056143886) (lf 6375989319) (lf 6375989319)) (lf 7852564533) (lf 1134990678310223896)))) (node (node (node (node (lf 1106053) (lf 864777999202385950) (lf 1106053) (lf 1106053)) (node (lf 7181131823) (lf 1112510063367127048) (lf 7181131823) (lf 7181131823)) (node (lf 14430134419) (lf 10737680398) (lf 14430134419) (lf 14430134419)) (lf 140754200477940)) (node (node (lf 1155209) (lf 810733705034629144) (lf 1155209) (lf 1155209)) (node (lf 11215908654132681343016) (lf 1153018270220443696) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1567320846489067610) (lf 9445732846229017837588) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 9408965512754617893054)) (node (node (lf 828750302635262088) (lf 837764099160358956) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416524441) (lf 8191047997842755108872) (lf 12416524441) (lf 12416524441)) (node (lf 1053968771944571042) (lf 120957285662756) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3227925)) (node (node (lf 10805829789) (lf 9298167914032467279916) (lf 10805829789) (lf 10805829789)) (node (lf 70922862567473) (lf 6051252709085342334988) (lf 70922862567473) (lf 70922862567473)) (node (lf 131407411994799) (lf 8781713150650979549278) (lf 131407411994799) (lf 131407411994799)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 1008900883859898412) (lf 2483134469) (lf 2483134469)) (node (lf 7315234829) (lf 1112519959240359948) (lf 7315234829) (lf 7315234829)) (node (lf 122609976631495) (lf 12616957966) (lf 122609976631495) (lf 122609976631495)) (lf 16846250171)) (node (node (lf 10403111059) (lf 9150296712871999160344) (lf 10403111059) (lf 10403111059)) (node (lf 16174686377) (lf 14765416540) (lf 16174686377) (lf 16174686377)) (node (lf 69825498701911) (lf 8117414153830718210074) (lf 69825498701911) (lf 69825498701911)) (lf 70926889394241)) (node (node (lf 121506840682651) (lf 1116998271174115392) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026797) (lf 8117360100739585015816) (lf 35738222026797) (lf 35738222026797)) (node (lf 1108016365720846502) (lf 8707755012281399296048) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3227941)) (node (node (lf 15235063971) (lf 8855401021365870575662) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933327044768) (lf 9445525676248111906828) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16175194289) (lf 3408249))) (node (node (node (lf 2617368583) (lf 1008908580441292858) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884133) (lf 1112485874916261908) (lf 130304812884133) (lf 130304812884133)) (node (lf 8120885273) (lf 8191048004439824875540) (lf 8120885273) (lf 8120885273)) (lf 139105067180221)) (node (node (lf 117108257235077) (lf 8412526029114077249560) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759956) (lf 1071986465699643500) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9371954918371161194654) (lf 9445804907121590779930) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304224751841)) (node (node (lf 8117288054694580748428) (lf 8855401012569777553438) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103916399599773) (lf 8191345235418162102280) (lf 103916399599773) (lf 103916399599773)) (node (lf 13429788193594314407980) (lf 108864268189756) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375413)) (node (node (lf 6641602578041397330052) (lf 9298167925027583557696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 745551) (lf 9445723834631716569100) (lf 745551) (lf 745551)) (lf 2056419) (lf 85772108652568))) (node (node (node (lf 1155211) (lf 1117010364661170262) (lf 1155211) (lf 1155211)) (node (lf 7449468943) (lf 1112511164489383968) (lf 7449468943) (lf 7449468943)) (node (lf 6376087579) (lf 96766955749396) (lf 6376087579) (lf 6376087579)) (lf 2089087)) (node (node (lf 14429708439) (lf 9372026936926361485336) (lf 14429708439) (lf 14429708439)) (node (lf 2023591) (lf 9126920200) (lf 2023591) (lf 2023591)) (node (lf 141302345490653) (lf 140748226822176) (lf 141302345490653) (lf 141302345490653)) (lf 3211529)) (node (node (lf 122608365592731) (lf 7084360466799689891884) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592303) (lf 6051198665889813790732) (lf 4362592303) (lf 4362592303)) (node (lf 1135037413930598572) (lf 9445732873716808532038) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3522881)) (node (node (lf 22542605918217) (lf 9150666047623862812768) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989263) (lf 1153002877057400846) (lf 6375989263) (lf 6375989263)) (lf 16712114357) (lf 95667981738030)))) (node (node (node (node (lf 1138823) (lf 1080950781316562974) (lf 1138823) (lf 1138823)) (node (lf 1342130966965354530) (lf 98415686041612) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7852499029) (lf 792723697592205326) (lf 7852499029) (lf 7852499029)) (lf 140754200477880)) (node (node (lf 11879587977) (lf 1008892088639291416) (lf 11879587977) (lf 11879587977)) (node (lf 11879702701) (lf 990895284127760444) (lf 11879702701) (lf 11879702701)) (node (lf 121510733455517) (lf 8781713109969049321492) (lf 121510733455517) (lf 121510733455517)) (lf 70927023841377)) (node (node (lf 1270064574955216914) (lf 1008901984512376878) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 4094124059) (lf 9445426594857286320136) (lf 4094124059) (lf 4094124059)) (node (lf 15906676963) (lf 8781650068370359042084) (lf 15906676963) (lf 15906676963)) (lf 3195163)) (node (node (lf 12953329823) (lf 9372062976718496792620) (lf 12953329823) (lf 12953329823)) (node (lf 70922862469153) (lf 6936714439023520940044) (lf 70922862469153) (lf 70922862469153)) (node (lf 9372026984762365821102) (lf 140753461313646) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3457383))) (node (node (node (lf 1122437) (lf 810743599766863918) (lf 1122437) (lf 1122437)) (node (lf 33538393350157) (lf 98417028366350) (lf 33538393350157) (lf 33538393350157)) (node (lf 1108007568553951382) (lf 1153030364848504846) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 70926889607261)) (node (node (lf 29138736029715) (lf 6862963498122637312024) (lf 29138736029715) (lf 29138736029715)) (node (lf 417827) (lf 1071977669606621276) (lf 417827) (lf 417827)) (node (lf 105784551419033653416149022) (lf 108861986488346) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926084087873)) (node (node (lf 103914386186381) (lf 1117015863360159840) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860077) (lf 8781442887394336833544) (lf 68723570860077) (lf 68723570860077)) (node (lf 893035) (lf 8707854091473201627184) (lf 893035) (lf 893035)) (lf 3408169)) (node (node (lf 55528357437477) (lf 7084387492795500675124) (lf 55528357437477) (lf 55528357437477)) (node (lf 1736836) (lf 8707709956493916209164) (lf 1736836) (lf 1736836)) (lf 17248952497) (lf 3219847))) (node (node (node (lf 13355786375) (lf 963875882702389312) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877965025444) (lf 1112511163684077588) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 991317) (lf 6493974571253223391252) (lf 991317) (lf 991317)) (lf 141304224653533)) (node (node (lf 7822122132367603810436) (lf 8265096191712208519192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515699) (lf 6493884492663606050824) (lf 1515699) (lf 1515699)) (node (lf 1843297) (lf 7305703374689027883040) (lf 1843297) (lf 1843297)) (lf 141303956250817)) (node (node (lf 1302559) (lf 8264925063722461151272) (lf 1302559) (lf 1302559)) (node (lf 106115557073053) (lf 9445723832432693313544) (lf 106115557073053) (lf 106115557073053)) (node (lf 139104396091627) (lf 122058407919676) (lf 139104396091627) (lf 139104396091627)) (lf 3522869)) (node (node (lf 8412526040113757855876) (lf 9372026958916594040896) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794255) (lf 129751768203276) (lf 1794255) (lf 1794255)) (lf 1859763) (lf 774702703288090648))) (node (node (node (lf 17985282052) (lf 1135030260728823904) (lf 17985282052) (lf 17985282052)) (node (lf 130854635831471) (lf 1153057305031344160) (lf 130854635831471) (lf 130854635831471)) (node (lf 14832853147) (lf 8117459186528457113620) (lf 14832853147) (lf 14832853147)) (lf 115457138711704186634616894)) (node (node (lf 18143619768329) (lf 810734804814692382) (lf 18143619768329) (lf 18143619768329)) (node (lf 3825639465) (lf 6051198663690790535176) (lf 3825639465) (lf 3825639465)) (node (lf 141302345490593) (lf 8117360116132747804708) (lf 141302345490593) (lf 141302345490593)) (lf 3244301)) (node (node (lf 999903581619609750) (lf 8264979109117012951084) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12953575611) (lf 8707529812508821061644) (lf 12953575611) (lf 12953575611)) (node (lf 69826572574767) (lf 8781713137456840015942) (lf 69826572574767) (lf 69826572574767)) (lf 3260747)) (node (node (lf 10920724719606218145828) (lf 9372081019704308629600) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1958095) (lf 846761396367736846) (lf 1958095) (lf 1958095)) (lf 16443547861) (lf 116558702665812))))) (node (node (node (node (node (lf 548869) (lf 138548935221372) (lf 548869) (lf 548869)) (node (lf 6789194545579406164104) (lf 98415417606152) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1843407) (lf 1071941381091704846) (lf 1843407) (lf 1843407)) (lf 974951)) (node (node (lf 774704907278172292) (lf 1135043454868357240) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416622121) (lf 1062947929356861476) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846119067) (lf 9445624759837960749076) (lf 16846119067) (lf 16846119067)) (lf 140204578824415)) (node (node (lf 2214797321) (lf 1080950782457413662) (lf 2214797321) (lf 2214797321)) (node (lf 12953526453) (lf 8191020976244990836744) (lf 12953526453) (lf 12953526453)) (node (lf 6913040483) (lf 103365099356196) (lf 6913040483) (lf 6913040483)) (lf 3211535)) (node (node (lf 53330676293663) (lf 8265006130714777223212) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325087) (lf 7305604284502109274124) (lf 12819325087) (lf 12819325087)) (node (lf 132507192090855) (lf 129757136912476) (lf 132507192090855) (lf 132507192090855)) (lf 3244381))) (node (node (node (lf 1335443) (lf 783718703467708456) (lf 1335443) (lf 1335443)) (node (lf 3288702989) (lf 1112497969007476748) (lf 3288702989) (lf 3288702989)) (node (lf 16443482325) (lf 990888681219162126) (lf 16443482325) (lf 16443482325)) (lf 17114833147)) (node (node (lf 1204243) (lf 6420178589958019465240) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 1112511167039520838) (lf 16174686383) (lf 16174686383)) (node (lf 139103053717661) (lf 90170288537626) (lf 139103053717661) (lf 139103053717661)) (lf 70927023743073)) (node (node (lf 8043492070650799079562) (lf 864793393506025530) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844221082) (lf 8117306057544056471560) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15906676901) (lf 8191201142220318539824) (lf 15906676901) (lf 15906676901)) (lf 3440927)) (node (node (lf 123708011454621) (lf 7084387489496965791790) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557171361) (lf 6936768482219049484300) (lf 106115557171361) (lf 106115557171361)) (lf 62129856946225) (lf 3342701))) (node (node (node (lf 1220741) (lf 1080959577409585198) (lf 1220741) (lf 1220741)) (node (lf 59927477723149) (lf 122053777408014) (lf 59927477723149) (lf 59927477723149)) (node (lf 8120885333) (lf 1153043558988234766) (lf 8120885333) (lf 8120885333)) (lf 68727329366109)) (node (node (lf 10182981059645083369476) (lf 8855211858086892765208) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1482805) (lf 1112519964743286878) (lf 1482805) (lf 1482805)) (node (lf 123710025162911) (lf 122056126218266) (lf 123710025162911) (lf 123710025162911)) (lf 141304358969585)) (node (node (lf 121506840682645) (lf 1144052854287220860) (lf 121506840682645) (lf 121506840682645)) (node (lf 11658900736126696767532) (lf 8781496930589865377800) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16040943843) (lf 9445732861622180626480) (lf 16040943843) (lf 16040943843)) (lf 3309867)) (node (node (lf 99517145063587) (lf 9298167918430513791028) (lf 99517145063587) (lf 99517145063587)) (node (lf 6912925767) (lf 8707754992490189996044) (lf 6912925767) (lf 6912925767)) (lf 2007267) (lf 3359103))) (node (node (node (lf 22541666164743) (lf 1144019867797536832) (lf 22541666164743) (lf 22541666164743)) (node (lf 1433647) (lf 1112518860265586708) (lf 1433647) (lf 1433647)) (node (lf 8120967193) (lf 9445453623052120358932) (lf 8120967193) (lf 8120967193)) (lf 139104127525053)) (node (node (lf 10268893331) (lf 9298122867041077215256) (lf 10268893331) (lf 10268893331)) (node (lf 1564851) (lf 8781280757807751200776) (lf 1564851) (lf 1564851)) (node (lf 6510338081) (lf 103364830920736) (lf 6510338081) (lf 6510338081)) (lf 9482770506746634698944)) (node (node (lf 52229017165839) (lf 7084333445201925619756) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100905906333) (lf 129751499767816) (lf 139100905906333) (lf 139100905906333)) (node (lf 139104396091621) (lf 120959567364166) (lf 139104396091621) (lf 139104396091621)) (lf 3359035)) (node (node (lf 11745435815) (lf 9150548947436481200212) (lf 11745435815) (lf 11745435815)) (node (lf 1925259) (lf 9445804899425009385484) (lf 1925259) (lf 1925259)) (lf 8121131061) (lf 1008889888743620632)))) (node (node (node (node (lf 548883) (lf 783713205909569566) (lf 548883) (lf 548883)) (node (lf 828759099802157192) (lf 1112485874110955528) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14698586323) (lf 846764694902669326) (lf 14698586323) (lf 14698586323)) (lf 2023639)) (node (node (lf 1216014783430647814) (lf 756690509506084888) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 62125695672361) (lf 12013928496) (lf 62125695672361) (lf 62125695672361)) (node (lf 68725987057749) (lf 122055723565076) (lf 68725987057749) (lf 68725987057749)) (lf 9445881521099734106302)) (node (node (lf 828750302635278484) (lf 1008898685977493544) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526441) (lf 9445399573259522048008) (lf 12953526441) (lf 12953526441)) (node (lf 15369789603) (lf 108862657576996) (lf 15369789603) (lf 15369789603)) (lf 3326223)) (node (node (lf 1297089473536073758) (lf 9150539918246993887276) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 17114325151) (lf 8707556834106585333772) (lf 17114325151) (lf 17114325151)) (node (lf 140203907735759) (lf 129757271130206) (lf 140203907735759) (lf 140203907735759)) (lf 3162463))) (node (node (node (lf 1409359877) (lf 783720902490964012) (lf 1409359877) (lf 1409359877)) (node (lf 7315234853) (lf 1062947927746248716) (lf 7315234853) (lf 7315234853)) (node (lf 1098999269653364884) (lf 1071953475719790606) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17114816747)) (node (node (lf 10134659219) (lf 7822131139562495524888) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 16577511494) (lf 132504104607917) (lf 132504104607917)) (node (lf 1135028616763703452) (lf 96767358402586) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70926889590881)) (node (node (lf 88521223397525) (lf 1144016570403504186) (lf 88521223397525) (lf 88521223397525)) (node (lf 1126004372998078618) (lf 8781388844198808289288) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 131407143526599) (lf 8117459201921619902512) (lf 131407143526599) (lf 131407143526599)) (lf 3326241)) (node (node (lf 15101075617) (lf 9150449847353957941294) (lf 15101075617) (lf 15101075617)) (node (lf 9445602264933595545776) (lf 96766418878476) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16175194349) (lf 3482023))) (node (node (node (lf 1543577607) (lf 837768491234181172) (lf 1543577607) (lf 1543577607)) (node (lf 130304812916909) (lf 130853897093134) (lf 130304812916909) (lf 130304812916909)) (node (lf 6510272537) (lf 1153051255569743886) (lf 6510272537) (lf 6510272537)) (lf 141304224768237)) (node (node (lf 86321931657349) (lf 7084333434206809341976) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447573) (lf 16577839214) (lf 103916265447573) (lf 103916265447573)) (node (lf 140202699579551) (lf 130852219371546) (lf 140202699579551) (lf 140202699579551)) (lf 141304358904001)) (node (node (lf 121508719730837) (lf 8265006123018195828766) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472891) (lf 8707754990291166740488) (lf 139101174472891) (lf 139101174472891)) (node (lf 68727060930661) (lf 9445795912016963928112) (lf 68727060930661) (lf 68727060930661)) (lf 3260721)) (node (node (lf 125906229469349) (lf 9150548936441364922432) (lf 125906229469349) (lf 125906229469349)) (node (lf 126457663250566) (lf 120955675049996) (lf 126457663250566) (lf 126457663250566)) (lf 2023651) (lf 83572212391960))) (node (node (node (lf 92919001325701) (lf 1008923973604081750) (lf 92919001325701) (lf 92919001325701)) (node (lf 61027123601455) (lf 12013748250) (lf 61027123601455) (lf 61027123601455)) (node (lf 6376104027) (lf 7305703368091958116372) (lf 6376104027) (lf 6376104027)) (lf 9445872513899808129212)) (node (node (lf 10671546515) (lf 9298167903037351002136) (lf 10671546515) (lf 10671546515)) (node (lf 1564823) (lf 738665108095483912) (lf 1564823) (lf 1564823)) (node (lf 70925010313249) (lf 122056528871456) (lf 70925010313249) (lf 70925010313249)) (lf 3547567)) (node (node (lf 88521357615255) (lf 9297942734051098345516) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808193998979228) (lf 9445795890026731372552) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1135039063399416036) (lf 122059079008326) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3375425)) (node (node (lf 15503581351) (lf 9150593984532266614870) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 999880487445102606) (lf 7449731143) (lf 7449731143)) (lf 16980582645) (lf 1143997877564981272)))) (node (node (node (node (lf 1138821) (lf 954849991749959710) (lf 1138821) (lf 1138821)) (node (lf 1342104577880981538) (lf 12013600776) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 981902380739747986) (lf 1062937480237678606) (lf 981902380739747986) (lf 981902380739747986)) (lf 1153058410315284664)) (node (node (lf 11879587981) (lf 864776900563173400) (lf 11879587981) (lf 11879587981)) (node (lf 11216124826914795126824) (lf 1153019922709741616) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1567320846489067604) (lf 129752305074196) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 2105473)) (node (node (lf 1269787) (lf 864785696924631084) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 84671522357256) (lf 16711622825) (lf 16711622825)) (node (lf 1876069) (lf 8781641061171104284708) (lf 1876069) (lf 1876069)) (lf 3277077)) (node (node (lf 106113677910173) (lf 9371954890327439704108) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862567457) (lf 87970325725196) (lf 70922862567457) (lf 70922862567457)) (node (lf 9372026984762366017742) (lf 9445804944504986124382) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3342687))) (node (node (node (lf 2483200005) (lf 1080958477897957420) (lf 2483200005) (lf 2483200005)) (node (lf 33538393350181) (lf 1153019920293822476) (lf 33538393350181) (lf 33538393350181)) (node (lf 118211661586583) (lf 1071960072789655566) (lf 118211661586583) (lf 118211661586583)) (lf 16846119099)) (node (node (lf 14161240211) (lf 9297870665461944008728) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827497320616) (lf 14764925020) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 69825498701903) (lf 103364428267546) (lf 69825498701903) (lf 69825498701903)) (lf 70926621089889)) (node (node (lf 86322065875085) (lf 1135012669683630144) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311931) (lf 8191147077034557440008) (lf 68723839311931) (lf 68723839311931)) (node (lf 1108012517094375590) (lf 9445624775231123537968) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3309861)) (node (node (lf 1017911383462019235) (lf 9150620984139798331438) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9445602263833815416992) (lf 7305757406889440149516) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 17248952557) (lf 3424633))) (node (node (node (lf 4764852231) (lf 1080966174479351866) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 846775146168942612) (lf 130303739076749) (lf 130303739076749)) (node (lf 794709) (lf 84672327663636) (lf 794709) (lf 794709)) (lf 139105067049149)) (node (node (lf 117110136316053) (lf 9297969744653746339864) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 1153057310265835630) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9371954918371161129118) (lf 6936714450018637217824) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224751809)) (node (node (lf 8117414157133615939732) (lf 9150548917749667250206) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100906021021) (lf 120955406614536) (lf 139100906021021) (lf 139100906021021)) (node (lf 13429788191944845590572) (lf 8781541995173441486908) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3391797)) (node (node (lf 8412526040113757855906) (lf 9371954901322555981888) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 876623) (lf 122055186694156) (lf 876623) (lf 876623)) (lf 2056403) (lf 711652313336627224))) (node (node (node (lf 1269899) (lf 1135024763170685014) (lf 1269899) (lf 1269899)) (node (lf 61026049777679) (lf 12013797408) (lf 61026049777679) (lf 61026049777679)) (node (lf 14967087323) (lf 8781442893991406600212) (lf 14967087323) (lf 14967087323)) (lf 70927023726687)) (node (node (lf 14429642887) (lf 9298275989428408090648) (lf 14429642887) (lf 14429642887)) (node (lf 2023575) (lf 1062924286097997832) (lf 2023575) (lf 2023575)) (node (lf 123710025212065) (lf 9445795903220870905888) (lf 123710025212065) (lf 123710025212065)) (lf 3227913)) (node (node (lf 855771900802187414) (lf 8264952087519248678956) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4362592287) (lf 7305577262904345001996) (lf 4362592287) (lf 4362592287)) (node (lf 1135039063399366828) (lf 129755660517446) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3547567)) (node (node (lf 26940786663433) (lf 9372026976508780085344) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731087) (lf 720660604922314766) (lf 7449731087) (lf 7449731087)) (lf 16980549861) (lf 98966516621364)))) (node (node (node (node (lf 1204359) (lf 1116979578335592478) (lf 1204359) (lf 1204359)) (node (lf 1342130966965370914) (lf 806229005090111500) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6241820693) (lf 846766893925957646) (lf 6241820693) (lf 6241820693)) (lf 2056315)) (node (node (lf 1319049) (lf 1080949682677350424) (lf 1319049) (lf 1319049)) (node (lf 132503030849709) (lf 1112510066856788028) (lf 132503030849709) (lf 132503030849709)) (node (lf 139103053766813) (lf 9445795896623801139220) (lf 139103053766813) (lf 139103053766813)) (lf 70927023841345)) (node (node (lf 1270064576834289691) (lf 1080959578550435886) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 94905178124558541550665754) (lf 87970057289736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 130307497681061) (lf 129753378816036) (lf 130307497681061) (lf 130307497681061)) (lf 3244315)) (node (node (lf 15100813471) (lf 6862999539014284247086) (lf 15100813471) (lf 15100813471)) (node (lf 96718788228421268288241712) (lf 8191093036038052151308) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9372026984762097385646) (lf 9445804952201567518828) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3178861))) (node (node (node (lf 10000375941) (lf 837765197531136046) (lf 10000375941) (lf 10000375941)) (node (lf 59927477755949) (lf 87968916439054) (lf 59927477755949) (lf 59927477755949)) (node (lf 1108003719927611542) (lf 999920069864292366) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 68727732019293)) (node (node (lf 46732801155093) (lf 7084324427007554584600) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482931) (lf 1112519964609069148) (lf 1482931) (lf 1482931)) (node (lf 105785658228184424664121374) (lf 8707755000186771390490) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304359002361)) (node (node (lf 121506572230797) (lf 1135030261869674592) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221977645) (lf 9445525674049088651272) (lf 35738221977645) (lf 35738221977645)) (node (lf 909419) (lf 8781641067768174051376) (lf 909419) (lf 909419)) (lf 3457321)) (node (node (lf 55528894308389) (lf 8264979113515059462196) (lf 55528894308389) (lf 55528894308389)) (node (lf 1867908) (lf 8781496932788888633356) (lf 1867908) (lf 1867908)) (lf 1153054011731837104) (lf 3375485))) (node (node (node (lf 13355901063) (lf 1008911878976176192) (lf 13355901063) (lf 13355901063)) (node (lf 1062946280693858444) (lf 9932529684) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 696345) (lf 7305631310497920057364) (lf 696345) (lf 696345)) (lf 141304224522429)) (node (node (lf 7822230218758660702340) (lf 9150539907251877609496) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564857) (lf 6936606350433440595976) (lf 1564857) (lf 1564857)) (node (lf 6510338141) (lf 8191147090228696973344) (lf 6510338141) (lf 6510338141)) (lf 141303956119745)) (node (node (lf 18144022454287) (lf 9150368779262130241576) (lf 18144022454287) (lf 18144022454287)) (node (lf 139101174472861) (lf 122054918258696) (lf 139101174472861) (lf 139101174472861)) (node (lf 132507057873069) (lf 129754989428796) (lf 132507057873069) (lf 132507057873069)) (lf 3359031)) (node (node (lf 1368103) (lf 9298276011418640646208) (lf 1368103) (lf 1368103)) (node (lf 1925327) (lf 130851279847436) (lf 1925327) (lf 1925327)) (lf 1728691) (lf 783709907374686232))) (node (node (node (lf 147337511018500) (lf 1144037459983581280) (lf 147337511018500) (lf 147337511018500)) (node (lf 1071961176731410598) (lf 11006271524) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967070931) (lf 8191246162823429537812) (lf 14967070931) (lf 14967070931)) (lf 141304358985967)) (node (node (lf 1677910025) (lf 864778000343236638) (lf 1677910025) (lf 1677910025)) (node (lf 8120639541) (lf 6493920521460625080328) (lf 8120639541) (lf 8120639541)) (node (lf 17248821469) (lf 96768029491236) (lf 17248821469) (lf 17248821469)) (lf 3260685)) (node (node (lf 999903581552459926) (lf 8855274919476792344620) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 8781316788803793485836) (lf 12953575599) (lf 12953575599)) (node (lf 69826438324327) (lf 9445795924111591833670) (lf 69826438324327) (lf 69826438324327)) (lf 3342667)) (node (node (lf 10920724715757726105608) (lf 9298276037806919712880) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14966972615) (lf 990876586591076366) (lf 14966972615) (lf 14966972615)) (lf 16443547829) (lf 117658214293590))))))
set_option maxRecDepth 524288 in
private def p25839 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1541fb8d51074a05fc3fa84cf04e61ffc0728dfc80ab0234048805500a637f20bdc077196601d45da83e50df61c7403e80030066047463c847302f50e960cc815d002e0074133838b04f2079c1d28073167d0e966188075176a00b4026808b07471c1c3de86fb00f905ee6fb8d4080f701ec0ae807702f635441b2838b04f20dd6179817686cb05fc1af858b1cb10d7e1f0840a82f701d40528ce518622ed401280170af20fdc13a827b012221143fa87070f7a1bec72d8221045a08c46818d2d06be0d9442081d5031201c43ef407b98622a6403b8cb307ca01d41f0817b00f606546728179014a12cc26880f502ee0dc41c38381071605fc6a88275109a20fc42588451082188433e831d03121f1c3ef87c900e21dbc4138301073d05fe03a8bb507ce005c1f0859d0b4616bc6a782350a7a05fa109cc3100ea2ed41f3801707c20f5c1fb8d510b3a168c2d78d4f046a05fe04087010f2a1e942a98517077d01ee0bd8c3115320f9440484ad1002201c3108d41096a03d40bf84b300f60fdc33c87c70f9213b43b78ce5033a06643fd87d506f20c0c1d2407b82f6202425a80f502fe12cc03b8cb307ca12b46a0847300ea2ed440386210fa205746188a99152e01ec1ed853f0cf21f1c3e4876f04261fe408f83870e420c9c0bb87a9066206040ce870b0ff602441ba83a284271f4403a8bb507ca12b46a08077196611cc618807b07b60c6c10a82131b6202420bfc07719660f942568d4108e601d45da88010fa205746188d4702fe12dc1c3838b00f61fe43fa8e5d842a0f6a25ac80110120f941f084d10ffe12d46a3417b899e30c400e83e102f60fc472e417b899e057403a8bb51cbe1eec37c817b000e01f272fcc31003a0f84382808d00ae39761e68d3682f701d45da8077196630c40ae807b071e133c3ae83e7004a005c00e83e1042606540bd8177014a0b8c46f83b51cb6088411a822d0462353c6818d2d0aea0dac0e780729cb701d40408bb480f71de43bd877d0f761ef43d486f90e0e1c84048808d0002002403d82110235084e03b8cb300ea2ed41f284ad1a8211cc04087f904260f6a72cc075176a30c400e83e10b5e0f3c6a78d37046a395e1f8805701021dde6d8808c8eeb1dd43bb87c48eb31ee43ac47678f921d9a72ac07503020294204807110f606243f54e53830e1f5a728c1830312206a727c87d03121fb2726c37306ea20fa725c1e704f20b7c1044e35900a1a8440446178c12185a718c6091b9137ae1c083b49b7f18246e5438d871a166a2b5c0750ad521e67188dea850307f416d8dbf0e75077e0ef81e303c221e414088449c6338c471a4e3990021abc403475d871238e2377c6ef0eb9392615c82cc9c8f182c313868c9c8b1fec35c88029c2b12940d3807700ea3852721c07700ea008c00b80dd01be0d940ac4e41902a1ae440e4e3f9c7e1ac435688609c7f220c35c88648f5f06040c184cb10410a062c5838d05011cfe3d7873e9c7b0a9471dc3b505c209e2265c077099605e271cc0771c6f0b04319832e9c6b219c35d887e9c6717dc3364185830a205216cc2bf05b138c635186a510bd16462c8827a9c3f01dc1608e1e9c5f189c3354e19857e0c1c16a456b8ad609823dace190f6938b6716887d0d62217a716c6af0d762192715c0e9071e05da714c0e9070205da0bcc17905de05ea713c18d1c4b1bec711c7bd0e55133e1c784ce9c430e0c1da4e1f86fa0c9a267c07701ea133a3cec7af0f39387630485f5061a185a70dc50b0a6d1dc63b88e198f861d5a70bc6330d211bc6378875f05b51eb63d787ac9c2b0d7c0ac4e138bfe0b5a708ce110d661a6c4334e1190ca1aa444544cf899e05fa707c2bf05a50b5e15f82d69c1b08b41178bb09c17340411a8b9a9c131ad44434e07846a14f42aa427d8c4e1a3a13dc27b05da09f222cc8c908b2230238bc7a90e2d19ce23e81268cdf19cc2e2866e9c0b183c076840d087937a630485f11bd1380e2ea852a9c030b041934dfb8c1237ea6ffc5f90ce137f61ba83a505b636fc3b74de58c1237921dbc60d03da144c29a41158b8a175c217410d822a0b8c08643b3876e0b7c1d94db99b721de26fdc3170be6186a6fcc9d713ee1ae44fd49ff93b227fc34f8a009bef051c21484aa9beb1b441c186909be7044c0b982f89be30c4c30e4def80860efa6f6c609062e18726f5c88910f61aac431420f8c1e16241f48413099a18c421e82ef0d21082e10582e1041d37a618b861a91bf03a407384d307ca00a246ec8dd11be239422188ec9bcf0c6430e4de58632186a46ec8db11c2111c46e48db889a116446d4de383de142c29a4de18be218526efc2971bbb1bec3de874c9bb71eec3a04dd9892a1e2637f87478f521e22376c6ed0e8d1cde3ca87369baf11fc2f04dd58b5e15042b847438f7a1d0a6e9c271011d1cc66d787309ba3023c39ac7350e85373e24183e89b9b14fc13582189b970c5c6e4c5ef0c31371e18883b49b8b169c2a94dc38a7a154a6e0c2db0eaa36fe3e4875e9b7b04040c64dbb8e8236e63dd86f89b6f015c0474db5811e36ce1eb82189b631be46d7c7bb0e0936b63dd871a9b571c7439ac7bd0e0d07463d287950e01033e3d987348197032c0678028839307240e880289b5301741e74da7862206a40894da583d614d26d1c0ed0879368617d8333073d) (q (ReplayFast.packedGroup 6 0x38c36086cd10ca21f40c38e4f1c562082071c145030201d400b801d00aa038c2048185099e029403981df1c9e36fc72a86bb1a810806229886e83bf13c442f40e38812015427880550b221d743058145030201d400e83e110fa217c42a86271c9a0e6c1cb82bb014a01c4032882b03be0d9443d860304021cec3e4875f05b6038c30882cd08a21174087886f10d20b7416f85f9081a178413e843f0a5e0f3a166c0bb04021cf43e18757059a117442880d710d10d9618c8dc8828b060403a80170c760e940a2861d06be2a5c42f8c290eba164405280711c9a20ac363805506ca0ef2363c3010eba215419b86970d8e0e7c43d87730c06178c3db4c298c3a0e9454b885f030205141af863b07ca01dc00e83e110fe30a434f81790d9203a40bb805509a20bc417685b319661b9254bc181074a05141af8077152e1b3c7148c298c3a0e941f283e11036135c3e94a97828a0c440c083b507062a5a30ecda1028a0e9431d818107ca01dc00e83e10c3a05e436480e902ee0bc4176868507023394268461d8c3a0e941f283e11a5a135c20585b304f6203c2738d4504ea30a2696c61d074a0f8420586c708c6207a30ec3a507ca0f840c387d309ae354423188630d8e102a0a2c3a507c2187469684cf030a353c0a28da189e201520a2c61d074a34b426781850eba060442a881b0fa620046d0868307662a6c0a24da18eba215413d8d51076605161ae81449aa30f846a7c6cf0815351e61582751a9534b61d28d2d1a8321bc22987e69a5b34b422587e49a6f11343f54d2d8c3a06242788467089e015443a86cb10b918761d2818107ca01dc1f0861d09a205e43e988191036113c3eb461d8c3a2a5c1d2818107ca0f8468184d70fa6206c3eb840b0dba119c40f4d0380ee0e0407a81768c3b0e9431d818107ca01dc00e83e1030a05e436484d10c1e03d40bb82ed0c3a339637286e70b6632ce30d85c90b8e10fc29a83ce8c3b183c02a861d10f131e6400869d101106160c2885f1ca21f9a0c2c1851ca61f8a0c2c18903092a5e1d2818107ca0f8402a84b709ae1f4c40d869d1045237e1c186cf07691b860128017003a0f8407688de874b31e454b87d30dc201541d2863b030201dc03a84f30ff6055420488611c22131442e8453088a1f8c069885a98f31b8402a8181176a0ed41788383081232cc6f88c7899671a64356888498f3222434d88809863034c1de4bb5861e0c440c08b3f80ea005c00e807301492a5e3708055152e0e940c088150812207434d86ad1046207c1c1831307692a6e1bf8e3a8dc32a5c1d286e115332054406c4f90fa51b8654b818100ee01d437084f909fe1f4c3f88159103a18ec1f3835d101a15cc2a88d48863f0aec18f4a97830201dc0bc84f903021b2426583a500aa12dc433869910c61f46304861c8d9301dc2bec2e305be05da25bc077096d0e960c083a500aa1acc34f857d09961024442457d874a015435987d10f9d0e963e883a5030201dc03a869709f205e454a86c9104615f4405839f066205643f8480b80ee13e40bc807506020c0c40587d700e202922bec6210c0a01dc0c084f902f22a5434b876f0f921f1c33d857904f6203c2be87ce8d932a5434b875d0d92204c40f83370c060c142f1839f0ee61ede3dc87b70c252a561b9837910261d7441147d18fa613e43e848278ee20e7a3e8c183074a0e4431d818107ce01dc03a8025002e0154359869f0d62029420488030fd22204442815902aa01c430483190eba034430c836b0be215bc0ec825e874b13cc1d287d309fe1f423e9c0770fa632b40af8c288fa701dc0b0816717f51f4602a86b30f9f102440e43a5830201dc279817886cb0e44716807510f6029418bc6090be6186418c8212842b38b44314213802e00742f98619062e01ca0cfc47502d604720b4c2ef076905164228211106902260d183b280ab022402a411981560472044c077196630c40448d4102322a6c0a284f302f21fc4251881708be111422e87d71032207c6d183190b9218620a2c19f034a1fc208cc15f02d6339427b8d46811330c403b8cb30112067c0d287f102d613ec6a3408980ee32cc2398075176a30c4672815f01121ef43838119000200241d24119986200741f0808d01160fc41fa82671a6e351c10984c50799022623986fb0e3a01f4001811c80ab0154618807719660f941f08d0306ca01546188077196601d45da83e507c2209c0b58d4709ae1d7404481a10429022602a83e107ca01dc6598c31104e05ac6a384d70eba05a41b28a9900ea2ed454a8b3f042a068c04484650fbd02266188077196605a40c08a9900ea2ed454a827301121f4418e8d2d028a31e401987cf00fa36e408c47cf8fa62a5c3e747d18fc22a5c42941198232397210ac7d10fea1fe40448215042204641ed8db90101340e413816b1a8e135c2c8840a967f060440087e7108a068c139885f152f0c0c6fe482780aa206c00b83bd077e17f454d846308ca207c3eb83190c310d9602a8c3100ee32cc1f08ce502be102c4138365101e09d46a8482780ee32cc618815f04f6163472c467987660d741a6880d10260844407837f1c7912de1c083b505c605da25ac76f1b410e9603e817f823a05ee6d686f881cb03d403dc40d087d01560ae8c3115322a5403d8181033a06540cc87d50ff60c0c0bd87bd0e0e) (ReplayFast.packedGroup 6 0x1ee307807a901715242a385e0900325ec04289268ff30e4c0c747f784c2245a3f7c26901151f9611485548fa711dc37b8e2f09ad1f3e03b83e88cb713ac24844fd89fa196a345c68b09ad1f262f786708f8f18b419447b789ba102a3d7c4e109291c861eb87208f4b0f5408c477f847e08f45e347038eda1c0a3b8c4f708ee37da3afc39d031d1d5e31a83e88e5b1ea439647518e9a0a623a0c7410f761d2a39ec7bd0f091cee307843e8e430c7410d470588ee135a37bc4770d0613d426b46dd8bf219aa36dc077016219ca368c02d0da11b56042898a8da700b403f46d187ae1842366c60f0c16136a365c60f0c161342363c2e90bba14d2102c20500e51a4626580ab02fd19e63d487208cb71a0c26b4653807a01ca312c6530cb617822d0c2790b411846308807e8c3b1924123855503a30744040461b891e1e2a30cc2c5058600a2308c1d10aa917960fc81c0831303e40c4807303e60a6a2c8c7950ea113661ea849289ab008c00c8086899f011c21483bc899700cc03e44b9807a0efa25bc033096b020c0e88552891f1e543d2444780920f02222c4d907ba13521d7c3df07c6134a1d5c58f0b120fa2193c0f108790b5630583891c2d0b4e305869083970b041a882d505a60c9c02281cb074f02c401440bf80ee0b0405f43a59c7e218c44386b311010e7e21285e086e3182430d43658e0a1eec3794215842a38b4704887a8577205441086b1103d067627b84ac828b1dfc1ed40bf870e0c9a02ac0bf1c3e05140ce81a9034606bc40087d50ff20aec02a83650d96119c40243658fe220041f2807707c2135c40484b91a4e0c7465642bb900e1a5c15d8c7906260e0c1d740bf828a06bc1f281a3095a06a400b802307560e9c02a8801100e38e43ea88050c2e17cc2fa80dd0ffa1fdc24780bf18e10d7e18e87f886bb1ecc37b42bb9c722012108c7f9067a1fca100c27903de165a0a2c14504020e0c36883b506220c3c59f4201828a10240718c0d00ee32841f383e1040205ac66f84f900aa2a6c2ce8ce304ea2134425869b108d08060a2820109f212dc33c87f084030514204807702f2207441088230d36015436f881f08d2117422887d7102e381440c414581c6303403b8ca1028a077c0bc8cdf02d6208440d88230d3a01541af85b304f6338c13a880e828b0f840a2840a830f1064254414580ea029400b801d0401038e0718181028a061c70a84090db601545da83b51c62200c1c18e34830f0514071818100ee061c0bc87d310360d7c36c8da0830f0f840c3840a83bf0f941f084d71a0613420c3c075014a0f9400b801d07c21b6425b820109ad05160c3814503be060407183e707c2102427c8a9b176a38842ce414583be0604071814504f6212c0c384f90766201c1ae834d1076084442c420191be0c44187807283bf05140c0807702f20aea0c3c14510fa038c278805506be1b74231888681c705140c083e500ee0f84071818702f21b240ef84d10c1e0804432887d11161aac02a86e50c3617cc22b886c859b1c1c109c7bd0f4108060718181030e1b240ef820100ee0f940bc83e109a203d40bb838706e212cc10982cd06ca118c4314365830e0f9403b818102f2038c1f081df09a203d4364818906ca0e6e23187ea86cb043c231880501a6115c43542cd90be215443d887f0c4a180c234845d0cfa1f9c43487c7021e035c3e484b510a1084e0718181030e1b240ef820100aa1b4c1af42018d2e38c443c41df8302061c364807702f2038c0a281df081213e402a82011c62084c44286a51101084e354839e8403384444141df8302061c364807702f2038c0a2886510ce077c3f180e902ee0bc427c84f300aa084c08741df8302061c03b8179098e077a0c3c0e3028a06041f2807700ea0f840c3805504020b34432881510ce1f4c26d84f30c1e1fec0aa821380ea029420488610d42218c1b28212859b01540a283e507c20b340c187d309b6183c1cd888b0fde10241b28885073f1ae4444439b8c1e1a9435484090fd2220c1b28880859b208c35487ce8403061c02a80e307ca0f8426b87d3103620543558822830f038c1f283e1030e135c3e9835f0b6609ec6a3880e830f2a640a28201030e060c41086d508d2207a100c697028a060403b807509f213fc3e9880b10422a543f886d502aa056440f80bb01a60344198881710220e7c2f287711c91061e40687d681c705140c380e30402061436183a510c908060718187028a060426584cf059a1afc1cd820110be119c431439b8fce34dc3f2420183120802166ce4f10c9038e071818107c20b34265840a859b061c0c28145059a0e6c1d2c7af0fd90e6e0c38185059a060459f8075014a0154071860b073639046e5881e873701540c0807700ea060c3e987e90faa13cc35c81550fd6084e1098e42859b061c0c287e3102a1f4c26281df88a621720c3c181030e132c0a281df0d8613e415dc7d31041077e0c081870996038c305814500aa077c4108e3f0fa6221c26283190c3221dc2f9844510d9077e02a8181030e132c071860b06ca077c720881e83bf077c0c380e30fa6131427982bb10ea1ae443942bb830201dc03a8451100a0554069844510d5077e0c081870996182c0a2807700ea219440a86c30fa613141b2885d09e6218c223885b0ff6034c0aa418786be038e0a2818100ee))) (q (ReplayFast.packedGroup 6 0x12f2772c00900d13b8e240847f1d7d3b8624083e89dbf14f43b14edd80ae0fc40464edb84261caa75ac1071d693b6625e843107993b5e200880c9dab09c40484ed38a7a08a410c4ed184d23b3e29e82189ba70fdc6e94ecd8c8213bc24b460385fe180a69bc2751a6d3b2e25684ab0bf218a42f04ea581563a921c4c63307121a3a764c47d02fa3b1e1c3812a9d8b04542a54ec382ce138c74c4ec1890e121475fc51d0a4617821edc74707b53af671c8e8f0e1e1e3275dcde10e6a34da75cc04d1d25397638e8e5c9d6f057c6d04eb5809a3a6a289c1ed0a2606da6e2c53b1b893ace2fb852a9d630fcc3b147198e321e32757c44903193ab620a873a9c73138c71c4eab82763aa6058812a9d4f0fa409586350651105e23b84a8816702cc21a84169d4b058423a811c9d4739cc1f44ea188e6057c08e872f031930a661484929c5711cc0af8e2b02393a7e4058e1a9d3b14f411a821d1b760202410c41f10413a6e0b384e71d333a3c74bc18d1d2b1cb43854e8f87ea3a3a749c15f0f4a0232748c0ab01853a3e0b3808c9d1b015c1f8815f07470e8c0464e8b814e04b2744c5411c3701dc70d4e8787fe0fa2742c4af02563a0e1c3876c9c7b149c71e4e8189c212426dac269036236d205ec1b10446070405e80129cff095c02080869cfb150463c47178e2e1bfa73dc23900fd39e60b5817e9cef0fd40b58090838f01dc05880db038e00a273ac0db0c020372739c5451ce3150c2f04e6f81b60374707c6011c1d39b62ff82d8833f02ac0cf4e6b845a378629f81b11bc139a6113853f0da61c0c0a24e6785de09f2732c047077d398e6f1836586ca01a2730c4850bc138f62a0824d1c791e663cc86f89cbf0bb41044e5d8f2212f272dc6fb01051ece38086f90dda36bc3d94e598016023a72ac5270971394e01a81b1010639466dd8dcc9c9f1e54433c8670e0d393637c80829c87012429383c29b6336c40414e418a1614d26dbcdb31a8d1e761fb8db685b71e7416d4e3b809238ea71fc40d087938f62d885709bc70fdc6f14e3b8a4e0efa71cc46f092538862378e209c6b1c0c03e4e2f8016022a716c68309a103be07780f3005138ae33c870b011938a632085ab0ab1388e0d882189c43137c2494e1b8806373a07dc0fb00d1385e1de8e158bfa14aa708c05d005138262d185529bfb19042d585549bef08a46fac2691be61c1c0474df38e8614f41348765002208626f8c2691ba21f4a6f3c5171bdd378e0268dd29bc309d410c4ddd8066020a6e5c3d90929372629085290bc136fe6d68473023a003c3b14db9883e125a6dbc04d04ea023a6d2c0b1024d368e016807c9b4301340464d5184821b4a6a7c4010799351e026808e91b709a404847d38a7a09a410d47c789ae1f0e319838906511f061388d368f7b05ac0cf87bb801202322c2c53b04e216123dcc04d0df236bc04747b3811e002c10c47999b5e1e561348d368f1f09a404746d188061f4a2c7c0e91be5083e2c7820e82ff00cc0bf468b84821b4227ec40309f919f6201868a8c27088c706460788ce236a296c6070a59180e30186128c0b181433e467b8c0a19ea165c2b905951db616087c68def100c37b47618f721d823a4c76d0e911ce63b687388e4b1db439247198eda1c62387c76d0e1d1d963de87648e671ef439945c18f8617023c0c7c30f811df63e187988ed71e543b540138f66004a3bdc7b30f011d8e3dd87628ef31eec3c743db8efa0f6a3b2c77b07b51d8e3bc83da85b71d9416d47618ec60b6a375c76105b5004e37580129a8301dc0bc4d3787e236da193c415064d09f6305827c9a5b183470d4d278c1637d2339c0770ce5340e3048de699cb18246f04ce38c1a378a094c0770251049603b8124825701dc095412d80ee04b2346c60b0d190cbe160832e865b0b0419646958c161a52347c60b0d1d049e03b8126810f01d404346158c121852349c60b0d2502e616280b88a6f183429b45338c1a14ca3d4c60d1b4914d63068534836f0b0c0db46c78c1e368a21dc60f087510f6307843c8883183c22045d38ba61b1a3c9c7a90f2505fe055817f010532ce0248427194314a41e14c7988020fa23e4c47b0f9130a620c83bc8f571e543d54bb58a7a08d425b4b3f8cee161254cc05900b60be254bc53b0b092a562fb866a83bb192424a41d7820e13b40c9401b83ba006c0eb48df881e12223e4c4790bc1186e30d85568dcf1b9c3e486e88e3b1ef438e488b892a064c3c2ce230f09222628b84b88df71ef437d4887839a082a442c4770955220e31882d2910319242aa487f9bba0a6a43ecddd053121be1c0886f02f90cae1608387065521de277849490e70b04195486f85c60eb238dc71b01861eec388486d87260a623a9c76d0ea51ec620685e08b831ec42e046d58daa24da3d0c03f026e02c407047518f421ef43a8486b82c2139c083818c90d3040c01780c290cf1ef437d80808e271ef438948659b4e0c44431c2ef075920ae41584a890bf109c210880a90bb10a441d485b80920efa428c6ff0e5a064a426c5b3081520ee02383c29057109c411c4211019039630780e49043040c061443f89a2183c07a843e903b11940c547158f661c5240dc0ab02410ca61608328902f04043d2881183161cbe38d87bb0e51067623b819c88571db439744238856108c406c80b07d1) (q (ReplayFast.packedGroup 6 0x169c2c242bd80620af217fc2ff0c053dae23b8f889eaf11cc7b54eb9805e3ae24f3c24113cd042e01c810a9e5f0e2c79747d384521f4a302c3790c0938661fd8f5686b70d6c70c430b80860ef2075c30b01d53f56076807a864f183c1934fd38a7e08727e8c0e902f93f3e23e813509593f361ce82989f97199c7e04fc988de12f27e3c15d02590e361c685968f53142c3d44fc588ee13dc255451f808a147a7e1c043010d1b6e09d86da8bcb13fc20542bd857a0ae42f24fc188fa05042574fbf82e2120c09981268b3f167c0c68fbd80121cac38980c29f77139c21983ed0979126e24d83e89f7301347474fb788de1252742c14d016211f47428f0c9f6b095c2ba4fb38be618527d8c73d0426124c1ec85529f5f01a400581c2901b108424c880c9f5b145c42d4fab8a2e0eea097c483025d3b661fa8ed89ee700f41de4db582ce0fd4271846f1ee51bd601f80868de71bcc6d786f50e8636d26d9c2691b661e3a7d2c4f308153a66206843a8f6b11bc758459f82ce3a622ccc59f07be1662301cfa50f6a180a7d4c0b102493e9e076810e9c9317b4724420187ce0f84100827a9b7736ec767477589f2102a182c3050bc60cdc31183a10eea192a7d2c5e705951b5e36b83131c612fde607831d17ed3e8e0748176973308bc5cc45f5829217d27cfc5ef0c291886311831e8c0b1a7c3108604870b0e142ce47778eee368a0bdcddb1b5a086c10b83d9001a048208ec473023a05ec04045f58cbe12b2186c5f5061936de7cf811c90271be46d787010dda36da0c2c1811a8206120c1c8530fc2060c409430d861a0dc27d0c363095d391672288049f3f0f540464e198c02036470c4f9d87ca14042554f9b8cce15ca727c2271c9d3d0e1fc8f429f3317cc6f24f739ee612f27cbc70f0f2d3b9e2378ee69f2b0a5c18082989f2705447bd4f91847a02027c7c1b11b9939ee01a8e7a9f1b19942f0429b88ee0fec7c4405183f208e414d404f809e01427c5c04f00d13e2627984d69f0f06c410e4f839bc609c47c1481782be0e4c080881699f30fd467c4f858f1e3e0e77e82969ef701047bd4f8190163c8240bc81703163a546d04f7f84d20a5a7bec39303ad3dee12980869bf714fc6fd4315862a081a7bcc1030319081601d82049eef014c0b1808c804300841db83ce9eeb0fe46d445338a1614ca7b9c7970e1e02327b8c22d1cd636ec6ee4f6f88e6057c08f4f6d9bbe02027b5c31d024114960af818f0e561ca438e8daf0122022c1ea8009023905be05a816f024d147e16881d48223149428f85e081af0c2c06b81109ed3078c296c5070a593d9e113807e9ecb11cc08e4f6389c611bc0ee4ed988de1de46d784e31d1e059c0258ed89ec30bcc170810f0ca53d7e120807e9e9f0e747a74f5d87a632127adc4951eb338d43c648e78c82239c22888f69eaf13e42db840a9e8b3d140414f558bf210ba780c47709ea3c027a9cf4501013c5609f8f149ea3010c1e1405180a21bc24c6c99308c226327a7c4f103253cae08088958592225277ac3110761342617782df0225340615683b299f305ac6d04bbd8bf217dc1dd4ba78486020a4f4c4a10bf219a24c5c151010d035639d8ef50879033606a80cd005125e66e484468f8b2ef43e24975846a08cc5d3497392e6262c4bc8333130125ce4b9897b067625d24b9c337068225ca075c0d713d1039e07580e700512ef612088e48f7b36b46d783f50f792e76026805715c127be078802893d3180416b49e7848e091467c48e591ca34ac1218d0091cb08f411c8d088f8b1f145de823717451e06026808a8c9b1884795864d0f021f2a462c8c513ce238423188e493cf11a423289ee918b112c228845311d91f16120823b047e2e723dfc8cb118e153c46246038bce180a377c6ef0f891d9e3b387be93cb1834305859691bb017c1e74619808a036a303c0630c31113e46e860713ca113c22489e893cb279c22d89ee8c0f1184303845513c93d3654c8072909b0ff44264f4b883e3d1a3bbc04d0eed3d263d980808f771eec08e4f4789963d163c484929e8701741e64f418df63cfe11a807e9c5f08a413482990e9a1d2c3a18daf1c5e3b4a79ec24101013cee09a86729e73120c0b884d29e6f107c7104f3584ea3482085c10b059e036a799c53d04393ae608080ab01861c446d78dad1d713cc624181288c5718a431583e89e5f06640be4f2d802a00840ed4dfb84d6086a1e0cde91bf60f02795c6210cf53ca66788cf50c8233b2793c5410ae53c9631382d29e4700541e747af88de1eba790c4771e3f100c1f44f1d806a091403f475b871e1a521d7c3df075e13441c7868e83fb06fc16581fd0e7f1cfc3ad4ec79d8e369278dce85024d3c6634186e89e2f04d478ac47d09553c4e1f184aa9e2300fc0a68086873f10b41cf4f0f89063c3609b8da49c5b100c7164f0b88e6124a784c23501013c1e3a38490825f04bc0b88da49ce315dc2b886291ce10f6e710846f07b53c162a28543084e10842f04f03820a030a39cc7390f4d3c0632e84a89dff06c40e144b5805a12d277ecdaf0e953bee287850b00520f441e783ff064d081608582049df309a46d78ddb1ba6002c7694ef787fe381277ac3ff079d3bce6d78edc9de3007c0394eef890605f2776c22907e237c2775c5410b393ba638781448eaf1d5c1944ee78866) (ReplayFast.packedGroup 6 0x34848678d2307d613ec205809f0146168c2d78b2b19fe347c345863b0c82190c68a8f891a0d0f5e1eb8f6b813233621ebcc2507ee348404d8cff1ed634541fa8d19219e348c1eb84ef073a09a48668d1f0a82386c2928ca6a19f13e442650cd845209a46fe8ffd1f993dae03a8c2507ee34841fa8d1907d613cc81e90b91e42102c6918d1f0b12026404d85a31ed6336467f815d21970e7471750c9897238547b950c787a62caa862c72d03ad430e1138cfea183133c68a50bfa0e212b2819c13d1ef5372e0af8edc8e7f020438086ff091e1d1c36fcdcb0aad0d4e0a780b106a63aaa188c3130be21b7c30b42ff8d620bfa0d6c1ad06223e9a0ffc2cb0e7e07fa716ce2d2066274c35489faa0671a9c35e89e09c5b1ae435b86a113ad076e02282d103b5132675f84b881cb11dc71680e50ded130e26484c307d11d2627790328173105407880b88e4b089c04041218e4a1d2409050bd800a373285bc48305820b1485b50bb844e2a3a735ca811cd62b3284cc135213142e62a08f20a16f05c409640678016019a3a0c741052d42d62398fdc943f28740af8a1e80df11dc1f4406d80de01b401450b385ce09e2858c04d0f1d41de024825520ed42be04288faa15b1cd480450ab810a246a77ecefd10d942a6021825720ed2a1e1228a86a14f0ba417382dd05d6412a816c2c1058a40b20e2c0370389429683a8eb89fbf10647b94a1f82ba0b041628a1d143e059c096848314513bbe17382eb05820b140928eef1fbd3c7e2a08f1e9de73bcc37c507785860afc29381da9edf0c747b74203840641da708c2c3058a3842851c13f2131428616182c50072384249bc4830259249e49b833b124d427e0a09098a13b044c06d509b84b2021a84cc47d1fbd3ac61188eb0a12f1ca40c6432581620c9480750958c761842803c249200d424e2888534a12314ac1dd508f8a2e2ed2140c193031a0c041bb8280a11b0434448508b8f12125a83ac419061516e62dc865d0aed235e0b08ea508ea41d246ac4190775153e46b854f11a9422618d812c9d170c6c0ae8e8aa10f02c4807508588e621da841c649092d3976286854a8bf717ec16c47978f2e3a9208cc4751cba0462840cddd20f341e437f4ba7806a2e9a83fc50d0a96171429547979ffe1c943cb4dbf9b7e1e0a83ec2c9018141ee07684409fa706c47e941c58592071208dc233023541e63a38f36a0ef00ec80050758e3a1e4425f507381d239ba838c56507d141be11682311a0d2a1e1168a86826704b40938133065141b63339026a0d7197c8134f8d8cae3e32802c141200941a62b084a8a0cf0c4408750659dde04aa831c34d0259418617982e1021d019e0e0800900ce0302090c121001a0872331c24f0aee198c738505f86363f623d7c6450f5d41761f184ae910b13cc442505b82be3d921a9c35301c141661168cdaa0af059c76e505587061672829c7350435414609c8da4a0030afc16181d49c6313fc81345f39c62185c2f984ae9d071b6c7558e8320013e961fd8fa49c4b389403e411b863a3ccc006811aa09f129c3384eb19d623932826c14920910f4602e83d0a097286450b82f8a093140425645998c161662823c2bf05820da2822c5a50a76410e3218610a08309d43d9c7b300fd40fe730812c9cb301fc38086f90dda36bc72c8ece82f70c740bd8e4ca07b13fc42648778c8221da813c47d028212b230cc2d10c31400609d9000882f13cc20b500da04e10f22c0cf690c0a1602757c4e72019110e2218eae9f6f138c7db503b863a05ea382c4f70e0940e609a8ff8a06f190430850358b461562819c39d032540c60da8028a05f13a41ce81909f9b16ac7e6502d88fa04b22bdc57b097540ae31d8e069bbf377c7af44b1829212c2814c4f708ee19f2813c40d01b91b16362827ca04319247d7500b881a1b1c06d472fa0421cbc805481182c2204475250258206064a3a7c72d0e9d1a4e1c18692a04718d41965021863a047a28ac1b50a291f9629e87e4a0330e4c80c501f86360d1a80ec6870c71406e0a684aea03309ac11282989d5304dc75450179bb63b4a374c68309ea1ba217fc34105fd405615f82c303b1404e0018f64815f00e408480af01b9404618d821ea01f04e4095500d88663ffa436c23f10d9402e0b087f8a01314f41178e229feb14fc7fa4027804e0752440c23f1101370e1148dc28e7314f477f87390aad3ebe0c98785092d3e863c5848f1c513a160808ea50e461c7c39b835d1f5d1e863d0813708fa3c447d08e84a00f0b441b540c7801a031a802c0e9016a19ca801c13f200311f4257471b82023a94055871a9fff058423a84bc9ffb084c3a64619816204e430c4ffb827e3fe623e81289fb3120c7ec4ff79d960fa27fac26b0b053fce1c083ac9f5304dc7d44ff189c63d8c3c287f89d5711f47554fef89de0e5c0c74fed857e0b0c0ed4feb82b63f640ac4fe988e612527f3c22d0462342a7f2c24f0cce15da7f1c24f1f353f861168cd89d6311bc29f8eb0823f11d40b0811e9fbf0b14160812a9fbb10647a9418789ba061a7edc0b10272011416880e09cc3121c7304fd9816204b27ebc6671f1305240ce4b3f87e62cfa77dc0e9021d3bb62e78efa838f01140e34df1845237c26f9c2291be51bce11186f2860b1ac41824e7988ea39e2729c0571dd9180e1138e528b0b)))) (q (q (ReplayFast.packedGroup 6 0x309467f81671b420134385872d0f4219e468a47a188521e8233cc00f1a32059c110814317420f5c23784e30ff2341c12c8df51a3d047e0078d1902c2138c2378143174200fc33c872d0e8e3d9408f818d031e124c7db80a701f20cdc20c8f5701b9167e0a180991741050e2cf8f59001e34640a18d1514fe31ac02383bd0832388253fc1431a2a003c68c862da0f2132a2cfc1431a2a30940078d19005600b459583bd083221f404f8cd8828737ec2cf8143013e2caa0a1c59f0a0230940078d1907ae2a14540804d14fe023467c815d194e3cec81c8077026a11f400c801f016e412425583bf0bf218b42f08eed028529fe61284cf18d6167c280800f1a322a1454087070e3a067c6538077026a11f4824816f095617e4210843d07a6343c1fc83cd1dae0f2c1f480612125167e6128cd90b3e29fc595459f899e31ac0078d1902ce00f41de84e7020610642cf4a7f801e346475a8c2490fb38e475e878d000238d243bc2271ea50c96243832486a70d4c7e04281827e09447e141e18a2e3d42049cf511f8615b4257400f984a024c68a800f19fe0f5c53f8a830146028404d8cd916562e846d184ed020e013401686f90dfa1bfc6d7835d0e5a351c7bb806903c20a0213bc52f1c29024e43b8ba1001e33fc0508b2b0146336408384f307f6024c1eb8a7f1506102c26785b50b7a0ad4635810d1a42348c265827709e21be437f88b91b5e1cb47bb828090ef003c04d8cfe8ecb3d0438344c7807a12e41de85fd091b14342954093801e33fc1eb80a101362cac5d08d470e0e1bec26584c6801f30940078d1508ee2a6c5d080931a3e09a43b28d210b4e3be43cf874b0fca18ec04c84f319b212b4436848c8ecb09a40498d1f0452003c68a8a9b17420f5c04a809916563364026878f0e1a16447e6903d1a4512360a88d06801f2a6c5d08f6b15362e840498d1f07ae02545958c25009a21f439e848d194e38ac239800f10ee1d94691853b09f22134690487d8e0e21f2246c2130126347c2468d070c9230941fd853d219a1f9469185a30ee912362418a9b174202545958c25009a024c68f83d7027a1e3c13482291bea37c4383870b06361c4c3a1872d1e6204ac767815d014e02c40028c6b020236f424680c290fb2a6c5d083d7012a21f45954dcd8e02123c6e14a9b95362cac61280931a3e09041eb803d09720ef42fe852b0a163dd468780571b9a219c0474dcd84d23092614c24104d2396254dc0931a3e090436986f91b5e0f5c43ed0b11849086e2d7840a82870f4c68740938286329c04986f91b5e0f5c612821b19b23adc0af8b2b012202841348cfe8437309404986f91b5e0f5c10d44c98a8a0f7c02e8f73099210341e6421b813e028c59590b119fd050e0a18c6b10fa2e840198c2501261be46d7821b07ae14fc3ce827516561ecc05090c2843f3fac798421b9d1234820a1c48300ee024c37c8daf02864144612815d0435050e241807701261be46d78c25043605747868ba102860f7c04e421b87ae024476e82751a1e39f46904143a0de309404987010dda3f6418d8c290a72150479a821a8263120c03b8e86813b120c03b809787f60fa2049cf6f000a00040498ba1099602046358097194e120c7448d21184a41bc05883d720a2403c0ae831b04ea14fc0468735043d025e54d8d151ede025c66c800300020f5c83840979ede024c5d0802d1656020404e90c28127025c7b7802b010e373466c8093028604c26e6cf6f15363454001800107ae373465390719c5630927abc14b1a0d37367b7802b012e021c09b887c812f2a6c68a8f6f0006000400283d7044202045d0825119fe025c66c8c251c5609a43c78ca70e0e1d0c6e682191a4214e470d4131965600bc63540979536345411080811742094467f82591a0e3dbc001800107ae025c6128131194d2a6e7b78a9b174237ee01984c689ab09644c541318f1e36ac7ab409781262cac612804d012e33fc1eb848302e204c40938f3109aa0c6c74482211a421e3c39a8dfa9edf0f5c03e8ba1013202546128cd916562a6c68a887d007e41c4043814b026e341c6538f6f1d6d41c604c8cd91536345404a8b2b184a013404d8cff07ae0964683878f07264314385487d953621f468a4a9b95360254595809919b2309403a83fb08ee13cc85f8c6b02024294653813f095a41c484650bf80ea3c440a690be9537026c67f80951656026466c8c250442435468a8f1109e631ac54d90a5194d2a6e8368a9aa1ab088404d8cff1f8621f40a58a9a90fb01d4612809919b202545958c6b0202013404d8cff07f62a145408def1c323b8c69183e90e9215043948d211b5e374a392c26b044e1c941ce887ca1a700540308e41077d3dbe383871d1edd220629d85a7110143462d3886c9f1305c479d4c2980ee373a54dc2251a0d235628b88d490bf01d4185881590be3c82263c4cf18d50fae12080810e021bfc24787471bfa0f6443b43d787ae2e8461283f71a420fd468c83eb07aa131c67f80a10b6a2cac20584dd09e634546d18f4b0dfe31ac345c0470e8e30a2263c68b19b20f5c61283f51a320fdc69090cf1a460fc468783eb05060e74052805d079a3e2468f85410b5e386c2058ca70982131c262815f1cfa167454d88149f1330941f88d0f07ee34847ba852f0a9a4322345c3d7174230941fa8d1907ee) (q (ReplayFast.packedGroup 6 0x94c19b8aa092bf29242f38a170bce01340a785a3159a16fc43f8e3b2035179e7ba85e712bd25864448dc492bf053c5668a491556256e007877d9d0e1bb438687c08bcf1d4417482e7029e09fc16e803b0efa40042b48a1d159a29245508271077a179c17f809f0759179e1c9809f14ed0bfe2ec85cb05820afc4d089a7067626c4827891a83ff0b0415f895b060207fc4d289ab137626e419985e7143d07fe18082c1057e0bfc4db89a91346078c19b85eb03fd0bfe16082bf0d620bfc6b18337133d256e4ad895f05fe258250fc1e303fd28763a8877d007640042b485170b46094c5248ac91d2628aa3a8c14f0ba60b74174820d1eea07cc2d18a8f159a29243a88aaa90ff09c41fb8f848efb00ec80a45078a0e1e6c28dc77d0a351d4602b83f104e23e120a7c5af1592053c3a88043143a092e12582b520010b366e182cd0f1d1d462d98ad1151e0b74174887f041a053c2d182c3057e292450e80411732075428b825304d21d445504a1d8bba172c2958dee90ff02540a7c5b5029e2a3a3a6c8890aa5053e0a785b30b5e168c564809f143e07cc50e887f04d20a5c3a6874b0df61d0c6d78d1e90ff294c51e83eb073a290c43f8033099e28e250fc5a30b5e16cc0a7809f15920b0c15f90690076076428b83bd20de287651b8a1d1442287c865506f9b863a4c3d38a53147a1c0c1f58ddd148610a451c50698b5e053c832c5cb0bba416629584b8829f16cc2d785a320b2053c5644e939b861e7c3d38daf1bb61c0c68fcd1f1ebd37366e68d508aab09a46e18ffd052d053e52490a7009a28ac6a887010df2123c29e8dad1b5e155431d8ad11bfa190c55a8aa1213e29bc67c8ac309e611dc2568149029e29dc7498a60a0b316d454750418e86388a814c0492029406e75390a69733010480a47518c860e543a88558972b09a485687948eaf148c3ab448d8ab61232541c2b31cbe0ed24edc483210d17462e8842e8e2336bc38849c184d214924a3c53d2199251611489c08e2f00cc38b493f846a416234ccb991729193634c864c927b089c4e0471789961c5c064487f9ece089c43f469d8d5e1a744a248079abe08945d8417b846205ea2b9c6a3128d154649e893f0d322502108c8030fe60f9c10885730aa2201a497c3f7125714ec541492987a20f3420083b6842308444034125824a05da39fc92912561a8c4974125a0ca04922a8c5511abd07a612386490e7d07960f481e483cf079c4ed500f805e107c7814feb82be1ef484b4fe99b5a1ca408f4fbd8a920fa27c7c4eb0c823fa20f8c3cb079a142c0f885e11c82121c2a48c7890bb3c148348f50812711dc03a814d10ba10a404984ab203613d43158a949ef3059c74d8fbd023d015602a82149edf425420b4f6b809a36d27b2c47d088117be30a8ce50bde15ba7abc8511b453d060b38a9a83cb07940144f3b8a1e00a22f9c62f0d190c4e18985f29e6b00c40344f0d801e34ec0fc8b56980b33240b38c049c07171470147cd8a1e06da3d6c5db0baa122236fc73d04261b7a33dc16702be331a220c3f907d10f261938029079203dc22045ad8cf616b43d687cc9d47358c18e8cd0837f06fc00746f582961bd2398c0310e611d5e7718ea2824304843c6417589063c34754817520661d5a797cee30ac60fa22aec55d07d13bfe02383fb09720ef42fe8ee3084a3a8a77cc59d0b2e07bc29b4df59cb237d276ac0471d7e0efa6d5ced90df2368a08cc16b0231067e0cf8dab19f13b3e1178de09d97059c08f4e0d87f6102a705c1031d2126f6208840f02551bd612c86f48ecf072475646238c46192c3b3831e867b0d1419e89bc93ff1404205487588d2114c43a49c19c1a382a19ac33506860cfc4e0459f8cf227fc2cf89dc9d8f0b8417981129d7b10642484ead807a01740394ea783f2003a690c2311a4119e633a867887af1a941eb430586e60c122c2c3f70b093a1e1118f8e9cb302c476340b388fe02ca71ac173205137ee0748f2e81e303c47564df580ee3a9a6ecc3e31d95345631783e88e631e543988d149b7b13b47a94db38bfa10ba695cdaf1b9511163e184449a4713e46ae4d21846a089c6954d1f800200146d94d1982be240a68ac1f90446379c77f4d0f8bb614aa683c2570ae133fe1c6827899b3165c1c68882994f005450183bc98d7140c4264c25873a358a5d0c5db0b8e10ba595cce51f6620ea54dc3f71da92a1602383bc950708d48204a818ace3aca53fc43d05de0ca2502c0f5025902d602f80b5079a03d43394a038796237471f49e785be09e24efcdd91bb923964f388e48e37167c4ff869b8b3e1c6a33cc69b13fe167c33c469b8d421aa434d89de93b70e2c13f471b8d6628122cfc6b90d4a167a33cc6a10d32276a2cfc6b114050f5e34c86a313a9050e17585df0879047e2738f78801f050c5d0800f07f2343c04a90c6801f050c5d08075001e34641eb8a851502167c66c8043023e31ac33c8ca714fe2cac08083bd1bde30940b38da1009a1c2c396809b19fe40bc6918ec31a2a04fc23e842109fe0fa42868eca8cf3050c5d08679012a2caa33cc00f1a32047c635859f19b2050c5d0802f20ea1c6a08fd0c1001e346433c8ca7023e1c2c53f8b2b19f2309253fc143012a2e8208fc59f19b219e408f8ca68cf3050c5d0859f19b2003c68c83d7026e02547e1809b1656) (ReplayFast.packedGroup 6 0x57c7878cc48b6316c412786551e4d39de2419063135112ae1158de0824709a409140b7827e02dc78d40e581ca12aa10bc5390aa5048e18e847502d639dc383871d0e86048c006821686eb0e2c1ba827e865b18dc19647418e863a1a306c7870e2a03122ccc60d0b311a0e34186a68aef149c2bb430984d607e4111874085af180418482d69c2f385c25c4ea182d60fd41d14e9380ee121c76b47b18bfa1ec273acf431eea12e47b987a91c0a3ab24e7c4730d21072e0a68f1100ea11f407440c78592031c0e240e9816200fc75481271cb205f44f780e901e639d40e580da939b066477d436f86de274c22589ce86df118c22889cc8193128c250836e818b032400180c49c57015c1f88e2b00063a32742c9ef20e605f2441c38921720b522f6c261118507f62f681fc8d2b0bb4030869485a7220c68a82d2950f12e45438f7290cf219c6e54e8187f20f3486983ca9cd738541df4e5f9d4e350a325c3410c9537c633f86e29bbf10cc02b8db490c7361c69d85a71b111bbe17188628c9717ac37386ef0c95371e09e909a875b0c3c1d681cd1cbd37062be8efa862b01c418a4db79fce08ac5d24623846234a2092c38101d204921b9c3730c45347e39d80f509ad0ebe1f183ae9253091c68f45f589ea17d230bd0a90c2d1c6e02e8928867b0d0c19e46a987221c6a34dc6a90d3536ce1f68eae974700cc5d1421b87fa086a0f3c2a103cd018620080608d8b0e0c36240cf805e3a1205ec0cf0179019e00080668e4b16a43924d1f8066410a614c033206d1c6e33c871a8d37168c34d40e589ea03925d1c24720892e660b58ca295a306bc1da437f86fe415213ec38f04f91b9e17d86e69343059c1d1499d87e21cd208dc71d0e86046a2d0c60d05e20bd430585a0932700340058dad1b5e264a496c4811f791ce6117873880b3017402c873a82d30b8c0b44927807a11fc25c8db307790cce4938333068224b24cdc54107fa26824ccc3ed00ae059c04689979d2a1fe24c9c15f1b6d264621e81310e75263e2398f5a8d6f0ff4353ca1f1a5a165a350c98f0d4e265c35089928d4f1a9c35b899c931f26644cd86a3132121fe4f183be88cf0fd42378df688b7169c120887f04e200046ef445988b2116c233898e95570c2c543cba11c290eb618782a9075929be23b84ac94a7008c00b80da947312b408a4a378352371a388cdcb0e223a42510c57d1fe5287e2cb81ef0b3915c62938570943b16bc2954735848209a4614853d000a000410c87350f1d286e176817c927b0254309c945127a184c5d144e18a2e13820edc25503b528467b98421084e12e402e803d07ba0f9423d89fd1c223bb42f043c399ca3ecc1e14a078f923fda4fec60f0c1a0f2a4fdc3d31979275e4fd89fd0d62275a28ac52f0a29208e3e4882293df0b8c16f817c8ac315841f44353808e10a41a949e39dc63c7a4ddc14b1ef526e623786411d011b7631586dc936f0e040be49b18a8216bc2f745f588ee17d24d5c251010d26a62418126934f09d41178eba8eeb0fec3ba49a5848237143cf87a71b5e1c0c6e980011ebd25c609d847d0db639640be493f847607e44b84699927e1a624d1c13d1f8514c61fd847f07d101860308531079d26862d7859c933f17e43d1c40f085d1d063a08e8689c311bc714864109c23c1c3d149718b4e3e0a4b0c701091e25824b6c0e7021d257e1d486e2926f15042d88fe2901b109c40647b98972142c8644751877a00541e64575844e42f47b341db9c86149c216842503b639cc0da85750caa178215cc2b906ee3704373c5eb06820b2a1b0c361034a02140ad40f781ee27ba06ac40d01a9190e1158fd28c2f39fc2938e431e0a129c7da41e18832078206ec0dd01be0b440ac45e787f2102a26cc0ab1d41051629d83f7028912d613a8035045a1eca159ca8f01420acc54742ff848a3d4a159c24b00820ba417382dd05d60b041628a4920960acc1fc840b0146137453b82ff1586368c08386ff0e5a06340ae815f126e29ba17fceb514ed0ace16e82e905d60b9c82583d315550abe34186e6855702ac807429f8e561ca439e8daf09b20232125c09b1455080e0af888c83ff19e438d89e28083080c54780410446003c12582030082088417482dd041a07fa125c203008242ec04a8a2a840701042dd809b0406092c1178a2e849701042dd820303722a1a101c04104420ad400781ff85860afc02481d4829f00b43084041808217742e5824b0b76053c1019058829f179c0a782751491053e02082ab055e0a7c125814f0ba616f42dd806520ca06e401d8249077a172c2ec866b05ba185c55081ff05fd0a8e3dc86d28497092c2f38041029e17642e582e705ba0b0415f85bb0b7a1a3c30b895f0092267c51584b5140e286c151829f055e0924508866b0c8609d44d889a5066626aa151c5e70082400415182b304ea259c4b886a512d912d6020895f0ea2145c2f3899f0a76168c25a499f808216ec564495f85d20b74173814f04960bac524904b14561b4c38086ed1cd5092e02085dd0b96010c1258def0b7614aa3a8c04920520aac7f645e7829e2b322acc4e31f9101065478041029e174a020c751029e168c17482e705ba0bac2f3895f0b6e2b34524904b159209c41fb8de3009a3e14383870d20361bec109859105321b4c5158b990082145c80085591be2))) (q (q (ReplayFast.packedGroup 6 0x87a4c3c167132e3d024bbc14908ee067427b84030d963e320a2c3b908de05124b9cdc910b5035602e83d101aa3dca4b0c26b1895014e120805300fd1dfe3bf8d5f04822eda403c2291a42201a029c70100a61be240dcf83001d1c3e681870f1d5916162c284531035180e33783250cd10476301800e800708d408e8003209525163d484b8928711cc6fb493386361f4a48fc24112c202023d9c03d1ee612e402e8523085e103448583e1079915d613883f70a7e089c2ba87b30e0e247a057c13b015d249e72084b880a716443d58daf00a524961208ddc92472bb40b08aea8f3f139c3cf49219cb23f4430c479f87ea11d43dd87f8815f369472c80af02f9181e17582e90c0d0b36166879f0016405a48fc0011ba50b6e1e588dd05b505160a287c092372c2c0818b2092230414631490d805a26822e8c5c30ba1242e02e8411081a1c6c01448f19f6a00cc72d872a9107089c7bf40e1864e402c070485d8b92343a40dc45111e1081e0b38ff083cb079410347cf88de36f23d7c70d01211d9e4f78efa8e473e5c7e4471f87ea1cd2387cde909711616471846913e50b5e01e8e99077903ae07582d700e5145640585148b07057c3fc445b8a16385205cc05d1c0a02e43b3437b847e357216dc3272019078e08a87b080a709042d3853b04e20fdc4d2845b1ba616143e08a9b1f2a160c0f18f6900a60dec16d46bb8066382a355c79f1bb63a1a0a2c70f028919c63388dff194115de12685768d470a0c159824d1966149c8078e708d1b148c2b745f39f6633941dd40138062004a1d6c3ad1fce2efa115c9fd1561019e2f9868d0c620fa2009c2c9045611d4009831d10361c8c033871e8d3f27dc34989d08c8b19147ad4495974e1e243d7445988b21a7a19ece2d067a125435d86ab1401125619e8e2d13ba1a8c4ec41a78952069c2574471a0c61f3c7004385a0460e121b9c3dd19b10bf62388494816f11e405b41fd85fa07f219bcea716d1066e19b8372824b066c09243ad866236da154c2a907591ff623b89268037339400d41dba0ee076a3d8c60f0f611f0e3ae888283e301dc0f840dd808a03722aac2290aa91ee62a6894485730bec15c46ad87c621722ccc7b91ee905d603b817485eb0bd417882790b31171e2e385d50cd91a960d181af09590e3e1bf838e8cf3150432a83230cf104661fa81188d3f2634461401b9c3a37b400d469d85be0dc2230c8050ffa11843ea40278032009a34dc6ef20cd15ce2b9893312220a1c48f45738ae60a2c144890c8ae7242c149891a870b1f0c1c28e0086670ccc4908925066e248a1a1c3d7068515462a8869d0ae6250a33cc4812039167e496839e87af275c1eb89f90d3e274a1a1c3431ac5115622a83410676272222ac9bf066e270a1c7ca1f04f216721c5c38f071616721a2ce61024d0cf67168df913ea1a944e84339900a1ffc22a87d4866b0cd44b9833d138a0ce44e541ff8cf207fc2cf869b0d5a27821a1c9770686271c19f89d486870d141a189c292ef25dc4ca8341130d0cd61c8833512e5048e1128122a0c718dc194499f8f860e1419440678e6e1c5403347a3933e148c3d1830aa0b33f6c6f75057807e04dc04350558912103c185504f847206c413488129fdf19147f7839702ba42241a349a1809a2682634c03318d131560af816718a934660af8d19010a25322acc6ff0e8e1cb437c877902ce0fd42ac8e388f771cac394871d1b5e1eea825c0090745411601c83a6a08700e428983a6a0833f6c25c503782ce1fe27cdc4ed020613627a2c4431f911566221855897331ef46b2420980c23814756820905c610f2330cba70f123882300c4731e890b6616c86010cc212ba162c2c5057e0bac16e909c8e5f139c397411f8e5a047a3ccc2591f3502f601880bc8f1f059c5cc463d806a1e3a24ac4ef0c7a12523c7c7991ecd19f60b9867c817b07e43c786f3017a1c226ebc92d1bad02f605e8068a0630e74277818ea05300d47464db1806636c4747501b845a1b4a696c047203533fe1748d2d19fd4096343867f0a090e9e03b83a6a0031b0c79245378a6e33fe67f859a8ae3095c2b84a83861e2a0a7edc0771d820fa24cfcf51133e15ba106c2dd05d208348004f2d85da34b41c645718a4e375212ac54104aa15c2741c07701620a0c159804904920b4421490310a423cb2311c2270c4515d637d87430ae910a6192839f1fb50d4e21483531d05406e1cf83bca02b11cc0ee500f8842390a770c5451dc13fe60ae903e9fef0c6c7fc40f1826a03c2799c2c901891d063a087069e6332bc0cf8c74888b0c6c79940e589ea0392078cf8909ee05c479880f1088922f608388bc855f24b41574013815606c418e80130e3e206a7f9c14b1f851a0e2018682925b100c4964fed88563df20f0c1e12105192e238864a9fa73df46af4f1b85ee0bc40bb86cc9e273c6c3ca4423880611dc36580751e4205342118f129f7b0e4c4084fb5872640927c2cc251a9a0e5c6944f8398563a1c6254f5f8a7a08cc30d4f1b844609a48208706818f00dc11b80c6838b00340e2461b8c92010c18583bf0832145c30d90829dd311bc77490569e2304dc787c0b11be93bf63e082711df93b4e1358ed29e0f0d5415b4ef180323bc275dc3d316ad3abe1e98ae49d533aa46c24c25872630926ebc40313ca375c1f44ea982ba) (ReplayFast.packedGroup 6 0x27c3994a198af2027c3998a0380923a041de885b086a14a421749b5813e3aba248cb7b17c22e3420f84eb0c821242153c3f7054d1d0625a8741172d101620283e88e83028c25a800f013e2b945d787198e82378a248c47305561c642484997813e2b924c6c523085a20ea4aac3d31a19116e1fc83bd077e116c50149499d76359a47ac3bf1c2a142c1e844b5896a003a46acf23077d234e08281c584862e9c38086fd0e6e1c5479988d5038a234a474c4e5023112d61fb84b491c70f4c64048dd87a635da469c03520f90a561c98237052923461ff8365018d22e607b843c912b00c402681f91cc521260838eb908ae2aaa422c1031129210e198818102be2524510899686cb0d94255c5790136060430b84aa8f83072c1fd87b48c2f06042bc8095013601bc3e082711086378c386859107a63e4c5578d550c2e43446bb48439f2628645a28b4d0c2e26345b347c18136203a26ac4e71fd50d9604d8365030215e4255c09515ea01bc1e98c3886cb026c0c08579012a210c037800f101e0d9402184d5169a1f042558706908702540c0857900de003c407895b169a24fc6bb480f96721fa61e98d32818f031c5e743d187f2329c1e742a784ea374476740c787fe031c014cb73005222e415383d10af21f7e1fc885b00923a041de8521081a10f420ac2f30a6a2372153c02909e606042678fa5021a16f415387df020e10545f047df95b22ba4081841584ea13c446843d180521cca1dbc0e702250cd654a81ff066a358a0dec4ff20d500a60148b728077059c3f440299caa028401d81810af206f41fc8f431eea01744fe802900ee038c13d82710196211427984091a82211c40785a71535032e22b846508c6210c3ef8f99109100a61db8029079210542798477076e174c04b90930a220b8417681eb1bb23d340659060837b06f4050885b099e3dcc7d2852108423a644698ba9144a289c5e38bc316ee09c429d85a71e82139c383870d0e161c743d5872d1d4a2cfc1e88b8717963e3471848d39f4a133c5d78bdd17ae2dec13885a702ce10cc08188e3136a37ec4aa41bd814206f42bc85bf09fe01041fb885b099e3dcc21088d3145a2ebc5ee8bd71b92263427384330ca22eec8138dec91a72ea45e18b7702ce3d0408f870a837b15e42df804101eb13fc1fd84770d96216c7b984211b921a0407a84d0818f0ffc06381bd1173060405247e982be2e2a0dec1bd16e5019e3f4806711e906f60de8ae50bcb3ad45eb42b58b7a17920dec4f307f611dc2678e0d056a16f41588181021a003c572810717c213c445c87e7118606f40dd83e911d2234c2ff848c8e673abc5e240c787fe02840634711972a2f0a063cb731ba6133c7b984b90832108428b8df5145a003c5bd8a2b175e040c01b87c10e221c1c5c687130e6611c4063840720da2eea6fac00f175e2e545ee40af88fa02ba537c4f314dd37b65bd8bd70f2e2e326e9c1810af203545e24365809a378c083803103f20d926dcc3d31ad11b7627988850dba29ba07ac07b01ea0a6a6dbcae307a62f0a13ec27d09a51c160ca829a846714ec1fb827504660c74829808e87ff0ffc67683ff01322f3a1ffc3ff172e02542bc8b1f07a633ac04d806f87f201d46f780431d020ef42fe860f0042108407b843d09e601bc7d2855b091a143402085bf1f2637246ec86810ca204fc14d857d14420dc437240d59eea133c7b984b90f52142c06a8eac87ff026426780a3013e2dcc280857914562ebc5bd8ae5009a04140178de307a61c1c3848bc50e260d741fc8e8100d2102c7538e3b0092216c2df83bd0a4210643d886511f9e3a445c6406f87fe01ba1c4cdef1d02010c1de81e39742078a195c38906561c1213ec27d09a1369601090449a1f057482f4949a15e2522685c47d027e12b2428c39310a23e42634cf5f1a5125b603a8b208e9b09cc04741d183a21d3238dc15f03190f86712819287a32ddc7da8bb681db00d463440d5807a1c6c1e88fa701da0b8429a80d487a301741e883cd1c820f844b6471b80423bdc38d4d0381d60daa66cc53f04ea3d224b6c2e112d930c60238c30859b09a41668dc28bd314346f7452d99ce26ec6304507822a10bc2a5840f07d106ce6e187e50bd23b4c7fa81b30a0d075e14681d68a0f141c2964ca1a09e1b4a4b0c26912c131e605984810a293196083810518c915ee3bc857a8f6b11f409d8f0e8af711bc2bd87b4824314f40904c6382923f12592c245164912ae3a184aa977b109c5de84ae980b0cb48118c78964324b4059851495d742946624aab82be3a5c75b4a9b82be3012502c327140a10f2500c1712071091e12282471a1504862398233024114564bc8dc9085a14541cf49f9820e041462e49f7864e10f4242812693e71bec38e901300f927863248db889572d14255800e92472d7c3c78922896b14fc25a49d793fa11c24d0c63513412446083891088e3148c4eb4329865218d4238458f9d8e163a4eec4831be902ce21280b293b32aac6f749d79ce63f6a4e9c4191509274611a8f5293970f4c5e249c980320efa090c12103b9271e78587191d2118363069082938b120c78849c386363fe24dfc7831e6d048618e8120934318dc1f44921924241424cbd0ab12cd26562d3888104e21e9c3a9886c930f0ffc6d4805d2085138e2718986931b169c77e421f8906)) (q (ReplayFast.packedGroup 6 0x2d022e9c3f91d0227f40a184aa87ef00a45af411d8c4604740ba427187ee059c3918f40823b38ec2bc8271096a174c007811d0e1b1df45e245d39ee6109425c83f91eea017473a89fd0ba6338c3d486530eae30c43fa462382ea188c04a802916ce0b362d383f71bce0b32311c1750c2f12d425c85170a5a15d45ee452d87ee169c16644b5811e000c052417582ea0a9e04a81db811e00a459c4175811e2ebc0ba808f005212d41fb8e55141e076c3118cd884eb0fec6e742138dfe1cb437c877909da059c7a2887c8377038c54781bb1dfe0fec53589fd1c562a220ddcf73083221f46568e751c5634c20bac175018e023c00284cf1a7905d6276808f01c62a3c01483f70af205d45d88a2315ba14ec25c8f730bfa10642128921170a06ec1fd848307d209ec13a850d0bc2084c214862b1a5209844ba864912dd084e5d88b9b134e261c5d441bb811e00a456e83f70af22eb473a892b175106ce0f48d2882eb023c0028d4880531e7401483ff0916000c2bc8175036604c453b8388836705d40d98029000615e40988a7914ee12aa0d9c79d00520ffc24580030af206cc0dd81b3054e378c383821302ea1e7401483ff000602ec296888119e106ce1538de30e1a1eac3838743042600a400183f70c2e1c6466d83d303651c6644a893f1221185e1538de30e0e084c0ba80430f3a00a41ff8003077e145c30b8cdb1102371466b82211fe5185e38c82a68957010c03a8def07f20ef47408021084a03dc3ab843c854f00a40ebc08f000633820bac0290f3a280a014c107011e15e41e980291c7605d403a8043061637bc007851d112a2a3c69983f91d0200843d8840d01ee3b8421e4175820e1e740478a19175d00a63ce82a702ea12ac0144175854e185c6f1870b0e5a1c241ae870700920ef420c885b0a2e0f4c083804d00ca15e44ca8175104632044a48d77005e13b42d3806903ae3ec20bacde30e1a1644138808f0af226ec0ba892f10c621b46ac41759376378c385872d07a6041c1fb857909da3df45558d55196e0fe40ba87de932b0a9c30b885b0a420f4c083879d07ee15e40638a2b178a2f7451684ed132a208c5558bbb08522e3230bc3d3020e1e7404783f70af22ebc699861707f2208c3ef8d3b02ea13b451ccaab195d0a9e153810714310a9e026808f001e0a9c6a448d18916234250cc895001d272e03c80a4934b132c08fc167023e1bfa1d3c51703d1023e1d389a50142023c71d800516cd2696047879d8f3a1c1c37d8da292f30ac40ea492f9c76361a48dc43512e5201e0e28d5c8e27041c2768f568d470f4c6b746359abe3ad464888d31a35186e1518245001d18364618409056d001613a892f046a00146dd80808b731cb476543a7896a023a19fc6ff0e5a1c6a19ecc8f1aba040c0e242f180663a32172c3f913fa0eec1df8f050932005c22041e3877a078c1df424d8aee149c721824d0d463f942dc84a105ca0bc4304860b14fa0ec419e41bb904604c61e98cea811f026c0988e3b02620fdc40380c7067e041c2768aab0496019404780470e660ef41df8a2d171a0fe42128470811f201c19f83a716f6201c1fb80c7067e041c026841f04ea023c38387090e261d0c1ae80c51bc206ec79a43a787ee031c08384ed155601345c18b75005e3b0c29f8275173e2694047848302ba1c1c38987431042029c006901102590cfe04d8a028263026c09842f78c9213b4083841f0c1a3ebc19f861a82273a0c30c82f705ca044a098c80712f2280c48d83f7018e041c2768aab049601242bc83a7077a1f7c740885b0a421ec45c68131143218d47ec43a79396201a031c07700c60e9a50cc15d13491f1e24187c71fb1246e063848b00ca15e448d4a0380062e5a4d2ce971b4125e65ee8807009a0a9c00749439a46358a495c3b91dd124860af8dbf1e15246e399882394061f7a403c0a101362b923e2cf591c41000e0c08099000506ce2d381b28dbb0fec36e46e582722482338c0490ce103a609b80e88d0300bc78146519222246a2e5c3ed1dcd014e2eb80528b8b0a0c3e244d78506201a1b9c3e306e5111e2e5844684ab16bc12a434387fa3baa0f8c9fd03e10516372834281e3109c41140e980ee03a2029c5cd1d25000e3a08943014603c40018e3b0af21f7c0a2809f099e014a0a2c5790fbe027c2e2405380a6378c38386fb1aa22372029cb5f169a2d9c0a28b56800703c471d812f0ee2027c1fd84fb009215e402983bd13fa216c7068521008216fc1cf86810902135c0ae857507ee1ddc59d8b3500062c42029c09f00a5171659c802d07a6170e1fb892b1a6903c60788e3b0af21f7c04f880f0af21f7c42d8517134a08ce46e8b6681e315e404f80f10916280c71d8053846600b402942338aea2ce2029c3d315522ab469980531aed03c60788e3b0af213ec1fd85bf081503c671d83fb09f603c4020840a81e3027c27d80490af2170c42d83bd0a421714026894907a617d40788cbd1aee08cc6aa45c3813e216c28b85c28b8b3a0450187b108ee194434087051471170e59c89a516cd111e2e185c90b8a10b44bc40e79f663394223406381ce018a4dac057009a2c0a4a1c7411c76028c0638579136a250c3ef8ba9178e2f0c04f8b9d08cd250e5ee809f143204bc06380a307ee2ebc5728b8d009a250a50cc0c7091615e450c87df155f) (ReplayFast.packedGroup 6 0x2694584802d02c71d947dc4005800a01e405285b502c6040c0838b051f4a2c1a0b1c5b5021a058c1fe840b09ba0c0426586ff0e5a06340c9815d03ea0c7c7d28b5683eb01e411a8263118e22440ad84a5207a13cc15888ca82c716d41fe840b067a08d4016804d0da61c0437e86ff091e1bb41ae872d001e01a40fd81f503e6003c19884dd00ee045c0c6819302ba05940b1839105fa120c13a8fa50a722adc55987610362388c74e876904ce0c6c31082b70252155c308836106ce145c0df854e85fb0bf46c0433d80f208d4131800f067a22447d2815a863f2d5417e8b2886032c142798b0685fb05040d88ff71d390ac63598b64800b01e400280a4848f040c4fc8afe800b08d40028103020e2c22002c2470b6a0cc41fe810d000a084c08682b11611001627685ff02ba020437f87470e5a1bf438a807700f200cc20f8f4b1042125c23680a70c760fa409380050f7e151c70a88c08563020437f872d09da064c1c885ff02c605940ae87470dfa1c541ae811700f20134016806903e60c0400781f505623d2c41083d508da029c30d8127000a099c30642b1991e298c52f90cf03621d8464d8e9d0ed20bf418f421387ea18b41098eb51e3a2bf2123c4ed0916043403c815b046a098c04088910dfe040c083845f0e8e420c580411f808a01e4052800301ee04341d382470dce050411a848d0996047c158448d80063262158c89105623e946c842478006091c24684e702ce17fa246c003048e1b9c03c848d0b8616f42798263118613c46ce46e7800636222ffce2701011236001824701021be437f8daf0e5a12347d285c31f723b2c58645c39926201c68e448d991a345c0e28d5a874f000c03b848b0572156422d827520fe0e9a22dc0031b210e9e1dd81b397423b12089c0030c2d03de63281031619011602280f7014212e42678d3b0a42145c15984ed03d234a4548842881ef03dc02283fd00720acc0588077014212e47b984cf085a10940898cfd15163c7474f880b0df234e41f48daf1cc23a3c0258f3a82273dcc20c80a100ee21f426382751a8503de022800301ee0acc25c84cf0a2e14840508a931a7e10a427681b281ef011403b800309723dcc2678419014234fc43e8d4520fe09d2022c04501ee044c5478053101d044e07b804506a634ec59c804707fa170c1d38a8508b60efc216848d1c3503de02280df8006352a022c0df01ee16d4159811300a61c341fe804509da08d404086ff0e8e124e1de840b083221f476690831285014e22383fd150a014c4fe84250a290e9e2768da31d6a1bfc3a383bd08161064841849281ef044c02280f70006133c6c440f789da000c1df83a71ac1037e07b80df056609dc386406380ee018c70d892d0a8e0e7a06fc0f7008e0acc13b85c30dcd018e41d80470162386c2a3852b0bfe037c76387cd00c51b9e02383bd077e106421684251c2a21f42e78e9f16bd170e75a86a3077a0efc70d85471c2909de02383fd150a27f41df842d084a3a7c13b83d0892713b40838da30dfe1cb43a3818d09263b340ae846d20a2250a07bc00301ee1b9c1a985c28e1b133c4a446e7808e01dc00183bd077e106470a887d0a1a09d430bc6a316c5170e5ad83d31ad503de1fc80771d02011c54283bf0042109483f80f713210ae678e8da3165d0026019810309da107c2658f4b0e2e1be437e86ff07aa36bc38a872d0e8e3ddc410818d0326125c004874d057115d62658f4b0e021bf437f83d908da1bb438a872d045a06c4410818d1d160872271c05d08020f347b9840d1dad0d5627681030996107c38b86ff0e5a1d1c0c9818d13c23b3424b82fb0dce059441341d7824e04b473b8f068053057c4f9872b0e35001624584ed02b606341aa8fc68007075c04a80030052001458f41d783ae001401480030e82138c2ba8e5515b515461fc805d1b49138e30b81d7800a075a153c4f91239076e1fd8718823b10242a84005823a00141538095000a00a40ed836516ad076e00285790916076c1668def0a4e138a296c41f02063b0c000827e859b010c6f78389077a148c16642a7823a001404a82a6859b177c21742a7823a0a9c0148b67023a0b3400244b58bba3852153c2a70009023e0378388800b001429680c70916023c25a8e550f661c3400744b58a5a12d2047c52d011e2eba296c5750a5a001404781db1caa170c39187430df2132a3a1cdaf1a6d1c8e0478c748b8731bc7b88cfa8a5b0014001808f0af2029406a87b2896b00a4572427f82063de2002c005096a12e428b827f0a5a2f7213fc5750009025e3fe84c7012e09ec49e825f105d001604780e3151e000c2bc827f0b860fec00287fd07d2131c39187431f4a03d42df4743811e34ea391c0d51045170e13f80c7011e15e40028e7518ea00cc08185c300ae3a6c6a1400584fe031c0478029000909fe04780e30af2122c39183fb04fe141e25c8f73150e14a429085068e4700a404786231ee610645d7887d1a85188e56e8aff0c5a2cda16fcef31e3909fe014808f15ba00160028b3a84e3418413f817585de0b7c087411d82ea188c138811c8e331bd44e243f781622772138c3f704e2133c04a802916ad0fde04a80290af20fdc71d84e38052256c5a643f780ea0fec770803f1bde0ef4740851d142e1ec2138c6f50af2174c04a84ed00520fdc27182710866))))) (q (q (q (ReplayFast.packedGroup 6 0x27f420583bf084a141429085150c4a0ea4812895f200e37a431b851f004a3b5a090c4ed000a0844125821305423ad46ae812117150a860298732842707ec3994211813607520ebc27503660c2a0eac00317bd045e0018bdb15ce3dac1e984311d022f22046c403138900267a1891b0b3100160028d4901420014119808d001200141fc84cf0ca2075c2da8fa5081613747f58d8e811b0014119800907f2001415984cf13fa075c2da8fa508160f44297808d161626945b0408d822e01dc40683bd0092023431a41179d6a3322046c07708fa05044068bbd212100260508009000a08cc159800503ae16d41fe8117081613740468a8503f6106406e81d516b23ad46c141d590fa0b1c5b040dd950a0ff42da81d4811b19440148d868013028400282b3199a023411981b903ae014c64b8acb0012361a046c005046600140eb81fb03ae0ff42da840b09ba361c328808d165a2c2c01a8574811b01340168da31b56325c00786f90dfa363c4698f4b1b5e0d7438a84831abe0f546a3808d00d2037441041fb950a011c21281fb077d075e0018d9881bb057413380a703e6075a002c0dd07fa00141598211007a12e47b980a10bfa038c10982a50542148417f80f114aa27f41788a8885ff057c071842f1a76242c71589cf18dd0a8600280dd0422084c0af80a101c63dcc1fe82a1207a353427884c71e420fa40bc8499093a240a158c2f510190a9605080e31ee612e415984cf054214840e48d3b01c610641598e2b10fa34c4544859e83933dcc21284b9007a0ff47a1805d13fa2c843638327039201ca150cf73083202842cc82a509da0a82152ccfd205234ba150ce2b08e60bfc67d42138142038c7b98419056629ac1098c530996269437f8cad0e8e433c40a8d4d1d9a32aa109c0a114d6038c7b98419097217f415983fd099e1094655880b09da21f41f48cad08da12047a98dc9048a3292108c079014a001406e8211042616d41fe831f081613745848103067e132a109ccaf042616d41508afb134a3e9458a42a1842616d475a8fa5198d084e086807902aa084c0dc804905422c4c1aa8afa85430ac4661421385422c4c57d84ed0426107c08184cb113a2c5437f84f90e8e3b3458e42a1805a3ad403e86ff0e8e315c6618cc7083e433c7668cd08423133c15980dd000a084415089cb02be0ff42da82a5063e08d40408e570df22d243de8a8516aa07560ea840a863f1edc16342a588e6011c1de8419046a36f20ead0cf03a90a861528d3b09da11cc1638b2305422a12152c047054a16d41fe83bf077a102c42e84dd03f60b1c593902916910b1e083802d1c4a1c6a152c04709da38ac2398029020e0efc1de885d083207ec5928dbc854309147ee4211856603740028caf054a330c22385b5008e0ff41df83bd08161064212887d198e433c0ea89fb141a372440590250d6d07562128447008e27f428a880b204a1674150829d164200940ea851f01b20e143378210854b330c2da804707fa0efc1de840b0832109443e81fb0572433c5958e031c2a27a42a3850b0d6e166c26182a5074a334215ccb1507a632ea0fdc5fd07fa16d420582b313fa3854405850b0b2e0f4426283ca81bb00140fd80dd1ee61064001848d020600cc26586fd0e2a3a440508cb083f703747b984190006133c66780a11a7e13b423989d0823f36147158d7281bb000c06e811f01ee0b1c18f82b905fa057c180877703f62c3218fc003196231dc59e815f0602212215cc2c705720fec00182fd02be0c043bb8b2f048a17fc27882b516e10c061ea869119310b1e00184e7134a3fac62d42b9800634746498ccb16c609140af8eb908ae17fa08fc4cf01bb01e400180dd021a03dc0aa811f198a2d6c646815f10920f54348411f800613b408f8029113a0ae41098c5b0dfe011420f874709f20b1a06ec0030602362478484ed00f21be437f8dad0e8e0bf4014905b1e1603e4053841901b90c0600182b90dfe1d1c37384ed05fa274c78542fd8006333a163cecd19a901160018b631b0a332c083802189da00a2002c045000a0b1c1fe82b300ee12e47b980a100420bf42908d3b152203c217ec4b91ee617f405083fd056601dc543847d07d210842a3880b143a0bd2010c0a1004206e41aa8c74858f001400180a11a95058e0d982748043122c5434005808a001401082b302c60bf418f8103058e16d459c42c787fa132c37f872d0dfa1c5438086ed0066012442d83bd081614a4290841909ba030c0c680a7001a05741808a15058d0c7e17e82b300920ff403b8b05141211f41f4854701e20ef217ec04903720d5411a80810dfe15643a38b07077a433c20c8ecd161d058e159804900f2041c0b184cb0e021bf437f86ed0e2a1cb442d83bd0a52148420c8681014e003405283fd0b6a102c26e818d02ba0bf4180c4a30ce50bf62e882c7a07e08d422241638372012415882b318ea00b402485b51912058c03b83fd08fa0fa42a383fd077a3e9452e80f08563041c02683551b463b0c37f8c8f0e8e0ef486784191d9a326a010c00301ee047c0108b0d16b626940fdcb6310b63e940fac5170b462ed2010c11f0092000c026802d091a132c4d286fd07a60d7438a83bd1b2236246bc806908320fec7d2802103e6031416389791a95047e0dc800309160d544118f5d16190016022811f000a) (q (ReplayFast.packedGroup 6 0x40cc09e88990ba22e846f785fd01de10ba223cd6507a62d520dbc3fd008601d40818def077a17f420c8ba1085e14ac207840d07d20f2c2c3840b09ba360426c822f1aba40cc6634127800a009412e82f70a5a0f0c4a440ef882239844de8127070e05f417981b701dd0f0e02181031bde0ef42fe842f081a353c0258e9a84bb025400280251ee612e42fe842f081a3d0c12e835586aa35ba12ec10309ce059c1fa852d024202f639a8bc0804b009408683fd017a0f0c22280750206001414183d702f2111c8528cc914e20972223c10316c2135458c40bd87fa009408683c3017a111623b84f3087f1b2c42f842780823e92101c085117502f6002828307ae05e408180bd0cf60dea05ec1790206080c0bc81030506109c663804d02060a0c0b383f505fe1f6405e8f93001d109e03a8b151416097612e82b087af01d41fe847d21460fa412e85471e2a03c4307860911890dee1418151010a0bfc1bd88a48787009419ec00505ef0a0c0524025812a0ff408180050506009423b84f30d9612e47b98427084240f47d286150082205405b83a6804b0cf40818005004a0bdc1e18bdd05e233321e1c1031ae2135465f42f79ee612e41fe810300ee11f41f484c705ee015c74d83a99c9e2f62012cf73083212e47a18599004a381405c817915361f5a19ec095207a0ff4081800505060cf423b84f31f4a1b2c02080b709723dcc01e83c3084220541d3c3610d0e372412f8613073720d4231883886c313cc23b843f053502de7d284f3207a3dd405b858b1e42386c14d8dc10afa1f9c3e8839a867f059c219894a867b040c19e8005067e05e41b0867b1dba1c1c37d871d124a2e347528bd686c340f47b984b907fa00f41e18e990a2e0a0c1d48167074e0d8417b87b887532f0c6ba85ab17690e9e74c803d09ce059c1b082f7098e385c12f85a10bba20344a642f78842106429082f70b9a176407843619032114440f433f9ee6108420c84b9207a0ff4081807708fa0fa42a484c705ee015c1aa8229067d0d564ce8bd6867f059c7478db10e162f84396902e867b0ff40028f751e8601744fe852f028612e47b9803d0b32106470280f100e600946a087d7039a00ec12087da85ef0bdc019827f154a2a9c6e442f7944a289c6e442c7928e2c3a150cb4f1e262cb2117c393204107f61ce86411f5d02de7ba85870bcd02d6641873516ed00961fe807708fa0fa41418f75004a40f42c381410bce135c1308c250766128c4c140259e8602d41938ec913ed001600280df004a00140fe80b701c63c842a3892d080611dc547822f1e3603c42798f51082e0a8454a85f70da216cc510857d06e21ba2117cf210a8e24b42018477045e205427986ca848f13cc21140b7804a133c00281fd058e0094123810d016e05e417b42ff82ce0ac427f8f85076622b217bc0e3151e09741588b37195a429463942b189ce059c458425d87fa1024158830a816f001416381fd07fa009417b813f01c62a3c7e1825d196602dc5078eb5151902de23e83e90a8e03c405b880a85ef038c1fe847d07d2151c7c9830b05b738546f742c7812a07f2150c1511f263acc257422f9ea204fc78a900309ea3acc7bd8a9483fb07f4002c09b045e00140ea424b915222dc19d88aa845f026c0508025099e0014139810d004a0ff42da903d08163e94117817900760a844fe87d7049620341dd82a5915e339422e88b4854309cc5ce8e9b1b6d08be01285b51f4a00143998063045d09ce081810715b108be1fe807708fa0fa42a485b50496102c4fe880d077a0eec00a804910ba0f3453f8a0480c7427c1fe807708fa0fa42a389fd01e23f041de83bb1f1a012442e402580c6009469d4211873e0c2a031c211012a08440128d4900c62ce475a8d4284330ff40218def13fa0ef442e85fd1c2a3b5c3d6850b026e07c436382da80c7000c6a5821909da018c4dd8c6880c7018c0838b3880c7086407184ed04e63424150822f00c50a8649683fb00862a3c6f789fd077a02cc2fe90cf1f66385476b86691a9a28dc29783cb099a13041eb422f89da08ba139c2731671018e5078a8f00c62ccc588815f024109ce10c84ed151e010c071892d07f62a441178def077a02cc2fe90cf1c2a3b5c6a686690a5e190447784c1079508be5488a8f1a66018c1f88a388433086411742498c5619c2117c22f15fe3ad4639422f8a5a350a10cc247021a038c0018219167a31dc852841f196209d429c82f71a5204f40d98898843327648678d4d0c8213b459c8c75020e429420f8faf195e40cc7c24211804a07f60028bae839307242cc402581420092090ce971db9009604d8025000a2f72012c09b000a2f3c04d800515ca00942768005042216d412581070242043415081fd009209248678e0d077a2f840f1801b022a27a447341fd800a08442768025020e048408682a1066201348678b7b17c2003c248841f0c8201dc13a8ecd0a721e2c3c381b1045e123c376835d0e2a08642ab8f35018a09cc0fe42a18966056c44e90cf0cde228c109c6490c82250a090c025000a0844125873301bb07ec02980dc804b0014108802502422b8c56c8213137d048600285e4804b0014108824b02422b8c10987831ec6009456f421382ce13b41fe87790b963b645704121800a08441258121004b084c39984470492011c2da83fd150a) (ReplayFast.packedGroup 6 0x41c4dd81e18192003a0dbc107019226ec2678954824f26ec0a58095007e021c110810b001d047603a84cf0431042e29e8269172a388c5a586ed02ce0fd43d740c9809a0322036d0cf166100ee0028283014a049c2458025000a0a0c01d806d1ee61064276810b199a11cc43b410b9ee6106412081b71b7901b67b98425085a02c409c8eef00da042c74f90cf06e2182c30182f5023a2b4a01dc0251ee61064093800504ba078401d8b8f178e057c23983f11bbe1eec5ec9031219e2f9201dc4ed0076433c15c815f03b23c2c5e58d2b0f0500ee276803b040a3c2c3c18daf0f7a3b745e14205970e377c5c541e1800a0094093825d1ee6109421684b909da0ff42cc805d13fa1484102837105622e3c5178dc904d214941c8839d03c22f92158c0050562433c15c815f03b22f8215cc94717250ac6012800504520a7a12ecf73084a10b4141807702723bbc0e4806d13b63a7c18d8a271ca628c20ecd0850f0a40c2093c005050602940128005099e0974093825d000a00940ec84cf0562090415c90cf1986219c15d84f11ad90aee120815f1e7a219c37f8d6d0e5a1d7a15cc24119863cf44338b990df10ac62678b891782057c6e5870b0f2636cc5e690cf17aa0e742d58e2e84bb001401281d9099e0ac45e88ab9044e0972158cf73097217f42cc802500ba08141b88f43000a0764267804705062f3c120829f219e10e412e82e70bb229b47088ac102ee0ed4334815f057509767a1829f08723dcc25c85fd0b320174102837100c20ff44fe8425099e072428a880b18f20be434383230c720ac4069836704b90ac61688a5301f2330c0af880508c617fa14fcf73097217f42cc805d040a0dc47a181431c0a072475681cd839a09763ed8469107107862d986251be107667b98425097217f4267828300ee04e477781c900da276c74f831b1546394c55d406d80ee04e477781c91ee612e42fe80b102160dc4212804707fa10ec03684c71c2a173c79d850b153201ac4628409071901b609c8eef00da1b941f185a0836b1cf432481e10dbd04966e5870b0e5a20743fc40e5826e02c41ac834b01b604947d4406d816201dc023842905a2186429081b500da0762064c1f90de63cd205ad0150f0a160a025c47701c900960028025016a012c05b8095021a097406486511616322c64184ed07e22aac62c87310f2a31b438590330e5a3f4a064c25d11c6433c064425d808601d41fe8def077a433c2fe842f081e103429883cb19ca164c46284db09ba057464b80c9020e06340f9c7291b5e09a43c040c9858e2c1205bc3fd0889012e05a8025012a012c6488eb51615012e05b80b5000a009404a804b136a03240f983d318fd07ce1e9846718f903265828b071bbe2c0a025c0b7016a00140128095021a010c03a83fd1bde0ef42fe8ba1085e3854207840d07d20f2c6a785870b2a012c20584dd0192041c0f9817918aa09a445341f3820e10648198eb51b0208bc6ae40c9960a119c58340b7816a00140128095021a0a0c1eb8179008601d41fe80b70c0e0c2c064810707a6296463f880d0561032674c8a09160e2c0c40684e702ce10cc4a940b7808601d41fe89fd077a40f405b84f116120ff40838a610cf6203445840b7992a29a458784e702ce203408388b0816b00940028283016e2df405a80a514ca12e47b98ba1022a1ec47a18e4f190502d601280b7016a001414180a504d2299453384b91ee617f4210903d1d3e327c62c839d09e2149205bc0b5004a001414180b7014a12e47b985fd219e10bc2068f430192267463e83eb190d03265c0894716f102de05a8005050602941fe847709e61b2c14184b91ee617f4210903d1f4a18540208815074e3e942d184b90a2e02dc07c8ead03e6155205ac025192e00940028283019202d4052423387a62c1a0fec9b518fe2c0c0838e9a816b12e47b985fd085e10347a180b48193001406482f6839f01dc7b240c9804a001406480b5816a26745bd40b598fe0fd405a40c9a07a3dcc21084b90bfa00f41fe82830b3227f47a1805d1422050c21e8e0500e6138c0b481cf039a061406484d7184a20ca077c55901010096081802501de07f412e82b909da107c04a830b046601d42018def0bfa10bc207840d0a620f2c6a785930096136c0ae829f03190ae60fe80251b0d09760fe80ef004a040c002828304ba029425c8f730bfa433c217840d1e860ae43a48d7f1c9e2f9215cc72b0e521bec6d784cb0f2a2f1a12ec283014a2ae425c8f73174204543d88f43024d07f607780250206001412e8095021a0ae4276841f09b208bc867830b03fa0b6a188c89f1136114445083111bd2225c149888e85b72e8416d8d632066334215cc949008601d420181031bde0ef486785fd085e103c20685310796353c67285930096231426d84dd02ba06343948daf0fdd09760778025000a0a0c05284b91ee617f42e88ba1219e10bc2ef8411081a3d0c15c84ed020613644a3825d17962e4c09089c31ca50ae6081822904d20ae47a7874f1f990ae66b6899d17a909767a581b787aa1cd2077c02501de06dc19e8d8f0a5a0f0c6dc8b58836f001401280ef012a12e47b985fd085e10347a181270a5a2f647278d70824f2f447278d6881df0094081800504ba043417b80750086049c0db8607088e13b420f84d9045e357415c804300ea))) (q (ReplayFast.packedGroup 6 0x324c12080ee8167227c059829303ce223a059c8930516227a013c4cf004d025e001810f020e2dc2013c02702a2006c0028283012e0fec23b84f314de221432f827d081a01bc0594097812e009c0a88095021a000c00d80f701b305e4068888c812f009c04a810d0006006c07b8f93000a06f4087839d09e20364279809711b103660de802702a2001414180d902d226dc7fd8673069600644c540d9800a000c00d80271f26025407b81bd021e0e7408680d8821f34940648b7081b30a0c13d8269119d02ce23b84f307f609f41b08e6700f5009e267802680b32f6c273894f09fe10245f385ab12a1009e00d80031932009c00d80050506000c02c8be319a600cc05940598006006c013810300b20e4400280d901c2249438086fd0dfe1bb438a872d03163d3c0af820e804f016400d80050506000c23e8141037a05a41899067012e009c0818c98812f06f40a0847d213e01dc1fd84f304ea29bc44286cb04fa19941a7840d140e04ac28689c8804f05a40a0847d09160cc434989b7025219cc190834b069e0d241da830f004e184c46488a5119623342f181650c99016600d80050506000c02c8be3193a00cc04b8cd301673a346be80d50149025e64e8103037a02cc1ce8d9e80b3006c0018059021e3264002839d00360a0c0018103028a029404b8241099600cc38086f90dfa1bb46d78715041e057c180817f1d2202441ec841905163dba107c0330482000c66a865f082e1064061800d1da1025e00d80050506000c5198be701aa09a407a8096828b000c00d800505060344052811b0482269472b8e751ae5046e0018103172213545ed410f8036000c64c805900360014001810301c2132c37f872d0316057c66740e18006040c5c8815f03161cac394871d1b5e1e9446d40d981a2062c39587290df624945c887bd17b503460af81671995016600d8005000601dc84f847d0282326408180d1073a06f45f38ad7134a132c0198d970dfa0fec279888504ea29bc38a827d083217e4314840d0bc201dc14180a5018600f425c8059014e3cea068c01b000a040c059c1410506225c052900500e209c4087857306321024059408d89da040c20f822e80db062c08d872a80773cf438086f90dda264c768401b800a0a0c01d806d040a006a012c26508b1006e06c810700ca01b401d8025000a0a0c0708c25003601d40468249125a19bc0a2820f09e2275446c80d11abe190465a8a9f153a057c4a7857d0b1d083e612810700ca358c06884ed1b1503464ea88d91a1221cc22a80d112610516002802500760364141806d00ca038400d824900ea19bc01f84b307fa10241858419085a1094595824b09ba041c4a18d9b045e362a070c24701490366036803b07fa00940028283003601d4102809304ba3094337809501c2084c49880851bde0c2c7068c3119ca0364462820f0289084e1fe809300ea0974337803f09661024185842d084a084c595824b83fe182c261824b0c0e202a109c66f16de250c109823f0da909762d984f9055d092e26184c50b260f2a124c075029a1b72109cb6f04262d72123c03f00ea16cc27c82af029a0b1421141d38b0e110200dc06d007600940028283014a091c14184cf219e30941d981d3219e386c00d84c6848f0a0c26790cf184a0ecc10c81c90149086603b81590ff5081686783b283a70564085c28309ae1fda00dc28309ae0984085801b1311042e228845d08d226144c18fd5117d038627884ed16b902ce49a8463126101b6059806d02161a8a059c005004a00ec03680b3099e042c6ae839300ea041c03283fd150a37bc05e8249040a05e460280e1010a30c406c81d3049608fc54d41d3820e19ec45240e182f200fc032808703a603841e6801f00be19ec06d8da711fd081601f8137058a014a091c8ff10ca2232085ceb500d902ce0368065067901b601d8025000a01b40598095017a048c6ae8b61165208fc0854123804a01b405980bd012a00ec002870d1bbe2d041038b4e817b2a146f784b5023902ce00282f7000a00ec0368025099e12e410c80b3017a35c40918d82817b357428b80bd09da07a43888b9e817b344c5ca8d6481670014012803b04323dcc74c84cf050601b413285c50166357c1028393048e35a2059c005050600ec03685c504ca009410c8f731d32133c20c80b30726091c10383f50179091e19f843310de2612059c1670166377c43e8bb681672ee46a982df1a0901b603680b300da00ec012800516ce133c10c892f040a048c6b8421989ae0a7a102cddf0efe03bc5e341239bbe0ea2036c025007600141028095024601b43864123804a00ec1028095000a048c036c4ed1ebe01b46ae4123899e2d545098b4300a6048c5894205807600940028283040a02920e4d0a10391081626784d7053e08140368354840b08146b2899d179908161fa8735179d06de0af879e824f02042ac8d5c80db09a40b383f508de02446f9870680770014012803b137601b408381e080db00ec03680b3812a2d9a036c03b004a052c04a8005137600fc1628127048e021c110853d04d22d5c276894700da2e5471187450e8e2d341fe8a850166106421689fd219e3c2c74f8b1c824f00ec012814b007e025416289bb000a04740938205020e06dc0648d111bbe346a102cb6105422d3c0b383d91f763e5c3ca4127824e) (q (ReplayFast.packedGroup 6 0x9c00d8005000600a402c83fb090601ac04b80b1015e089c0598d8d1abe13b404087010dfe1dac3968fef0ff2367c0ae84f90f8d02ce00180af044e00e404087010dfe123c376872d0e8e02cc1c980db02ba063c72b84ed0aa235aa06dc9331fb102ce1fd80770006356c27684b9092609d428b85a3042d02be5f18bd3177e13b4324823f015e3f7c24b40af87261e2c3c6876b08560d1c68787f8812f025c11380af1b1a32746af84ed11e102be0ad84b301021c0437f876b0e5a02bc1c980b309da32340818891112e062c25c82a902ba3bc44d440b387263ed43fc8c8d02ba192480f821e815f356c63d84ed07d6040c4a1889c812f2f8c5e98bbf011a2dfa035c05907f6009c3da8005004e000c00d802900b201ac113807704ea13cc24183fb012e327456a8d5f020600cc1c980830dfe1cb40c5815d0536134c31784b91ee614343d840978006009c00d800500520164035822700ee09d429c80810e02123c25c85171c123e92035c3fb00ee09d43da8a3316fe040c03584f117ce035407a84c680d72f8c5df823f09e60a0c2f64059804e006c002800300b201ac1138097015e36340778d94815f000c09480810dfe1cb43a387f902ce36147ef9082812f000c0938d5a80d72f8c0358bd280b300a4013803b007202c409d86db12e202bc06d89ef01e6383c0e380728077006c00280030076139c5ed80d51c9e35ca01dc027003600140018059044e00ec04081030dfe31ec649872d206d0166013801b000a000c5df8bdb133203545e44029804e006c002800301f200a42768059012e02cc5f188511abd02ce05884ed01f202cc11385ff02ba03944d440b389da2efc7ef822e812f009c00d80050006025c0358be2812f13b40138005044e020407786ff1aba1cb41c9819280d72efc1038bda80b313b424580270036001414182710d36056c0388168805303e4013801b000a000c014810900b22f4c0b18d5b0726020437f872d0326062c26e812902ba0fec3e3405988fa04ec75589711cb21db45374029804e006c0028283000609c434d8029157a058c6ad815b0726059413284b91ee601c40b48521022a1ec47cc84dd06dd00a60028283004e1a6c00d827100ee000c01482751f4a14e42d1826100b2089c0e88d9880b3000c5f18bbf072608fc13489668053001414180270d3603e400d87670052016426e84e71aba0e4c06a8f7320f63e641b74059804e006c00282270077000c2ff808102ce1bfc6498d5d0e5a3ed2014c00317c62efc5ed839302ce0162013c01b000a0a0c0018027021e01ac01489bb0296025413d817f007613b40bb815f037a05e42be80b3020e2db40ec8269054e025a059c283113a02cc27c8dea837b0a0c13d826911f505de0018b1b020e05da01dc00316b6041c01d417f803600141418029021e00fc0a5808704f6088404a89bb00d6009c00180f91a123b1c7d18315007613b40bb815f1a3223ec20488f90512241a0bbcb1b019232a201dcb5b0192345a014c06b021e009c00d80050506000c0bb80a5007613b40bf81bd03ae00a20f2c4ed00520fd443e84491ffd047e73a811e83af089c239845f1b7906f600181bd1c9e33020bfc003000a006c013806b00762e442398be303ae05fc5e441d7803600140878177050602940dec0391eea01744a28072835b2f4c0b18cc510ce35aa0bfc3f100ae37da0bbc01b004e01ac001810f000a0a0c0528177035a039403880f90506000c0bf815f19a62e4412080810dfe1cb40c9839104f605a20bfc18d120623e439584090df6241c1478289052602042928b9082ef043c0028283014a042400d802700d6000c1ba8177070205fc0d6c4ed007736345e98163007633120bfc07102d203960698f7280d7043c013801b000a0a0c001807701620c9409c806b137600fc04a808704f603940d680db059e0d8c1a889db1f5204a43ad81e504d20c3419b817f12b906b6087806b064a01dc00d81ad04ea17a42a541ad800a0a0c035810f027226ec04a8ec7062a00fc04380e5003609ec0138003025205a20bfc50508121b8a0b4c573081224c448e8287121d01ae087806b0c3204e4002828304be184c00d8005050609ec134891280d7001414180a5021e0c9403b801b097201ac72e827480d7043c00d80051cea3dcc25c803902723bbc19280b100ee000c0358f3b073e28d47278ab082cb245c4898071050e2422087c01b00063264013810f027a006c001816507f605a40ba8f9b199d05d65758b5a82d301d428341658006006c081813d000a05e40688129012a04344588409116622340c680850e5222946d78291050a1e042928b1a827b006c0018c990036055400282830206029409e814509723dcc2fe842f081a226c225889d08120c420a2c3fb050602946e084b91ee617f408a87fd085e103426d84d309f205d4347413d800a0a0c00d800302aa040c052817901a204a44468903024201ac0388271080e10240a283cd035a15ca087c027003601dc08781d70279058e6c6824117a504f600d8027021e001414180a500ee058c7b9410f80360014001810f027a025407b810d050609ec13488928167227444b84090165043e001801b004e001408781030506029473a814500ae3a6c7278bda828b000c6b9852d1ad504ae0b490668253139c2768d84821f000c6468c9d16fe) (ReplayFast.packedGroup 6 0x3a040f18015079e0c9c4fe8077088215142a1909305e60b841768695087a05f42e4840d068a04b41b883bb02b60d341ab855b0dc600a2072c003022e2f4a058c3530036009c00180f701620392076c2eb05ce05f481640e581b6015c0018e9b0c2d036e0018d788163001400d80271c76073c2a283f913fa000c07b810d01623a040a18f05077a3f2c1dd80150b860eb475f8563079e059c21b88a51436424a058c0030bca2b9a013c005003601dc00180270162395413a80a101b6001400d80e5000635e47278d4a81cb15443d940db8a7228d45198ba5176613247898bc88163009c002801b0006395425c8f731cea1474291841903aa036c05880e507e2015c0748ac7158a361468e839f006a0c9403e83a31aba1c040ae82430dda40fc6de831b07b23e1a074c00310fa3622072cd7310fa35aa06dcf730832006c73a80051caa000c06d4027800a01dc01384b904ea156c7d24027800a006c00180271caa3dcc73a84cf0832036e6c880b58006059c05a8edd193216e438540b580063214076827e804f075400dc077000a15042d783fd07d2121423e80270662006c021857101220ef404bcf550d1a10ba048c54100ee0ff41f484871d1216bc0588137133e02d200dc0050a8201dc1fe83e9090a121c2368e89012213b400d809701ca3d2c06d8093046607f206dc54100ee0ff41f4847d090a121c74480db0126296c4eb40e5800a3a242a0807707fa0fa42368487090a11f4048801b012e16bc4f28a291fb6036e2d785410ade0eec0498f54812f001475a80010a5a024c56c401b9d123dcc00d8419145621f45614091800a150403b83fd07d211f4242848708da3a240368d81000a139c0b3809101261ca47658eb5160900060b384ed10fa1564048807d0e5200042218db481230fd42d78daf0ef2024425f82670cea0d0a013c0050a8201dc1fe83e9090e3a242d780270162025c37a803f026e267c2b880b59f520e2c7424097804e00142a0807707fa0fa424284870126006c77781391541024e2a083fd0b5e279476a808f814a021e14182b280db150403b83fd07d211f455a801a804f00142a083fd0b5e2794744806d004e010c6e38d5d0a5a295c82c406d800a150403b83fd07d211f401380431b8e3562013c06d05ee009a036c0050a8201dc1fe83e908fa1214002806b89723dcc291842e804f0014013803b013634a201dc2591345009e01380051d1200ec0358d5d1d6a14b4580406b89da00142a0807707fa0fa4242846d0b5e2794744806b05663f6c6ea86630ade08845d68c730c76277a035c0050a8201dc1fe83e9090a16bc4f282b31fb6198c75a8b388077009c002854100ee0ff41f4847d1d1200ec6ae8eb5168500ee002854100ee0ff41f4847d090a16bc4f28e8905663f6c6ea866304422cd45d58d3918e201346d840298a0a102a013c0050566006e2a083fd0b5e279482040058006001400d80270052024c043808f01b60e4c04b803b00d613b403689c119a501b62768003047e02d40728b1a80d712cc1c9800316b633146c68ea9020e01b201dc393000601ac09480ef016602d401d8cca815f0e4c0018cc51d5204946b540878052009c0478137010e0fec1fb40878052023c01f8137010e025c00280af0726024c00d8003025202cc074846d01e62db401d8d9481e7000c10381dd16c63fb43c6408f812e02bc049802900360014001808f191a327458684ed047e03967be81b50e55023e00d80031b3202bc002801b0126025c00180290506023455e808f129102ce0018b5b00763612057c0270036036a049c029004e02bc1fd809301650386141827b07262c6c13488428167001400d80270052025c05980af01ca0e4c00180f701e603846698817193903860028283004e00a403a80af0036025c05980e50726000c07b810d01c208fc07980f902ba0a6c04288bf07661b3c7d240f983e6062a070ca6f01c21b72079c00316da2c6c0af806c81cb0fec0018b47197242940498c7a815f02cc04b8029004e006c0028283000605e406880af072603940a680ef020e048a077c003163606dc5b140e5800a006c01380b300d6000c0688179012e00a407b810d06f62232059c097005201d4013801b000a000c09f80b314de1b743e080f7021a036c1c980e1912e1b647d240db80063582059c0970052009c00d80050506000c0e580f7021a02bc1c9813f112e0ecc377886f09fe27dc685889d11361b5c22688a0815f000c04b801b0052009c0028283168e0f4c0378d56812f0254014c005050600a4052403b820e139c0b38fb91d2a0642014c0270036001400180290076025c11380af0166363466984ed02be27cc395858281670014001801b004e00a401d8097044e02bc1c9813d00720a0c04087010dfe164439680b309da33140d6815f00ba062c43181888167000c2c18cc5111207a2057cd5b197211cc7ef8dbc812f000c5f18bd317222efc27680b48077133c01d8029004e006c00282830006054c4428419012e02bc1c980b301b63274669810302be2234510889681b7001400d8027005200ec04b822702a629bc31d80810e02123c25c8517206a3e92059c15305061a6c08540af98f632e46af8103124a00cc37e87151d21025e0018bbf16fe0e4c070403b899e00ea035c0031abe334c0db8d9480b3000c08d8b7e8053)))) (q (q (ReplayFast.packedGroup 6 0x263402c80750dea026c49684c30cda0d0c50f8f270ade42cc7974059800a02c400080590036000c037847f0902024a037c4f91362011c1df8f1f008e13e4279854107fa16bc4f2851d014a0a0c1de82b3073e187c2d8868702b201bc40488031c8a1fec1bc85ac816301640028001003602c4070c21b01b70ff42a0807507d216bc4f284cf0f5a00fc06d86071df2409410840db8a820ff42d784cf0a0a263403a83e901362a14030842509124094327834304f21a741c786e2816b0ff42a0807507d200fc24c83bc8163001410d8059014a000402380050a820ff42d789e505060acc26783bf077a141428e839f204a193c1a1829d1e4d01be1bf83b11dea0c1c5294059812a0014000802100b212e47b9898d01421474867842501b601bc05a80b081b714742a083fd0b5e279435386871daa0ba429b40b1843616bc7a18061098a02c406cc201068502d62a083fd0b5e279417386791d7d02c62d785410986375c8598342811f20a4430828f106501be2d78f430142179c26082051f0a086473e4059804200141fe85af0a82000402c808f097239547b980a10436109401486a70d86096c7934059804200142a083fd0b5e279400080a104aa12e47b9821b084a00a4353902519fe3b52010c4cf0003006c0028003000201640588021059a326400181751f3603e458d40218036000402c80b100ea0014021809b00de008430380ee81672cf45a3822501c10086010805902a2006c00080b1000603dc086817901360bfc5b18ccb1926357440b8d448163025402cc021003600140aa80b30162006c00080210166000c07b810d000a05540a9866702f2034405285bb1fc615dc7f283df07c615142a180b501b601640c38120816b0a0c1598e81056a1ec415240b3800a006c010815502a6199c000803d097239547b980d50832108424e805907f6028470c8fa51e360d8402085691d7e1f0c3ab8689003a01ae075836b150628dc32940598006016405a8ccb19260bc46b94021800200140018021008626ac84d806b012a043407b80b280d7001401080750002006c001806b021a03dc06c842701df0fec23b84f31e361ab41f4406b812a0086000801b000603bc03580f70226046c646802118b5046e001800100d603dc00d810d000a03bc05285bb01b20fec089811b1f360bf208dc003198a0c7c5ad406b8036000400180ef000a1ecc03584b91caa3dcc299840d0226046c70c80a11f6604946468c5b1c563212092c103024a2284228889a824b05146a540ef8006000409280f7021a001400d80a50faa0a0c15980d907f611dc53783e90cce03ba092c005000212e472a8f7301aa14cc08d812394de159c7d2411b8832000400d800302f2034402c8e99120a02d448083c71ae5044e0018b9116fe3e6c5e94001800a00040898117808615041fe807507d216bc23b810b0779044e0218095021a15c42a083fd00ea0fa42d7811306e626c428983c9022e042c282844e822f010c2a083fd00ea0fa41de84990435044e2a083fd00ea0fa42d7903d0f45042e207809680af15041fe807507d216bc24f80851e4d0006002801b00ae0554000810b021a38644d88117014a26c408941178b5e150404b840d067214c2089c283056615041fe85af13ca11844f183ba821716bc2a087b300d612e47b9840d0a621a0c18b81098ffe11444024001803605e402b8155000a0ff42a08109021a19ec3f8888d07d2040c083827308da2c140008b0682130ff42d785410f6601ac050803d097239547b985d70d4e3cb410d840f1a4e40041f48f2704b60cbc00e80eb06d9037e1998d62811f141410d4057800a015c05880050036015c81e810d02f2037c05289b10212023c00b810a821f1a9c7968f2482170ef4250821a82130a0c159854107fa16bc4f28f270ade147429183850f920fa46808183074a3a8a06fc005126e0292047c3fd0a82126c10d4057800a15041fe85af13ca028401e84b91caa3dcc28e8523207a086c7d28421094626c424c84a107d23c9c00e825b01d6009c2f080290d4e3cb474c863310ea0db451b87d480533dcc05082091e85009e15f82c105ba0b9c568836c8037001400d80270086371c01487a1026e26ac04a81db0006015c015c0df011e03e40018b511bbe2d8a014c005004e010c6e3801b000600ac014810d01ee026c059c2cd01f209ec59e8b47044a09a41018892811f000c6ad8393016500ae00280270086371c00d800308fa04fc14080291cfe0b64086806f01f22c345a38845165d00a604a8027803601dc0028003004e00a4015804707f609d47708543011e181c2a18047077a2b3c1cf408f950a27f4047839e8057006c013802b000603cc07cc3d31af103ce0018b688057006c013802901e6075400180f7000a38641fd80031d0210d45668e810862000c0f189d700560eec20c8d8909da01f437e86ff0ef61cb43a3846b0326125c3588d9c81e700a401380b1000903be1fd84f30d963c1471d84171e020eb42b28f9f08b102c67d285bb014900a6001801b004e001405880e50052015c08980ef1bbe1c32077c3f5121a2d4202bc04707f22a144fe8e81077e10940a184708053006c013800301ee00a406d80571d36116a014c01b01620014740814307f227f474081e3002a0f3c01483e3090a3b044c883bb05e62e8429a402987f2) (q (ReplayFast.packedGroup 6 0x13ec365809f006601f438086f9091e1bb46d780b3000a381c31d8055105502ce376848f1a9a370c13490090a2e216c59840b180da00043b88b7b00da02c40008e3508ee028c03082791f4a010420184fb0d9604145d7822904d20784024885b077a148440a842112ee098441740b1932e0002025c4fb080601dc0978171216e120c79c892d0d9a19f4099804b0032078a057c41f21163772049c64109d6263a036c06d1b1e024c03688dd012601340368bdd005a02bc5648d871d4218b46668c9700a609da057c00107fa27f428084cf0162325c0cf8ccc812701b4000809f16cd01b6045806d01260d546a14093815e0fd439a806d01161fa405a404b87fa1404025406d8002022c04f80af00da350c1208c6b01262d7c6a887010dfe364c247874709d619047148dfd0a2e0f6475e83ba812710040008d4313fa02cc026802d1aa21bf46c08ac306ba1c5428084cf0162323c6638105015601a4061845d1cbe115c04940b3813e2d7a036c0af07ea1cd405b84df08de02cc20089fd015e022c1598d4d017201340168ea10c8a18b46948caf18ea01dc1928047150a10942168d2d077e01b40f840b98166022c6a68001056602dc04f80af0c462a1420c89b90f061e343de870316223c740298b22816f0fd404580af0e6a000405a840113fa34ec28084cf01623cc205ac001013e2ce2059cc6b000102be5eb80af08de0fd40458001013e2b940268df7175d02be5eb808b0002027c05787328163426402540af8002027c5728bcf07fa27f402683f500021404267903d13fe01040258baf16f62f845c6802f020a139467c816b08ea1c24385835d0f2601a425e8ea708a2024e81e83fd0092216c0738521077a21ec078408b81460002037cedf0f05012e03b8f17006300842a380f080571bdc0ca804a8013190432d4005848211dc39a82690fa63b4418d800b1402022c58b815d0e4213f45a28b6b029216ac815819c8003000c0008cf3001200040028031005629dc031402b800a02940188e3d0012003c00082830566001458f8b9719da15041fe85af13ca3f840d8901b0dfa204c38a82671336166c0158c6102620ff4297840b204a34b2015d081055600ac67740638a820ff403a83e9008616bc4f28def077a102c43f8fdb01b6042a018c031000a00040988b1e806301bc6f7851701360014004800100c6276405e90cf163e003c6788ce11e5200c4753873880c701bc04d804307fa27f4002800900022c7c6788ced14ee3384026846719de433c4b680e719ea043403181e30b561612037c00500120004037869901262c7c5cb800f19423382049c3fd050616d40fd840b163e2e5c6768c6109ba00b403f841f21021bfc6778747219e3ca424b406f800a0024000804910b60ef458f8b9719e233b428b8419005a08d403f853d0e02123c2ab8f29219e1f146774063808237bc18585fd008601d41fe842f03c6103c0e983ca800b02840048001000a025472a8063172e003c670863d19d5018e10d8e550b5e15040508f7307fa1ecc7a184250052433c26084c50e1e39f44cd838f1c963ab46188e4519e9001604a80a10002018c2cc8005172d018e0508009000233c45cb8ce119da29dc11a800500c6000411380411ee6106401e83fd001236a47a1858d03c6014c0e48ca308e63d4c13480ca80c73dcc20c803d1e86078c0298ca308e6179c26e8f5280573a2465140098056002405b84cf0002018c032810d001204c41fe89fd14ee01ba031c0090002018a037c3fd008601d46f783bd207a339421080f1101a2314036c50f1171018e04a8b1e80b302d410d4009801200ae000800319e5002600480a5001201140158009000201b401683fd0b6a018c2a0824d126e0084677800f19ce328c121805880c70004004806d00c6328c2678cef033e3182031c00105060acc004802b00da04c41fe80210a8e0d4c03b806313fa318467380f111a60ef4024800e80db000458f40598f7a3932022cfa5003716d40524009800200ac02283fd09723dcc26780a10a2e17f481e84211f66006c23b84f31e363e9410d85a300823e0402c805d0d0e0024002405d83be21e202cccf7176a319a00dd03d1ee63ecc21083fd0036150472a821b005212642518e9902120fa200dc179207a3dcc7d980a1099e0004651801b1d320164677800119461e3c219895708c60464630405999ba33a462f82271cf1006e81e80a1099e3dcc25c8001194600f42cc805d1e8610c470280b9003601cc11381cc808b00ac245800100ee11f403683fd1ee6028402284f31f4a1b2c0208814808b00842a3807701da03c45398a7b0e3e29d2015c001172d008603b847d07d1006e0008c5d1a9a23a466f400599e233ac4ce8ce08003000c002801b000201640378021008a00ac25983fb199e057c04984ed015e041c09080f904562b3425540af81361bd400180b28127026c37a8003157a2afc69f8d5b095602ba015c00301361bd42e9802a808b01bc052801b00b201bc010800503aa0bf402283fb000616ec18f8b68808b000c06880e5008a3ad458d8b5b13e61e440f2406f812a0084002800100b2006c0018e551ee61064050806f1c32333c0af81d51b1206ec4f984730e5636f481882391a4901be7b9841900060754074811f19950166002821b016200142a083fd0b5e279400084f309f2) (ReplayFast.packedGroup 6 0x45ff41b18002291a0b6c00102d906be0008c2c835b000460b41ab80022bc20cfc00117e906760008bec832300045f7418f80022fa20c5c00117d506260008c3a830f000461b418380022ff20bfc001180d05f60008bfa82ef000451d417580022fe20b7c001180505ae0008c0082d300045264167800230ca0b2c0011839058e0008af282bf000460f415b80022bba0acc00115d905560008c1a82a30004606414d80022dca0a5c00117e105160008bf2827f0004622413d800230ba09dc00118a104e60008c18826f000461a41358002303a099c001182104a60008c12824f000461f41258002311a090c0011895047e0008af48237000462641198002302a089c001184104460008c4e821f0004611410b8002290207cc001149503de0008a3e81e7000452840ef8002290a076c001149103ae0008a4e81d3000451e40e7847a139c47840e5807a0f042f88de500e5037e7f48ea481b7107c4e340d18cee0fcc27488d6818f00047d2848b0bce028405e807101a2031c06d8c3d0866139c16b89ec818f0284068848b00e2102c1ee85e71f4a031c32e84a91d32139c4f6845108a627d47cc88ea81b715e41ce867709d21a7a063c48b018e02f2068cfa50191031e04a80c7123e01b2060c4e7019501c605b80bd0b4603042f3809f1f4a15e406480cb05ae01c2065c001182903260008c4280e3168c2f380c3086601c2061c001187101c627384cf000201c4470810317e101c6138807113660a244b140c1800216a427f8c4c817b000461540b98002309a05bc001188102ce05983e8816b0d941ff40b3875e024c26840b183f20a52055c5d70902024c68f84d08127120468a40918bb6152c298408f8b520e544d6402b808e00ac76a408b89ba1802014c4f30051020e36385db20c214d203dc5690815007e1fd850108ee1b2c7d2804100ee3f3c09a8f171e723e240b785f9084201ec00c801f140e3bb41df406d8002312202ac5a70532181454b404d8b4e22047fe9018807f05844464011844e00b41f9846f1cd23d9c0088e50805710941de40238a8227947ed40058222341a001c6f5007e415c12b80908003022c000802b005a008c00280031c76352c007904f00f9009e2db8503081500060028001000602645ef4023804602640004023800600146cc802b0002009c011808b00aa13ec00280031c1a168c0268047077e145c6e68d4a809b000402a84fb1c1a168c02680050006352c0558c9880ab015400280031a96364412083f512c20a8a02ac00500062cf438f8b628057009c00280f2804f027c000402383aa00160008099000a008c000821b0b5e150428185ee8047001410d8027000a0ff42d785410002140427d85030056008c00e80171c760efc1de80a3013e06bc0d281ab0a3a15b4087820b00aa0f3415981e31c7e1ec417186551cdd00ae28184fb0a020ff42d7854107d218ac0d781a5005601b41fe85af0a82020a015c5af06e615041fe89e50a5e00ac036c3bb077e011c085402b8a4615b471990471cc23afc46f84130ea1009e002821b000a16bc2a0856f1e4e0ff42a68001030213ec2818027002e022c1de809f035e06940d58887005601b4353402b874a353400e83fd00c20f3471f82ef04f215ca013c005000216bc2a0856f0a4e3c9c051825b000a15042d783fd13ca000428084fb0a060fa42b78083035e06940158a85084a1064051846d09ba3c9c11080271daa18c40ff8d8b1ea62f82015c56f0a4e042c1de8015079a050c209843d1d7e0b8c31886371c260db401540838d4e3cb41694009801226c202ac08f00aa2094148882c80db0b5474c88750fd61f8c3f083050fd901560478293051a20da015c1ff01bd002632c83fd0b5e150435f83711336287c4f34005800202640368001000a012c8678bdd001200b46668d9b0056361c23984eb00fa3d2c37f868b192d00ae000806d009613ec0028ccd01463524201840b00822f74004802d0ee2325c08280c9044e09a400780830092216c37c83bd0a4240ec21089771abd0026000809f16ce0016002800100da012c05184fb0806102c2d180090056013405880931aa21c0424780ab00aa19043f2405580aa3222049c02d195e024c69d40b1801200ac036800109f6100c20585a3219e001402580a31a9a354438086fd1b16334424787150556326c02ac047077e145c6e1402b801201b400080050146027c59c8001013e028c025840309f6102c2d1802b048201545848b1716ae2a1427590b480ab2494380848f0b22090429e8dc3110630a428b885b1e1900ae12090cf010202cc380400980da000400280a3013e2b945d78001219e012c5f0802b008e2a141df84190a2e2f3c5c6822908e63e84004402b89222f3a002c00100da028c3b880050056015405887e91aa21c0424783d3190235ec08285ab1b863eb40f040b1800200ac3b880a3013e2ce405880b5133a2c0a05ac47700022494380848f0b5614f44ce8e07125218ec8268b40816326745a9405580022abc002c06d00023e942d180b1000a013402a8d510e02123c8278dc31f5a003a055cd510dfa0d74016810500d23a9c847885a80ab1dc40518c75005a3e942d1804b0146041403e86fd195e0d7438a80ab176a01a4060851710b606fa002c001219e17cc3b8809f1612000423b80a31f4a01042d190cf0806))) (q (q (ReplayFast.packedGroup 6 0x16401d85a70c3a04dc03b8275025e007c2458fbf036600641de40598a7600b400f80a309f638342d1805902fa01f438086fd091e1c54155818b008e0efc28b82350aa501661208d510e02123c6e2851709f6383442d85a31d4e09ac7b64005813e06ec0db809f014606ac12080810e02123c0028dc4803f018c00f803b814602f200fc0b700b217d43b881370296433c00f8121007605ba02cc0b700b2018e04c814c80b3028c031847709ee0fec36580790816010402c826104be052463190490cae0214044840d00e902260e788c4810b13dc1fd840b008211dc365819909a610344b94059810a08d404f805900c613dc23b808903321b840d081a9053641247ce875d0c4e17e406b83690cd5022627b883508ca1f6a03ac65700f225cc12f405987f613dc23b83e900b2151c20580410b120a6c268819500e9016627b83fb08ee0fa4031840b00820164044854b0a22143446a408989ee0fec23b80b301120fa202cc4f700c60162044c5d501261c1403a405987f611dc05980ab0122016203ac47707f61b2c03a408580c601b203ac885081a3762031cfd700ea28041fd80a300c6021404490b91dc204ec09e8187044e05fc347831d0706023a044c0631fae022404b81868113028c7eb80751402018c044809789ee086a044c13b027a05fc1ca835f063a0224429408580c63f5c03a8a0101460a6c0b980850162025c0c340b18b5e036204bc13b027a05fc1ca835f063a065c429408580c63f5c03a8a0109ee028c23b90b9027604f40c3822702fe0c7404781a306261cfa03ac3fb0f860ca41c3829a80c73f5c1fd80a30af209ec03a8ee1010a018c3e1832b02e20a6a042c3fb08ee01d41f48fd709ee028c6948d630b52089c135808512d625a42ae8a6f12de073c0d186af0d6a26ba042c55f1f49018e50080a30af209ec04281bd1a9a0c74135803b00c62462042c23114020fec23b80a30af209ec03a83e9010a0c7404781a32092159448a408f88ee13dc1fd808f12fa25ec35e86b512fe15744c0408f87f613dc23b83e90abe3832042c23107f611dc1f48579014605f41358395010a023c2af8966810b0fec23b83e909ee02142ae86c50aca1b5c350408588ee1a9203acfd709ee028c23b807700ea04dc1188097016205f42d4826b072a0214423882f108215ac0d38a6f10960d6c19d883c816308c4051831d06be20c442a80b10346214a058c6bd0d6a215c2b58858812f02fc3ae829a810b09ac1ca883f1c3e210203ac077037a358c6a6826b00761fd4031c147033d016639d836105de1a3a02bc37d069a0ca201bc1f9020200bc11c8e7b0e021bf439b835d0e2a01a401b800b08323eac0e1404387720fb41ed403f82c2037a01dc03304d605ea009c0810f123eda004cfdf1e8d001628b84b9023d000e00483fd00ea15041f48005090a00842d780030176025c1854005800a002400180bb022d001601d80090b5e025400180bb0026060402b80051cfe026c28b8e6d007e056c0ba810f02ca057c0808fbc807f06040bc80bb007e0b2447e80431e56248a021c181021900fe0c081791a52058c0c18d5d03f204040b080cf10220a4448340058026060402b8179007600242d78541012a000c05d8dd51a0e0944002810d008621140b181831aba040401f40578076002400180bb00ae055a021c175021e0594397815e802700ec00483fd00ea15041f485af012a000c05d80431baa341c002832d0025010e01d800907fa01d42a083e90b5e025400180bb0086015c23d8e7f1cda267c009c09902b2328c09a81290232071c00982c9109d010e00180bb00860454185404380120ff403a8541008500ee01d8009000602ec08b80090b5e096479386550a821e641fe8075008741541f4400981620482002c5af0a82096412b85fb1cda15ba001c00901c20ff403a85410b5e27940018f211dc23a242988099033a04cc07781b5000a1bd404d811302ce02e411b8393070a0c7410288008007002407080030322016409340098012000c0708099012a06fc24580628013076407085af01323a2403a83fd0916026c04a8043022e1bd44c68385040a002416182dd02ee0acc162810b214e0edc112831d010a22f2004c5af0a8214c41fe8ee113ca278c2f0856f0b8e002427c8f1881c3000c058813f028a02c403a83fb1dc203ac079802a800702c409080e90296060400184b3012a0382074c0e90132063a074c09901d2133c04a80628163026c05841db80ea0532058c095023e02f405880950af238ec13d820b1d4e2584007822312b102c604c8095016102d62458079016902c605e81db04b209ac7438ddb023e032c058813683b7095c007404d9bce01340ed823b0d56371201bc03703f20404772886883a71904277839d1115013604a804d03b6169c0e9815b1bde145c114826b1b861e9c3a98ea7052d074e04d82531376010c04a820d03a602542bc811f09160e240eec3d30185013602681db813602f2026c1d903a6013409b41d98132032a0e9c07903a5075e2d2811a83ab05340e9c0b5016d07461fe89ff0149073e7d98f9f082d073677185690ab620941f440299ee63d0c2cc840d013e0354014821a8397046c6fe80bc83933d6471c40b18e9602c2000c0011035071e0008bf6837f000452241bd800230220ddc00115ed06de0008af8836b) (ReplayFast.packedGroup 6 0x40f42f9801d002e00ec1e683bd1c7e128401482ef00b23c9c15681d0802b005401281da802b005442d852100920ef401b83fd13fa03b40784025802a01241de842110b614840108037207a17cc1fe89fd003a0f341e781430d8e38fc3d882ef004a00842808077019605bc0a5803f019100ee03b8021009d00962108037207a0ff4010840b0b6a162c01284a71f1a15ac69087f2804b0f9c1f2807707fa12b431c80571c02061443c814902a90056010803707fa00541858024802b00541e7803b0a5e005c7354015802a017c1df8e3f1c2a14bc1e5403b93fa0f341e781430a5e03c2012c0370b32008481e85f307fa0eec1de885d002a0f341e786c70a5e3acc01280a5006e1664010903d0be60eec42e83fd077a00541e686c7079e14bc7598017087a0bbc169802500360b8c7098e03029a16d401e8fc10076011415681ff009f05540cf8125007e06f2022c4dd0b32047c1b58391019600b408383e0807b098c1d883290669006e1fe801b081500960a68501014612c44728024806f0484468805d0042013c73a811f008a00f471d8051001e052c01b80bc807b01b40108121009e017473a811f020e0114086806307f20ad40a580c90236075c01e86770812019a031ce751395017602280ca809f015406180211ee63a640a581210916075409083ef008a00840648433018201140658f730242008402e84a3018e03243cb816f028204dc07380bd009e16ec01e405d8242122c49c80a100e2102449d40458242017402280c300421f7c007405d891606041ff80450a0206e4061809f07f2047c205805d07760ef400a814b079e041428581c5150212c409b405d8a02028c02280c307f2102c2d1809f023e008402e83090315017605e809f023e122c0c083ff020a027c08f81f9037207141058e81026e38140a4888e808b027c03a403d824201b4064811b09d2034433b8ba302de04dc0a090271c8e2502010c4f3004211dc1fd806300f2009c36580051f4a011425c80a1043640f42d180411ee6145c0e788150842038c01e805d033e044429e8241096d00f6020821b00f21a1c4b9822704be0e6a010c06300f20fec00280111ee6108406a836100423e940208f730842028401e84b907f613cc23b86cb000a149c3ab84711c3201ec0918ebf0ace1f0c00e81530d1201aa010c3fb1ee610840028fa5008203541b08477014200f42df80f50d0a1b0436784c704be29bc01083e902a638dc00e8d0280c7053403180950021018e23b83fb09e610fc0a6406189da036a02dc725028901660ff83a505a500e67b9809f03d6028402d81ef03da016401c80731f32034c06681090fea3f5403089610179016602d8f6080a3014402ac1dd023d01462dd8283002204841fc82b3099e179c4fe82b505ca0f44291851d19c61ea429a8e810f92105417082ed1c7e0ef400b83e90ac2158c82e82b707620504065814b023605bc06880c88023002c05b8011000a048405a80a48023002c08f8011016e13cc03685bb0bce0772008c00b0242013429d80b7023e053400284f301960a0c1fd8107099e3e9415a814b021a168c02881cf099624a4278889d0dfa04dc47681410e2a117435d816e801700440058055019201443ba811a80ab004c02c814d046a048400985a50c8214ec08f8059029e0532028c11b009f16f405e4027800a032a005c0110242004c29d8059029a047c0168d510482169c30e86110e021bf4323863f0c82123c2c8873706ba1c542a9807f004e0af402881f90a320a5c13780f9009e07040058069020e354438085910b4e01440fc86fd06ba00b4034830304820a5c137853b0e6e0af403f86110c8218741d0877301fe1d82027c02d05f6013c02a86f100c61d542e08e49083602b4434404f85f60e843b9876f0eb2392402781b1000a03da027c761009e03ea013c0130242169c02c814d048214ec08f8d510e02123c2a986ed004e14247694027802604842d38059029a090429d811f1aa21c042478553005a1844323851b004d01fe13681f7052d009e0088121002614ec2d38059029a047c6a882410e02123c2a987ab0b2200b430887cb0f3609ac013406387321bac02ac0fd1f15009e2d3853b00aa0a6414b83ef0b010046090802700b20534008811e804f004c02c814d023e02f4013800f014609140659081003e052a013c4b30fbe0772009c06d0026047c0908059029a018c0ee8e3b001e3a041f9846f096600b429f8011045a02f412780a307a201fc06586f9003e1d8c0a5808302021f72009c059029a04dc031806d0242047c04283f91c76003c24a8ba70486046c38086ff004e1bb439687470196190c4358e21083a004c0cd8712810b01640a681370242018c08f802d01860ee4758406380c601b203ac3d3023d018e08f81dd00c6032402c80050149018e1fc8059029a047c14185bb0566179c74089fd0146032427c84c5086a032c08d85f30e260e5c35481370caa3afc331405982420134025c00300d9007e00f8a8480772684197401f88321f3a00cc2390c010016031809f000a047c01d80a3003e13ec1fd80ed02d238ec1058ea7001e38642058e7b047217cc08d85a30e0207342758591077e259402880470d6202bc0a54005814602f40368241003e020437f8747000a012c27d816f1f1e213408d400580da0484002801f0a76)) (q (ReplayFast.packedGroup 5 0x2c08f802d05060acc2458001150a037400f8053083218040b5400580da0024003800b019602f4002824118d600040238a85077e106408d84e101910026003809f0195001e05e8009000e01b428b80810e02123c00d800d1ee610643e78dbd07b2072c09090cf019100360c089ca800f3994000c015016e001c00280cb0002047c00e814b0206001c259803300c205bc2418033020601840b784ed083e132c38b8f4b0e021bf437f83d90dda1c5439687471042064c0c68497014e0034054837705f605741a085eb025a05b418d87270eb2087411682ca8003001c03280110296009c036841f000205346d186ff0e8e433c766811a8003001c013806d029600bc080800100c205bc03b8065002224b4276841f000a043400b830b09f23ecc4f4811b0c8223cc47b86b91f5d009e0a58101005e001c03280111d1201840b740179c1a001a000c14b0002009c0034001800e000400885b5017a000408f8101002d009603681d30235005e0008007002216bc2d985a300da046c32087491db61f92000c007000a032c00b8003029a16dc2d785bb004a005c2dd85af1c76000c0a684cb0e021bb40004025833e016c0c540178296005c2d980070b7a1a5c00280150972025428b814d09961c0424780250052132c37f87470e5a1bf438a8f73083213b40818a871e8e125c06281930372192a014c095029a07d425c4025835a054400d8138802f12e47b98041000e005408a8ba10f623dcc7d987fd07f6001405084090b7e231426884d307561b244e64007802a02dc0038025023e005c001814d0052052a00bc017029500a6064802f083e1f1200bc0c90c5a0534185806d019218b40a680151bde005c5d080991c2a032c046803f026e40cc0b74017804a107c05e809b029a028c00b40258296032401280030c5a0532012c0a1012a05348408009846a089c0d740078192052c003800900960532004c00b09be11bc00440219c421e0c3bc83f309be11bc1dc8433008615ec25d85390afe27c44f588710809001e237800b1ee639d420c800703120ee41f6806f1c41007604a814c800f01340a6853b07e6002c7b984191c420f6c3c680070e063cfa00dc2411b89005e03c846f023e006c01684dd03923d1c0c74015806e005c08f903d002a00847b98e99004a007425c80e50142027c08484a70946231401d812b0429009600a80370042052c014809f004900a606180c908660fb40b480ed07fa032c273879702de00c47b98054804b047c00bc1dd002b00dc1fe89fd002a000c2a085af0436005c73e849b08f211ec508856f03a2021c75f4017806e00541fe85af13fe086c71d80030042) (ReplayFast.packedGroup 4 0x7000a000c0a6854d000205a407680b7001216bc2dd85b7002602f408d84b91ee63954275855b005610640078035047218040b7809d064a032433081368013001405b8009078a15340058121002612e47b98533083200341ee83fb01923a64010400d800a000c0a68e55001e00d400080ed02d200ac2a28f73083212e40508fdb081602f40b784dd0031002e002854107fa000402380ed02d200241e2821b077e0ef401586b71e5a109433f8687204a0b4c21d89b1034a0422004c00500060534000800907fa16bc06180ed008e133c2f38e3b150a0efc05b84dd001e1064011803502de01f43c48f0a8013030c00380050a9a02dc0098f750072249a002c001099e001405b4007899e0002002c06d000e00140a6804d024200140a68099019600240b7847301da026c05e81b9012a047c083802503ba0004867811c801305a407681b9000a05340008095023e07746f7811d150a17f442e8e9e800f00140a680010132032c00784ed13763d7c09b4005800e028c002400780da001c0508004800f001414182b30002011c245811f0016001c1e980c3150a037447a4007800a002c2da811f005a0a0c1598007046a04c41fe8001150a014c20584190116328a003c11f07a613b411a80c3000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25839 : (runProg 6 (evenMask 217) (s25839,get4 s25839 0) p25839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3899 := (m.poolC true [11] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h21 h36 h38 h44 h52 h71 h72 h85 h98 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s25839 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4162 u14 14),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1014 u52 52),Z5870,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1996 101),(R Z7063 u71 71),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),Z4710,(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R (R Z1200 u71 71) u85 85),(R (R Z6386 u52 52) u116 116),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u101 Z2316 101),(R (R Z7261 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3240⟩,⟨⟨Z576,(R Z5065 u14 14),Z576,Z576⟩,⟨(R u27 Z1399 27),Z6753,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u104 Z2476 104),Z7509,(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3378⟩,⟨⟨Z777,Z5452,Z777,Z777⟩,⟨(R u91 Z1585 91),Z6916,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2828,(R (R Z7833 u52 52) u116 116),Z2828,Z2828⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4246,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,Z6042,Z1095,Z1095⟩,⟨(R u98 Z2148 98),(R Z7089 u71 71),(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u104 (R u72 Z398 72) 104),(R Z4918 u14 14),(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨(R u72 Z1233 72),(R (R Z6518 u52 52) u116 116),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2367,Z7295,Z2367,Z2367⟩,Z3269⟩,⟨⟨(R (R Z643 u5 5) u14 14),(R Z5115 u14 14),(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨Z1476,Z6790,Z1476,Z1476⟩,⟨(R u98 Z2577 98),(R (R Z7562 u52 52) u116 116),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3446⟩,⟨⟨(R u72 Z814 72),Z5510,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1629,(R (R Z6955 u52 52) u116 116),Z1629,Z1629⟩,Z2858,Z3811⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4378,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1111,(R Z6126 u71 71),Z1111,Z1111⟩,⟨(R Z2221 u108 108),(R (R (R Z7159 u52 52) u71 71) u116 116),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3172⟩,⟨⟨(R Z480 u14 14),Z4957,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6670,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2409,Z7368,Z2409,Z2409⟩,Z3292⟩,⟨⟨Z707,(R Z5177 u14 14),Z707,Z707⟩,⟨Z1513,Z6830,Z1513,Z1513⟩,⟨(R u101 Z2729 101),Z7677,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3517⟩,⟨⟨Z904,Z5596,Z904,Z904⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z7003,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,(R u57 Z2929 57),Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4538,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1145 u85 85),(R (R Z6218 u52 52) u116 116),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2239 44),(R (R Z7198 u52 52) u116 116),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3201⟩,⟨⟨Z510,Z5029,Z510,Z510⟩,⟨(R u91 Z1380 91),Z6722,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2438,(R (R Z7430 u52 52) u116 116),Z2438,Z2438⟩,Z3310⟩,⟨⟨Z728,Z5338,Z728,Z728⟩,⟨Z1543,Z6875,Z1543,Z1543⟩,⟨Z2784,(R (R Z7728 u52 52) u116 116),Z2784,Z2784⟩,Z3574⟩,⟨⟨(R u27 Z941 27),Z5751,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1897 101),(R (R Z7033 u52 52) u116 116),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2945 121),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4186 u14 14),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1037 u116 116),Z5964,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u104 (R u72 Z2057 72) 104),(R Z7067 u71 71),(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z320,Z4726,Z320,Z320⟩,⟨Z1208,Z6460,Z1208,Z1208⟩,⟨Z2325,(R (R Z7279 u52 52) u116 116),Z2325,Z2325⟩,Z3253⟩,⟨⟨Z593,(R Z5073 u14 14),Z593,Z593⟩,⟨(R u91 Z1422 91),(R (R Z6760 u52 52) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u57 Z2497 57),Z7519,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3385⟩,⟨⟨Z796,Z5461,Z796,Z796⟩,⟨(R u91 Z1592 91),Z6926,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2834,(R (R Z7838 u52 52) u116 116),Z2834,Z2834⟩,Z3746⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4270,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u21 Z1099 21),Z6082,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u98 Z2161 98),(R Z7113 u71 71),(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u1 Z408 1),Z4924,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1238,(R (R Z6585 u52 52) u116 116),Z1238,Z1238⟩,⟨(R Z2376 u102 102),Z7318,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3273⟩,⟨⟨Z668,(R Z5131 u14 14),Z668,Z668⟩,⟨(R Z1495 u85 85),Z6801,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u98 Z2587 98),(R (R Z7639 u52 52) u116 116),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3469⟩,⟨⟨(R u72 Z820 72),Z5529,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1647,Z6973,Z1647,Z1647⟩,Z2868,Z3823⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4410,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1132,(R (R (R Z6154 u52 52) u71 71) u116 116),Z1132,Z1132⟩,⟨(R u44 Z2227 44),(R (R (R Z7167 u52 52) u71 71) u116 116),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3178⟩,⟨⟨(R Z485 u14 14),Z4963,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1324,(R (R Z6690 u52 52) u116 116),Z1324,Z1324⟩,⟨Z2416,Z7389,Z2416,Z2416⟩,Z3296⟩,⟨⟨Z713,Z5208,Z713,Z713⟩,⟨Z1527,Z6850,Z1527,Z1527⟩,⟨(R u101 Z2740 101),(R (R Z7682 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3525⟩,⟨⟨Z913,Z5656,Z913,Z913⟩,⟨Z1811,Z7007,Z1811,Z1811⟩,(R u121 Z2933 121),Z3881⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4594,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1151 21),Z6230,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z7206,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,Z3205⟩,⟨⟨(R u91 Z544 91),Z5036,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1384 91),Z6730,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2445,Z7456,Z2445,Z2445⟩,Z3315⟩,⟨⟨Z735,Z5424,Z735,Z735⟩,⟨Z1547,(R (R Z6879 u52 52) u116 116),Z1547,Z1547⟩,⟨Z2792,Z7784,Z2792,Z2792⟩,Z3593⟩,⟨⟨(R u91 Z970 91),Z5799,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R Z7038 u71 71),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,(R u57 Z2951 57),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4202,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1044 21),Z5986,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u121 Z2100 121),(R Z7076 u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u44 Z3064 44)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4906 u14 14),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1216,(R (R Z6480 u52 52) u116 116),Z1216,Z1216⟩,⟨(R Z2350 u38 38),Z7284,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3260⟩,⟨⟨(R Z615 u108 108),(R Z5084 u14 14),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1426 91),Z6767,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2525 121),Z7536,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3412⟩,⟨⟨(R Z802 u8 8),Z5490,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1606,Z6930,Z1606,Z1606⟩,⟨Z2841,(R (R Z7844 u52 52) u116 116),Z2841,Z2841⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4322,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1103 21),Z6092,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2170,(R Z7117 u71 71),Z2170,Z2170⟩,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z437 65),Z4930,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u72 Z1243 72),Z6596,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R Z2381 u102 102),Z7341,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3277⟩,⟨⟨Z699,(R Z5141 u14 14),Z699,Z699⟩,⟨Z1500,Z6805,Z1500,Z1500⟩,⟨Z2639,Z7655,Z2639,Z2639⟩,Z3488⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5540,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1655,Z6979,Z1655,Z1655⟩,Z2889,Z3835⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4442,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1137,(R Z6164 u71 71),Z1137,Z1137⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z7172 u71 71),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,Z3187⟩,⟨⟨Z497,Z4972,Z497,Z497⟩,⟨Z1350,(R (R Z6698 u52 52) u116 116),Z1350,Z1350⟩,⟨Z2429,(R (R Z7394 u52 52) u116 116),Z2429,Z2429⟩,Z3300⟩,⟨⟨Z717,Z5264,Z717,Z717⟩,⟨Z1531,Z6854,Z1531,Z1531⟩,⟨Z2768,Z7687,Z2768,Z2768⟩,Z3550⟩,⟨⟨Z925,Z5734,Z925,Z925⟩,⟨(R (R Z1815 u97 97) u100 100),Z7024,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u121 Z2937 121),(R Z3903 u14 14)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4630,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1158,Z6282,Z1158,Z1158⟩,⟨(R u37 Z2284 37),Z7232,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3209⟩,⟨⟨(R u91 Z554 91),Z5051,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1389 91),(R Z6736 u71 71),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2454 44),(R (R Z7483 u52 52) u116 116),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3341⟩,⟨⟨Z754,Z5430,Z754,Z754⟩,⟨Z1553,Z6883,Z1553,Z1553⟩,⟨(R Z2802 u102 102),Z7788,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3615⟩,⟨⟨(R u91 Z982 91),Z5828,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1971 37),(R (R (R Z7049 u52 52) u71 71) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2974 121),(R Z4122 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4222,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z6016 u52 52) u116 116),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2117,(R Z7080 u71 71),Z2117,Z2117⟩,(R Z3101 u108 108)⟩,⟨⟨(R u104 (R u72 Z394 72) 104),(R Z4912 u14 14),(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨(R Z1225 u8 8),Z6491,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2356,(R (R Z7288 u52 52) u116 116),Z2356,Z2356⟩,Z3265⟩,⟨⟨Z634,(R Z5103 u14 14),Z634,Z634⟩,⟨(R u91 Z1430 91),Z6776,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2548,(R (R Z7557 u52 52) u116 116),Z2548,Z2548⟩,Z3420⟩,⟨⟨(R u72 Z808 72),Z5503,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1623,Z6943,Z1623,Z1623⟩,⟨Z2854,(R (R Z7849 u52 52) u116 116),Z2854,Z2854⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4358,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,(R Z6102 u71 71),Z1107,Z1107⟩,⟨Z2214,(R (R (R Z7141 u52 52) u71 71) u116 116),Z2214,Z2214⟩,Z3155⟩,⟨⟨Z455,Z4945,Z455,Z455⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6662,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2392,Z7351,Z2392,Z2392⟩,Z3282⟩,⟨⟨Z703,(R Z5165 u14 14),Z703,Z703⟩,⟨Z1505,(R (R Z6825 u52 52) u116 116),Z1505,Z1505⟩,⟨Z2700,Z7673,Z2700,Z2700⟩,Z3496⟩,⟨⟨Z883,Z5579,Z883,Z883⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6986,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2900,Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4506,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1141,Z6200,Z1141,Z1141⟩,⟨(R u44 Z2235 44),Z7185,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3195⟩,⟨⟨Z504,Z5005,Z504,Z504⟩,⟨Z1358,Z6714,Z1358,Z1358⟩,⟨Z2433,(R (R Z7407 u52 52) u116 116),Z2433,Z2433⟩,Z3305⟩,⟨⟨Z721,Z5313,Z721,Z721⟩,⟨Z1537,Z6871,Z1537,Z1537⟩,⟨(R Z2779 u38 38),(R (R Z7719 u52 52) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3566⟩,⟨⟨Z933,Z5747,Z933,Z933⟩,⟨(R u37 Z1885 37),Z7028,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2941 121),Z4055⟩⟩,⟨⟨⟨Z247,Z4654,Z247,Z247⟩,⟨(R (R Z1195 u71 71) u85 85),(R (R Z6336 u52 52) u116 116),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u101 Z2307 101),Z7237,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3232⟩,⟨⟨Z565,(R Z5057 u14 14),Z565,Z565⟩,⟨(R u91 Z1393 91),(R Z6746 u71 71),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u104 Z2469 104),Z7501,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3372⟩,⟨⟨(R Z772 u71 71),Z5441,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u27 Z1560 27),Z6911,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2806,(R (R Z7792 u52 52) u116 116),Z2806,Z2806⟩,Z3661⟩,⟨⟨Z1001,Z5850,Z1001,Z1001⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z7054 u71 71),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u121 Z2978 121),(R Z4142 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4174 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1027,Z5871,Z1027,Z1027⟩,⟨(R u101 Z1998 101),(R (R (R Z7064 u52 52) u71 71) u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),Z4714,(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨Z1201,(R (R Z6387 u52 52) u116 116),Z1201,Z1201⟩,⟨(R u101 Z2317 101),Z7262,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3245⟩,⟨⟨(R u44 Z578 44),(R Z5066 u14 14),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u27 Z1400 27),Z6755,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u104 Z2481 104),Z7511,(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3380⟩,⟨⟨Z783,Z5455,Z783,Z783⟩,⟨(R u91 Z1586 91),Z6918,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2829,Z7834,Z2829,Z2829⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4250,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1096 21),Z6056,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2150,(R Z7090 u71 71),Z2150,Z2150⟩,(R u57 Z3112 57)⟩,⟨⟨(R u104 (R u72 Z399 72) 104),(R Z4919 u14 14),(R u104 (R u72 Z399 72) 104),(R u104 (R u72 Z399 72) 104)⟩,⟨Z1234,Z6580,Z1234,Z1234⟩,⟨Z2368,(R (R Z7303 u52 52) u116 116),Z2368,Z2368⟩,Z3270⟩,⟨⟨(R Z644 u5 5),(R Z5116 u14 14),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1477,Z6794,Z1477,Z1477⟩,⟨(R u98 Z2584 98),(R (R Z7563 u52 52) u116 116),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3447⟩,⟨⟨(R u72 Z817 72),Z5518,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1630,Z6956,Z1630,Z1630⟩,Z2859,Z3814⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4386,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1112,(R Z6146 u71 71),Z1112,Z1112⟩,⟨(R u44 Z2224 44),(R (R (R Z7163 u52 52) u71 71) u116 116),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3173⟩,⟨⟨(R Z481 u14 14),Z4959,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6674 u52 52) u116 116),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2411,(R (R Z7384 u52 52) u116 116),Z2411,Z2411⟩,Z3293⟩,⟨⟨Z708,(R Z5190 u14 14),Z708,Z708⟩,⟨Z1515,Z6833,Z1515,Z1515⟩,⟨(R u101 Z2732 101),(R (R Z7678 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3519⟩,⟨⟨Z906,Z5601,Z906,Z906⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z7004,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R u121 Z2930 121),Z3875⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4542,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R Z1146 u85 85),(R (R Z6219 u52 52) u116 116),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 (R u36 Z2240 36) 44),Z7199,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,Z3202⟩,⟨⟨Z512,Z5032,Z512,Z512⟩,⟨(R u91 Z1381 91),Z6726,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2439,Z7432,Z2439,Z2439⟩,Z3312⟩,⟨⟨Z729,Z5390,Z729,Z729⟩,⟨Z1544,Z6876,Z1544,Z1544⟩,⟨Z2786,(R (R Z7729 u52 52) u116 116),Z2786,Z2786⟩,Z3575⟩,⟨⟨(R u27 Z945 27),Z5752,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1901 101),Z7034,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2947 57),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4190,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1038 u116 116),Z5966,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u104 (R (R Z2058 u100 100) u102 102) 104),(R Z7068 u71 71),(R u104 (R (R Z2058 u100 100) u102 102) 104),(R u104 (R (R Z2058 u100 100) u102 102) 104)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4730,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1210,Z6472,Z1210,Z1210⟩,⟨Z2329,Z7280,Z2329,Z2329⟩,Z3257⟩,⟨⟨Z605,(R Z5074 u14 14),Z605,Z605⟩,⟨(R u91 Z1423 91),Z6761,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2516 121),Z7520,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3386⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z5462,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u91 Z1596 91),Z6927,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2837,(R (R Z7839 u52 52) u116 116),Z2837,Z2837⟩,Z3747⟩⟩,⟨⟨⟨Z35,Z4286,Z35,Z35⟩,⟨(R u21 Z1100 21),(R (R Z6086 u52 52) u116 116),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2162,(R (R (R Z7114 u52 52) u71 71) u116 116),Z2162,Z2162⟩,(R u121 Z3137 121)⟩,⟨⟨(R u1 Z411 1),Z4925,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1240,(R (R Z6586 u52 52) u116 116),Z1240,Z1240⟩,⟨(R Z2377 u102 102),Z7337,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3274⟩,⟨⟨Z669,(R Z5135 u14 14),Z669,Z669⟩,⟨Z1496,(R (R Z6802 u52 52) u116 116),Z1496,Z1496⟩,⟨(R Z2589 u116 116),Z7640,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3470⟩,⟨⟨(R u72 Z821 72),Z5530,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1648,Z6976,Z1648,Z1648⟩,Z2874,Z3824⟩⟩,⟨⟨⟨Z88,Z4414,Z88,Z88⟩,⟨Z1133,(R (R (R Z6155 u52 52) u71 71) u116 116),Z1133,Z1133⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R (R Z7168 u52 52) u71 71) u116 116),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,Z3180⟩,⟨⟨Z486,Z4964,Z486,Z486⟩,⟨Z1329,(R (R Z6691 u52 52) u116 116),Z1329,Z1329⟩,⟨Z2418,Z7390,Z2418,Z2418⟩,Z3297⟩,⟨⟨Z714,Z5214,Z714,Z714⟩,⟨Z1528,Z6851,Z1528,Z1528⟩,⟨(R Z2748 u85 85),(R (R Z7683 u52 52) u116 116),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3545⟩,⟨⟨Z914,Z5661,Z914,Z914⟩,⟨(R (R Z1812 u97 97) u100 100),Z7008,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u121 Z2934 121),Z3882⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4610,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u21 Z1152 21),Z6248,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2246 44),(R (R Z7211 u52 52) u116 116),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3206⟩,⟨⟨(R u91 Z546 91),Z5038,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1385 91),(R Z6732 u71 71),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2447 44),(R (R Z7457 u52 52) u116 116),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3321⟩,⟨⟨Z739,Z5427,Z739,Z739⟩,⟨Z1548,(R (R Z6880 u52 52) u116 116),Z1548,Z1548⟩,⟨Z2794,Z7785,Z2794,Z2794⟩,Z3603⟩,⟨⟨(R u91 Z971 91),Z5818,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1958,(R Z7041 u71 71),Z1958,Z1958⟩,(R u57 Z2953 57),Z4110⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4206,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1051 21),Z6006,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u121 Z2102 121),(R Z7077 u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u72 Z390 72),(R Z4907 u14 14),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1219,Z6488,Z1219,Z1219⟩,⟨(R (R Z2351 u14 14) u38 38),Z7285,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,Z3262⟩,⟨⟨(R Z616 u108 108),(R Z5088 u14 14),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1427 91),Z6773,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2529 121),Z7552,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3413⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z5491,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1620,Z6931,Z1620,Z1620⟩,⟨Z2843,(R (R Z7845 u52 52) u116 116),Z2843,Z2843⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4326,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1104 21),Z6094,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u44 Z2175 44),(R Z7122 u71 71),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z441 65),Z4933,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1245,(R (R Z6657 u52 52) u116 116),Z1245,Z1245⟩,⟨Z2382,Z7342,Z2382,Z2382⟩,Z3279⟩,⟨⟨Z700,(R Z5144 u14 14),Z700,Z700⟩,⟨Z1501,Z6820,Z1501,Z1501⟩,⟨(R Z2641 u116 116),(R (R Z7656 u52 52) u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3489⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5559,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1656,Z6980,Z1656,Z1656⟩,(R u104 Z2893 104),Z3854⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4470,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1138,(R Z6166 u71 71),Z1138,Z1138⟩,⟨(R u44 (R u36 Z2232 36) 44),Z7176,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,Z3188⟩,⟨⟨Z498,Z4984,Z498,Z498⟩,⟨Z1355,(R (R Z6700 u52 52) u116 116),Z1355,Z1355⟩,⟨Z2430,Z7395,Z2430,Z2430⟩,Z3301⟩,⟨⟨Z718,Z5285,Z718,Z718⟩,⟨Z1533,Z6855,Z1533,Z1533⟩,⟨(R Z2776 u38 38),Z7699,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3551⟩,⟨⟨Z927,Z5735,Z927,Z927⟩,⟨(R u44 (R u36 Z1827 36) 44),Z7025,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R u121 Z2938 121),Z3931⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4634,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u21 Z1160 21),Z6304,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z2285 37),Z7233,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3210⟩,⟨⟨(R u91 Z555 91),Z5052,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1390 91),(R Z6737 u71 71),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u104 Z2463 104),(R (R Z7484 u52 52) u116 116),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3351⟩,⟨⟨Z760,Z5431,Z760,Z760⟩,⟨(R u27 Z1554 27),(R (R (R Z6897 u52 52) u71 71) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2803 u102 102),Z7789,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3616⟩,⟨⟨Z989,Z5832,Z989,Z989⟩,⟨(R u37 Z1972 37),(R Z7051 u71 71),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2975 121),(R Z4130 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4226,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z6026,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2124,(R Z7081 u71 71),Z2124,Z2124⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R u104 (R u72 Z395 72) 104),(R Z4913 u14 14),(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨(R Z1227 u8 8),Z6492,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2358,(R (R Z7289 u52 52) u116 116),Z2358,Z2358⟩,Z3266⟩,⟨⟨(R (R Z639 u5 5) u14 14),(R Z5104 u14 14),(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨Z1447,Z6777,Z1447,Z1447⟩,⟨(R (R Z2565 u34 34) u52 52),Z7558,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,Z3441⟩,⟨⟨Z809,Z5505,Z809,Z809⟩,⟨Z1625,Z6947,Z1625,Z1625⟩,⟨Z2855,(R (R Z7850 u52 52) u116 116),Z2855,Z2855⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4362,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R Z6106 u71 71),Z1108,Z1108⟩,⟨(R Z2217 u108 108),(R Z7143 u71 71),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3158⟩,⟨⟨Z459,Z4952,Z459,Z459⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6664,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2403,Z7365,Z2403,Z2403⟩,Z3283⟩,⟨⟨Z704,(R Z5168 u14 14),Z704,Z704⟩,⟨Z1507,Z6826,Z1507,Z1507⟩,⟨(R u37 Z2703 37),(R (R Z7674 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3508⟩,⟨⟨Z894,Z5584,Z894,Z894⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R Z6988 u52 52) u116 116),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,(R u104 Z2901 104),Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4518,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1142 u85 85),Z6214,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u44 Z2236 44),Z7186,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3197⟩,⟨⟨Z506,Z5021,Z506,Z506⟩,⟨(R u27 Z1377 27),Z6716,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2434,Z7408,Z2434,Z2434⟩,Z3306⟩,⟨⟨Z723,Z5327,Z723,Z723⟩,⟨Z1538,Z6872,Z1538,Z1538⟩,⟨Z2780,Z7721,Z2780,Z2780⟩,Z3568⟩,⟨⟨Z934,Z5748,Z934,Z934⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7029,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2942 121),Z4062⟩⟩,⟨⟨⟨(R (R (R Z268 u5 5) u8 8) u14 14),Z4662,(R (R (R Z268 u5 5) u8 8) u14 14),(R (R (R Z268 u5 5) u8 8) u14 14)⟩,⟨(R (R Z1197 u71 71) u85 85),Z6340,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u101 Z2310 101),Z7246,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3233⟩,⟨⟨Z567,(R Z5059 u14 14),Z567,Z567⟩,⟨(R u27 Z1395 27),Z6748,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u104 Z2470 104),Z7503,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3373⟩,⟨⟨(R Z774 u71 71),Z5443,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u27 Z1572 27),(R (R Z6913 u52 52) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2808,(R (R Z7793 u52 52) u116 116),Z2808,Z2808⟩,Z3663⟩,⟨⟨Z1003,Z5851,Z1003,Z1003⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z7056 u71 71),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u121 Z2979 121),(R Z4146 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4178 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1029,Z5872,Z1029,Z1029⟩,⟨(R u104 Z2045 104),(R Z7065 u71 71),(R u104 Z2045 104),(R u104 Z2045 104)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u72 Z287 72),Z4718,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1205,(R (R Z6388 u52 52) u116 116),Z1205,Z1205⟩,⟨(R u101 Z2320 101),Z7263,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3247⟩,⟨⟨(R u44 Z580 44),(R Z5068 u14 14),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u27 Z1401 27),Z6758,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2484 u108 108),Z7516,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3382⟩,⟨⟨Z784,Z5456,Z784,Z784⟩,⟨(R u91 Z1590 91),Z6920,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2830,Z7835,Z2830,Z2830⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4254,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1097 21),Z6066,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u98 Z2152 98),(R (R (R Z7091 u52 52) u71 71) u116 116),(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u72 (R Z400 u71 71) 72),Z4922,(R u72 (R Z400 u71 71) 72),(R u72 (R Z400 u71 71) 72)⟩,⟨(R u72 Z1235 72),Z6582,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2371,Z7308,Z2371,Z2371⟩,Z3271⟩,⟨⟨Z665,(R Z5125 u14 14),Z665,Z665⟩,⟨Z1483,Z6797,Z1483,Z1483⟩,⟨Z2585,Z7566,Z2585,Z2585⟩,Z3449⟩,⟨⟨(R u72 Z818 72),Z5519,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1631,Z6957,Z1631,Z1631⟩,Z2861,Z3816⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4394,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R Z6150 u71 71),Z1114,Z1114⟩,⟨(R u44 (R u36 Z2225 36) 44),(R Z7165 u71 71),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,Z3174⟩,⟨⟨(R Z482 u14 14),Z4960,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6682,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2414,Z7386,Z2414,Z2414⟩,Z3294⟩,⟨⟨Z709,(R Z5191 u14 14),Z709,Z709⟩,⟨Z1518,(R (R Z6835 u52 52) u116 116),Z1518,Z1518⟩,⟨(R u101 Z2734 101),Z7680,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3522⟩,⟨⟨Z908,Z5606,Z908,Z908⟩,⟨Z1765,(R (R Z7005 u52 52) u116 116),Z1765,Z1765⟩,(R u121 Z2931 121),Z3879⟩⟩,⟨⟨⟨Z141,Z4546,Z141,Z141⟩,⟨Z1147,Z6222,Z1147,Z1147⟩,⟨(R u44 (R u36 Z2241 36) 44),Z7200,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,Z3203⟩,⟨⟨(R u27 Z522 27),Z5033,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1382 91),(R (R Z6727 u52 52) u116 116),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2441 44),Z7433,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3313⟩,⟨⟨Z732,Z5400,Z732,Z732⟩,⟨Z1545,Z6877,Z1545,Z1545⟩,⟨Z2788,Z7782,Z2788,Z2788⟩,Z3577⟩,⟨⟨(R u91 Z964 91),Z5789,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1902 101),Z7035,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2949 57),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4194,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1040 u116 116),Z5968,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u121 Z2093 121),(R Z7070 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4904 u14 14),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1212,Z6476,Z1212,Z1212⟩,⟨Z2330,Z7281,Z2330,Z2330⟩,Z3258⟩,⟨⟨(R Z613 u108 108),(R Z5077 u14 14),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1424 91),Z6762,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2519 121),Z7533,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3388⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z5474,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u91 Z1597 91),(R (R Z6928 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2839,Z7840,Z2839,Z2839⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4298,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1101 21),(R (R Z6088 u52 52) u116 116),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u98 Z2163 98),(R Z7115 u71 71),(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u1 Z415 1),Z4926,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u72 Z1241 72),(R (R Z6587 u52 52) u116 116),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2379 u102 102),Z7338,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3275⟩,⟨⟨Z670,(R Z5136 u14 14),Z670,Z670⟩,⟨(R Z1498 u85 85),Z6803,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2618 u52 52),Z7642,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3472⟩,⟨⟨Z822,Z5538,Z822,Z822⟩,⟨Z1653,Z6977,Z1653,Z1653⟩,(R (R Z2884 u40 40) u52 52),Z3829⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4418,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1134,(R (R (R Z6156 u52 52) u71 71) u116 116),Z1134,Z1134⟩,⟨(R u44 Z2229 44),(R (R (R Z7169 u52 52) u71 71) u116 116),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3181⟩,⟨⟨Z489,Z4965,Z489,Z489⟩,⟨Z1330,(R (R Z6694 u52 52) u116 116),Z1330,Z1330⟩,⟨Z2420,(R (R Z7392 u52 52) u116 116),Z2420,Z2420⟩,Z3298⟩,⟨⟨Z715,Z5215,Z715,Z715⟩,⟨Z1529,(R (R Z6852 u52 52) u116 116),Z1529,Z1529⟩,⟨Z2753,(R (R Z7684 u52 52) u116 116),Z2753,Z2753⟩,Z3546⟩,⟨⟨Z922,Z5725,Z922,Z922⟩,⟨(R (R Z1813 u97 97) u100 100),Z7022,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u121 Z2935 121),Z3884⟩⟩,⟨⟨⟨Z175,Z4614,Z175,Z175⟩,⟨Z1155,Z6270,Z1155,Z1155⟩,⟨Z2276,Z7212,Z2276,Z2276⟩,Z3207⟩,⟨⟨(R u91 Z548 91),Z5039,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1387 91),(R Z6733 u71 71),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2448 44),(R (R Z7475 u52 52) u116 116),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3326⟩,⟨⟨Z750,Z5428,Z750,Z750⟩,⟨Z1549,Z6881,Z1549,Z1549⟩,⟨Z2797,Z7786,Z2797,Z2797⟩,Z3613⟩,⟨⟨(R u91 Z977 91),Z5819,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1969 37),(R Z7047 u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2955 57),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4210,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1057 21),Z6008,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u121 Z2106 121),(R (R (R Z7078 u52 52) u71 71) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R Z4908 u14 14),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R Z1222 u8 8),Z6489,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2353 u14 14) u38 38),Z7286,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,Z3263⟩,⟨⟨(R Z617 u108 108),(R Z5090 u14 14),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1428 91),Z6774,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2537 u97 97),(R (R Z7553 u52 52) u116 116),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3415⟩,⟨⟨(R u72 Z805 72),Z5492,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1621,Z6932,Z1621,Z1621⟩,⟨Z2845,Z7846,Z2845,Z2845⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4342,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1105 21),Z6096,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2207,(R (R (R Z7124 u52 52) u71 71) u116 116),Z2207,Z2207⟩,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z443 65),Z4934,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u72 Z1246 72),(R (R Z6658 u52 52) u116 116),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2388,Z7347,Z2388,Z2388⟩,Z3280⟩,⟨⟨Z701,(R Z5145 u14 14),Z701,Z701⟩,⟨Z1502,Z6823,Z1502,Z1502⟩,⟨(R Z2642 u116 116),Z7657,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3491⟩,⟨⟨(R u65 Z866 65),Z5562,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1657,Z6981,Z1657,Z1657⟩,(R u104 Z2895 104),Z3859⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4486,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1139,Z6188,Z1139,Z1139⟩,⟨(R u44 Z2233 44),Z7183,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3193⟩,⟨⟨Z500,Z4985,Z500,Z500⟩,⟨Z1356,Z6702,Z1356,Z1356⟩,⟨Z2431,Z7397,Z2431,Z2431⟩,Z3302⟩,⟨⟨Z719,Z5288,Z719,Z719⟩,⟨Z1534,Z6869,Z1534,Z1534⟩,⟨(R Z2777 u38 38),(R (R Z7701 u52 52) u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3563⟩,⟨⟨Z930,Z5736,Z930,Z930⟩,⟨(R u37 Z1879 37),Z7026,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2939 121),(R Z4050 u14 14)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4638,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1164 21),Z6332,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z2291 37),(R (R Z7234 u52 52) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3211⟩,⟨⟨(R u91 Z557 91),Z5053,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),(R (R (R Z6744 u52 52) u71 71) u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2464,(R (R Z7485 u52 52) u116 116),Z2464,Z2464⟩,Z3352⟩,⟨⟨Z766,Z5432,Z766,Z766⟩,⟨(R u27 Z1558 27),Z6903,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2804 u102 102),Z7790,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3619⟩,⟨⟨Z992,Z5847,Z992,Z992⟩,⟨(R u37 Z1973 37),(R Z7052 u71 71),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2976 121),(R Z4134 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4238,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z6030 u71 71),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u44 Z2129 44),(R Z7083 u71 71),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R u72 Z396 72),(R Z4914 u14 14),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u72 Z1230 72),Z6510,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2362,Z7290,Z2362,Z2362⟩,Z3267⟩,⟨⟨(R (R Z640 u5 5) u14 14),(R Z5108 u14 14),(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨(R u21 Z1455 21),Z6778,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u98 Z2573 98),Z7559,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3443⟩,⟨⟨(R u72 Z811 72),Z5507,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1626,Z6948,Z1626,Z1626⟩,⟨Z2856,(R (R Z7851 u52 52) u116 116),Z2856,Z2856⟩,Z3789⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4370,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1109,(R Z6110 u71 71),Z1109,Z1109⟩,⟨(R Z2219 u108 108),(R Z7144 u71 71),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3161⟩,⟨⟨Z462,Z4954,Z462,Z462⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6666,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2404,(R (R Z7366 u52 52) u116 116),Z2404,Z2404⟩,Z3284⟩,⟨⟨Z705,(R Z5175 u14 14),Z705,Z705⟩,⟨Z1509,Z6827,Z1509,Z1509⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7675,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3509⟩,⟨⟨Z896,Z5587,Z896,Z896⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z6989,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,(R u104 Z2905 104),Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4522,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1143 u85 85),Z6216,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z7190,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,Z3198⟩,⟨⟨Z507,Z5022,Z507,Z507⟩,⟨(R u91 Z1378 91),Z6719,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2435,Z7425,Z2435,Z2435⟩,Z3308⟩,⟨⟨Z724,Z5333,Z724,Z724⟩,⟨Z1540,Z6873,Z1540,Z1540⟩,⟨Z2781,(R (R Z7723 u52 52) u116 116),Z2781,Z2781⟩,Z3570⟩,⟨⟨Z935,Z5749,Z935,Z935⟩,⟨(R u101 Z1895 101),(R (R Z7031 u52 52) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2943 121),Z4063⟩⟩,⟨⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z4666,(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R (R Z1198 u71 71) u85 85),Z6348,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u101 Z2311 101),Z7259,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3234⟩,⟨⟨Z570,(R Z5060 u14 14),Z570,Z570⟩,⟨(R u27 Z1396 27),Z6750,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2471,Z7506,Z2471,Z2471⟩,Z3375⟩,⟨⟨(R Z775 u71 71),Z5447,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u91 Z1580 91),Z6914,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2815,Z7794,Z2815,Z2815⟩,Z3666⟩,⟨⟨(R Z1011 u52 52),Z5852,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z7057 u71 71),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u121 Z2980 121),(R Z4154 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4182 u14 14),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1036,(R Z5958 u71 71),Z1036,Z1036⟩,⟨(R u104 (R u72 Z2046 72) 104),(R Z7066 u71 71),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z298 u102 102),Z4722,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1206,Z6390,Z1206,Z1206⟩,⟨(R u101 Z2322 101),Z7264,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3251⟩,⟨⟨(R u44 Z583 44),(R Z5069 u14 14),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1421 91),Z6759,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u57 Z2490 57),(R (R Z7518 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3384⟩,⟨⟨Z787,Z5457,Z787,Z787⟩,⟨(R u91 Z1591 91),Z6923,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2833,(R (R Z7837 u52 52) u116 116),Z2833,Z2833⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4258,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1098 21),Z6068,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u98 Z2160 98),(R Z7112 u71 71),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z3132 121)⟩,⟨⟨Z406,Z4923,Z406,Z406⟩,⟨(R u72 Z1237 72),Z6584,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2374,(R (R Z7316 u52 52) u116 116),Z2374,Z2374⟩,Z3272⟩,⟨⟨Z666,(R Z5127 u14 14),Z666,Z666⟩,⟨(R Z1494 u85 85),Z6800,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u98 Z2586 98),Z7638,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3463⟩,⟨⟨Z819,Z5521,Z819,Z819⟩,⟨Z1644,Z6971,Z1644,Z1644⟩,Z2863,Z3817⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4406,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1115,(R Z6151 u71 71),Z1115,Z1115⟩,⟨(R u44 Z2226 44),(R Z7166 u71 71),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3175⟩,⟨⟨(R Z484 u14 14),Z4962,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1307,Z6684,Z1307,Z1307⟩,⟨Z2415,(R (R Z7388 u52 52) u116 116),Z2415,Z2415⟩,Z3295⟩,⟨⟨Z710,(R Z5192 u14 14),Z710,Z710⟩,⟨(R Z1524 u14 14),Z6837,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R u101 Z2738 101),Z7681,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3524⟩,⟨⟨Z911,Z5636,Z911,Z911⟩,⟨(R u36 Z1773 36),Z7006,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u121 Z2932 121),Z3880⟩⟩,⟨⟨⟨Z149,Z4550,Z149,Z149⟩,⟨Z1148,Z6224,Z1148,Z1148⟩,⟨(R u44 Z2242 44),Z7201,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3204⟩,⟨⟨(R u91 Z541 91),Z5034,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1383 91),Z6729,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2442 44),(R (R Z7440 u52 52) u116 116),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3314⟩,⟨⟨Z733,Z5420,Z733,Z733⟩,⟨Z1546,(R (R Z6878 u52 52) u116 116),Z1546,Z1546⟩,⟨Z2790,(R (R Z7783 u52 52) u116 116),Z2790,Z2790⟩,Z3589⟩,⟨⟨(R u91 Z967 91),Z5793,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1903 101),Z7036,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2950 57),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4198,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1041 u116 116),Z5984,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u121 Z2096 121),(R Z7071 u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4905 u14 14),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1214,(R (R Z6478 u52 52) u116 116),Z1214,Z1214⟩,⟨Z2341,(R (R Z7283 u52 52) u116 116),Z2341,Z2341⟩,Z3259⟩,⟨⟨(R Z614 u108 108),(R Z5081 u14 14),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1425 91),Z6763,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2523 121),(R (R Z7535 u52 52) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3390⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z5478,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u91 Z1598 91),Z6929,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2840,(R (R Z7843 u52 52) u116 116),Z2840,Z2840⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4314,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1102 21),Z6090,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2166 u108 108),(R Z7116 u71 71),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u65 Z434 65),Z4928,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1242,(R (R Z6588 u52 52) u116 116),Z1242,Z1242⟩,⟨(R Z2380 u102 102),(R (R Z7339 u52 52) u116 116),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3276⟩,⟨⟨Z698,(R Z5137 u14 14),Z698,Z698⟩,⟨(R Z1499 u85 85),Z6804,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2632,Z7654,Z2632,Z2632⟩,Z3475⟩,⟨⟨(R u72 Z823 72),Z5539,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1654,(R (R Z6978 u52 52) u116 116),Z1654,Z1654⟩,(R u104 Z2888 104),Z3830⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4423,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1136,(R Z6162 u71 71),Z1136,Z1136⟩,⟨(R u44 Z2230 44),(R Z7171 u71 71),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3186⟩,⟨⟨Z496,Z4968,Z496,Z496⟩,⟨Z1345,(R (R Z6696 u52 52) u116 116),Z1345,Z1345⟩,⟨Z2427,(R (R Z7393 u52 52) u116 116),Z2427,Z2427⟩,Z3299⟩,⟨⟨Z716,Z5261,Z716,Z716⟩,⟨Z1530,Z6853,Z1530,Z1530⟩,⟨Z2764,Z7686,Z2764,Z2764⟩,Z3548⟩,⟨⟨Z924,Z5729,Z924,Z924⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z7023 u52 52) u116 116),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u121 Z2936 121),Z3899⟩⟩,⟨⟨⟨Z181,Z4622,Z181,Z181⟩,⟨Z1157,(R (R Z6278 u52 52) u116 116),Z1157,Z1157⟩,⟨(R u37 Z2278 37),Z7229,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3208⟩,⟨⟨(R u91 Z550 91),Z5040,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1388 91),(R Z6734 u71 71),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2451,(R (R Z7479 u52 52) u116 116),Z2451,Z2451⟩,Z3339⟩,⟨⟨Z751,Z5429,Z751,Z751⟩,⟨Z1552,Z6882,Z1552,Z1552⟩,⟨(R Z2800 u102 102),(R (R Z7787 u52 52) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3614⟩,⟨⟨(R u91 Z980 91),Z5820,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1970 37),(R Z7048 u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2973 121),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4218,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z6014 u52 52) u116 116),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z2112 u97 97),(R Z7079 u71 71),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u72 Z393 72),(R Z4910 u14 14),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R Z1224 u8 8),Z6490,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R Z7287 u52 52) u116 116),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,Z3264⟩,⟨⟨Z618,(R Z5091 u14 14),Z618,Z618⟩,⟨(R u91 Z1429 91),(R (R Z6775 u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2541,Z7555,Z2541,Z2541⟩,Z3417⟩,⟨⟨Z806,Z5493,Z806,Z806⟩,⟨Z1622,(R (R Z6942 u52 52) u116 116),Z1622,Z1622⟩,⟨Z2853,Z7848,Z2853,Z2853⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4354,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1106,Z6098,Z1106,Z1106⟩,⟨Z2211,(R Z7126 u71 71),Z2211,Z2211⟩,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z450 65),Z4935,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1249,(R (R Z6659 u52 52) u116 116),Z1249,Z1249⟩,⟨Z2390,(R (R Z7349 u52 52) u116 116),Z2390,Z2390⟩,Z3281⟩,⟨⟨Z702,(R Z5146 u14 14),Z702,Z702⟩,⟨Z1504,Z6824,Z1504,Z1504⟩,⟨(R Z2644 u116 116),Z7659,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3495⟩,⟨⟨(R Z878 u85 85),Z5578,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1658,Z6983,Z1658,Z1658⟩,(R u104 Z2899 104),Z3860⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4498,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,Z6190,Z1140,Z1140⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R Z7184 u52 52) u116 116),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,Z3194⟩,⟨⟨Z501,Z4989,Z501,Z501⟩,⟨Z1357,Z6712,Z1357,Z1357⟩,⟨Z2432,Z7400,Z2432,Z2432⟩,Z3303⟩,⟨⟨Z720,Z5289,Z720,Z720⟩,⟨Z1536,(R (R Z6870 u52 52) u116 116),Z1536,Z1536⟩,⟨(R Z2778 u38 38),Z7703,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3564⟩,⟨⟨Z931,Z5737,Z931,Z931⟩,⟨(R u37 Z1880 37),(R (R Z7027 u52 52) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2940 121),Z4054⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4642,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1167,(R (R Z6334 u52 52) u116 116),Z1167,Z1167⟩,⟨(R u101 Z2304 101),Z7236,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3219⟩,⟨⟨(R u91 Z558 91),Z5054,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1392 91),(R Z6745 u71 71),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2465,Z7487,Z2465,Z2465⟩,Z3353⟩,⟨⟨(R Z771 u71 71),Z5436,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u27 Z1559 27),Z6908,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2805 u102 102),(R (R Z7791 u52 52) u116 116),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3620⟩,⟨⟨Z995,Z5849,Z995,Z995⟩,⟨(R u37 Z1974 37),(R Z7053 u71 71),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2977 121),(R Z4138 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4242,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6038,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u44 Z2130 44),(R Z7084 u71 71),(R u44 Z2130 44),(R u44 Z2130 44)⟩,Z3105⟩,⟨⟨(R u104 (R u72 Z397 72) 104),(R Z4917 u14 14),(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨Z1231,Z6512,Z1231,Z1231⟩,⟨Z2365,Z7291,Z2365,Z2365⟩,Z3268⟩,⟨⟨(R (R Z642 u5 5) u14 14),(R Z5111 u14 14),(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨Z1470,(R (R Z6789 u52 52) u116 116),Z1470,Z1470⟩,⟨Z2574,(R (R Z7561 u52 52) u116 116),Z2574,Z2574⟩,Z3445⟩,⟨⟨(R u72 Z812 72),Z5509,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1628,Z6954,Z1628,Z1628⟩,⟨Z2857,Z7852,Z2857,Z2857⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4374,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1110,(R Z6111 u71 71),Z1110,Z1110⟩,⟨(R Z2220 u108 108),(R Z7158 u71 71),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3166⟩,⟨⟨Z475,Z4955,Z475,Z475⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6668,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2406,Z7367,Z2406,Z2406⟩,Z3291⟩,⟨⟨Z706,(R Z5176 u14 14),Z706,Z706⟩,⟨Z1511,Z6828,Z1511,Z1511⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7676,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3512⟩,⟨⟨Z898,Z5591,Z898,Z898⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z6990,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,(R Z2907 u116 116),Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4526,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1144 u85 85),(R (R Z6217 u52 52) u116 116),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z7193,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,Z3200⟩,⟨⟨Z509,Z5026,Z509,Z509⟩,⟨(R u91 Z1379 91),Z6720,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2436 44),Z7429,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3309⟩,⟨⟨Z726,Z5337,Z726,Z726⟩,⟨Z1542,(R (R Z6874 u52 52) u116 116),Z1542,Z1542⟩,⟨Z2783,(R (R Z7727 u52 52) u116 116),Z2783,Z2783⟩,Z3572⟩,⟨⟨Z936,Z5750,Z936,Z936⟩,⟨(R u101 Z1896 101),(R (R Z7032 u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2944 121),Z4066⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4670,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1199 u71 71),(R (R Z6385 u52 52) u116 116),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u101 Z2313 101),Z7260,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3239⟩,⟨⟨(R u44 Z574 44),(R Z5062 u14 14),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1398 27),Z6752,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u104 Z2475 104),(R (R Z7508 u52 52) u116 116),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3376⟩,⟨⟨(R Z776 u71 71),Z5450,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1584 91),Z6915,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2817,Z7795,Z2817,Z2817⟩,Z3670⟩,⟨⟨(R Z1013 u52 52),Z5869,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1995 101),(R Z7062 u71 71),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2981 121),(R Z4158 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25839 ok25839)
