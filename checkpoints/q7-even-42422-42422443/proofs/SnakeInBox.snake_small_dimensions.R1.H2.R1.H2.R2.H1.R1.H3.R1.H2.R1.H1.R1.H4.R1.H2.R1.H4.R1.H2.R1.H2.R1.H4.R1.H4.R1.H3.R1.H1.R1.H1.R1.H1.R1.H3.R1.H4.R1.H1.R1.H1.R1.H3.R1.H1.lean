import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s41232 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 120958090969136) (lf 57349)) (node (lf 128105521225897) (lf 138554572824700) (lf 128105521225897) (lf 128105521225897)) (node (lf 1459221260487139394) (lf 1117024664285020260) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9150666052579048063144) (lf 6936696422425988169736) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 112711552966797) (lf 3293521) (lf 8707755012281399296048) (lf 112711552966797)) (node (lf 106114751783081) (lf 116561118134336) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449731143) (lf 10335182874) (lf 7449731143) (lf 7449731143)) (node (lf 141303419363565) (lf 8117261023746805940236) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 88520954929289) (lf 3211649) (lf 990900775981645894) (lf 88520954929289)) (node (lf 12953526425) (lf 6862999529118679597084) (lf 12953526425) (lf 12953526425)) (node (lf 14832853203) (lf 15570231400) (lf 14832853203) (lf 14832853203)) (node (lf 2039929) (lf 1044912086343991308) (lf 2039929) (lf 2039929))) (node (node (lf 10805829787) (lf 131954482970668) (lf 10805829787) (lf 10805829787)) (node (lf 9298023808194401697964) (lf 1035937877001551916) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13134604255219359170628) (lf 1153030368271532102) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 141304358985919) (lf 8560280126788628873242) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1335431) (lf 3408175) (lf 13153992772) (lf 1335431)) (node (lf 1342130966965354530) (lf 13423050780) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 12027736550504384708614) (lf 806229004821676040) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846282987) (lf 129751499767816) (lf 16846282987) (lf 16846282987))) (node (node (lf 1237139) (lf 3514795) (lf 7305793462074738245692) (lf 1237139)) (node (lf 417811) (lf 16107864148) (lf 417811) (lf 417811)) (node (lf 14698602707) (lf 98416626221082) (lf 14698602707) (lf 14698602707)) (node (lf 1007667) (lf 9445453618654073847820) (lf 1007667) (lf 1007667))) (node (node (lf 120407194837147) (lf 14362894422) (lf 129749620605008) (lf 120407194837147)) (node (lf 1126004373065261234) (lf 1080981568782778396) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218715) (lf 98418102501424) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114833147) (lf 8560009910810986151962) (lf 17114833147) (lf 17114833147))) (node (node (lf 1297071879269629976) (lf 878307492936286266) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 12953575583) (lf 9298023806540972556346) (lf 12953575583) (lf 12953575583)) (node (lf 61029942616135) (lf 130849870561360) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002353) (lf 129753110380576) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1105927) (lf 3359035) (lf 15570108496) (lf 1105927)) (node (lf 130304812884109) (lf 98967589650476) (lf 130304812884109) (lf 130304812884109)) (node (lf 127556839325832) (lf 1112516660436992008) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104396091565) (lf 8117450172732132589576) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14295670937) (lf 3244397) (lf 1044938474623057980) (lf 14295670937)) (node (lf 93696104730989123072213014) (lf 17047617662) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832804037) (lf 1112496870838009888) (lf 14832804037) (lf 14832804037)) (node (lf 1728691) (lf 8117360102938608271372) (lf 1728691) (lf 1728691))) (node (node (lf 51131384602653) (lf 1135014318682636312) (lf 1153052355081388126) (lf 51131384602653)) (node (lf 35738221977629) (lf 1080958479843557416) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298154428528259072156) (lf 1112510066856788028) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 68727329366109) (lf 7305703371390492999706) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1008911880453062808) (lf 116561655914580) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115691421873) (lf 131955624050772) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076843046387410583718) (lf 130849266450483) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9482770506746634698944) (lf 882793493264105504) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1188972293469052932) (lf 3162439) (lf 140753327095916) (lf 1188972293469052932)) (node (lf 16040583343) (lf 15033860148) (lf 16040583343) (lf 16040583343)) (node (lf 1794243) (lf 882803942651101196) (lf 1794243) (lf 1794243)) (node (lf 13503584176538181550126) (lf 8560280116893024223240) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14429642899) (lf 3252619) (lf 8560280149878373056580) (lf 14429642899)) (node (lf 1515577) (lf 1080981568514342936) (lf 1515577) (lf 1515577)) (node (lf 8120885273) (lf 12617441340) (lf 8120885273) (lf 8120885273)) (node (lf 16712114389) (lf 891789697402585100) (lf 16712114389) (lf 16712114389))) (node (node (lf 14832378013) (lf 954870334661230632) (lf 14832378013) (lf 14832378013)) (node (lf 103916399665309) (lf 1080990365681238056) (lf 103916399665309) (lf 103916399665309)) (node (lf 15504023779) (lf 1062957276212330564) (lf 15504023779) (lf 15504023779)) (node (lf 141304224522429) (lf 8117450182627737239578) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11745419399) (lf 1117010368419266646) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545776) (lf 1135030265627770964) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136905372803303) (lf 630578720930889736) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178765) (lf 1153009474127659040) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155655) (lf 3277089) (lf 130853695766576) (lf 155655)) (node (lf 1044936280432255142) (lf 1144052856904466556) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 117111747322053) (lf 1144050660901109880) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925227) (lf 720650713478463496) (lf 1925227) (lf 1925227))) (node (node (lf 112161730035853) (lf 3277145) (lf 1044931877553176624) (lf 112161730035853)) (node (lf 132503030833321) (lf 16107700288) (lf 132503030833321) (lf 132503030833321)) (node (lf 1958095) (lf 846761396367941658) (lf 1958095) (lf 1958095)) (node (lf 141303419363505) (lf 8781343810401557757964) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 101715631349897) (lf 10469531676) (lf 1062958370959114310) (lf 101715631349897)) (node (lf 16711622809) (lf 7084387479601361141788) (lf 16711622809) (lf 16711622809)) (node (lf 16846119067) (lf 16577822828) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315284712) (lf 8707908114877520871436) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10671579287) (lf 878304193596047406) (lf 10671579287) (lf 10671579287)) (node (lf 9298023808193998979228) (lf 9150539918246993887276) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307497681093) (lf 135804450734160) (lf 130307497681093) (lf 130307497681093)) (node (lf 9445881521099734106302) (lf 1062934181703303194) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597603) (lf 3244337) (lf 129755526299716) (lf 1597603)) (node (lf 3288702989) (lf 94568603549726) (lf 3288702989) (lf 3288702989)) (node (lf 7896134315035445444742) (lf 16577003528) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 59930565189677) (lf 7305703361494888349704) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 14161240211) (lf 3539301) (lf 8707746011679214305340) (lf 14161240211)) (node (lf 1466515) (lf 15302656100) (lf 1466515) (lf 1466515)) (node (lf 1744981) (lf 1071955127940530202) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 108861046964236) (lf 2007267) (lf 2007267))) (node (node (lf 981886983952629915) (lf 1966147) (lf 1071984262045827152) (lf 981886983952629915)) (node (lf 1548349) (lf 1080990364875931676) (lf 1548349) (lf 1548349)) (node (lf 139103322218709) (lf 96763331895344) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816747) (lf 96767358402586) (lf 17114816747) (lf 17114816747))) (node (node (lf 123705863954589) (lf 1116999922454822970) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325179) (lf 131954818678848) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798886) (lf 140754065293392) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224751841) (lf 792721500716531744) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 10134560903) (lf 3309885) (lf 14764720220) (lf 10134560903)) (node (lf 1062952877965025420) (lf 15033794604) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 876623) (lf 1153057303420731400) (lf 876623) (lf 876623)) (node (lf 9298240007368016167084) (lf 9445615746041636225032) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 954862087250788484) (lf 3211631) (lf 8117459212916736180292) (lf 954862087250788484)) (node (lf 1515671) (lf 6346436649659320827928) (lf 1515671) (lf 1515671)) (node (lf 1761367) (lf 990879885126164512) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 7231970430594467725324) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805813403) (lf 123155771842588) (lf 10805813403) (lf 10805813403)) (node (lf 68723839311901) (lf 1008911880922071080) (lf 68723839311901) (lf 68723839311901)) (node (lf 12913288357382577635406) (lf 1071960077420576828) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 114852675792889672658288700) (lf 8560081968405024210970) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15235080355) (lf 126457260564582) (lf 15235080355) (lf 15235080355)) (node (lf 141300197744817) (lf 136354475868280) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500755045) (lf 1153049059969204328) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195139) (lf 8707745996286051516448) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110512261243017) (lf 3293511) (lf 846773493277622320) (lf 110512261243017)) (node (lf 35737416622125) (lf 136351522422836) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832738501) (lf 98415686582284) (lf 14832738501) (lf 14832738501)) (node (lf 132507192058031) (lf 1062924286098653192) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7895918115861830975622) (lf 3449251) (lf 1044942872669569092) (lf 7895918115861830975622)) (node (lf 8120639541) (lf 1117024659184746520) (lf 8120639541) (lf 8120639541)) (node (lf 189124053745688) (lf 16577511494) (lf 189124053745688) (lf 189124053745688)) (node (lf 16980549813) (lf 8707754992490189996044) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684861581) (lf 131954482937896) (lf 12684861581) (lf 12684861581)) (node (lf 139100906021021) (lf 6862999537914772619308) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504007331) (lf 1153057307447263300) (lf 15504007331) (lf 15504007331)) (node (lf 139104127525053) (lf 9445615755937240875034) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1384489) (lf 16107962563) (lf 1384489) (lf 1384489)) (node (lf 9445602263833815416992) (lf 1144046260975550548) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 136904835915945) (lf 9445363544462503018504) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293453) (lf 1062937480238186528) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548883) (lf 3457321) (lf 12617121852) (lf 548883)) (node (lf 1044936280432255112) (lf 13423018008) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 8412634141899923931268) (lf 135800423866400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8255299691) (lf 96766150443016) (lf 8255299691) (lf 8255299691))) (node (node (lf 13892968607) (lf 3277149) (lf 8560280138883256778800) (lf 13892968607)) (node (lf 1080961229026328744) (lf 14362935382) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 22549241934) (lf 891797393312735258) (lf 22549241934) (lf 22549241934)) (node (lf 141303419314353) (lf 6936696424625011425292) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 50031738724379) (lf 13087637548) (lf 8781713137456840015942) (lf 50031738724379)) (node (lf 4094124059) (lf 9297996768450533867548) (lf 4094124059) (lf 4094124059)) (node (lf 68725718605853) (lf 17181335680) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315186360) (lf 9445795892225754628108) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 18144022470681) (lf 1116999921649516590) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592287) (lf 1135039059036438572) (lf 4362592287) (lf 4362592287)) (node (lf 134706081079493) (lf 127550328799283) (lf 134706081079493) (lf 134706081079493)) (node (lf 2105473) (lf 96767761055776) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 120959567364166) (lf 4630585349)) (node (lf 7315234829) (lf 102265856147496) (lf 7315234829) (lf 7315234829)) (node (lf 128106595147973) (lf 1112496869227397128) (lf 128106595147973) (lf 128106595147973)) (node (lf 1639378441399517228) (lf 7231970428395444469768) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 12147990675) (lf 3457383) (lf 8117459208518689669180) (lf 12147990675)) (node (lf 12685090997) (lf 16913268860) (lf 12685090997) (lf 12685090997)) (node (lf 6241820741) (lf 12013797408) (lf 6241820741) (lf 6241820741)) (node (lf 2023651) (lf 127552744914956) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236557) (lf 17047249022) (lf 1153052355081388112) (lf 18143888236557)) (node (lf 68723839311931) (lf 6346436652957855711262) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053717709) (lf 1112519961656279088) (lf 139103053717709) (lf 139103053717709)) (node (lf 16846119099) (lf 10335420442) (lf 16846119099) (lf 16846119099))) (node (node (lf 106113677893785) (lf 963877535526600768) (lf 106113677893785) (lf 106113677893785)) (node (lf 1581121) (lf 131956429291584) (lf 1581121) (lf 1581121)) (node (lf 128108608643239) (lf 135804450750556) (lf 128108608643239) (lf 128108608643239)) (node (lf 141304224555201) (lf 8781442900588476366880) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1368199) (lf 3522881) (lf 140752253354076) (lf 1368199)) (node (lf 3288719399) (lf 98967723868206) (lf 3288719399) (lf 3288719399)) (node (lf 1486246157188972610) (lf 1112477078286237708) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9298240007367613317292) (lf 8707754990291166740488) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2080579607) (lf 3309935) (lf 8781541999571487998020) (lf 2080579607)) (node (lf 1466519) (lf 9150359763266782461976) (lf 1466519) (lf 1466519)) (node (lf 52232641470535) (lf 1044923081459916832) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566549) (lf 8781496932788888633356) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537361549) (lf 109964250300446) (lf 10537361549) (lf 10537361549)) (node (lf 95507501207548606221221916) (lf 131954818482216) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 141302345474209) (lf 135802840023108) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224768189) (lf 7305757414586021543962) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 6912548903) (lf 139651400097918) (lf 6912548903) (lf 6912548903)) (node (lf 106115557105825) (lf 1144039663100477540) (lf 106115557105825) (lf 106115557105825)) (node (lf 1621361843598311524) (lf 5682227753418909384712) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3547567) (lf 891800693458386976) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379454317793297612932) (lf 3244363) (lf 882802290296651824) (lf 7379454317793297612932)) (node (lf 11215908654132681343016) (lf 13423296570) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832738445) (lf 98415686696972) (lf 14832738445) (lf 14832738445)) (node (lf 140203773452463) (lf 9445795890026731372552) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1677910025) (lf 3219847) (lf 8781713136357328388164) (lf 1677910025)) (node (lf 3825541145) (lf 1080956280014962716) (lf 3825541145) (lf 3825541145)) (node (lf 6241869907) (lf 2023504) (lf 6241869907) (lf 6241869907)) (node (lf 991351) (lf 76972122832908) (lf 991351) (lf 991351))) (node (node (lf 8117414157133615939724) (lf 878297596391964716) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557073053) (lf 7084387488397454164012) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930162520133) (lf 990900781685899334) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445872513899808129212) (lf 8707755000186771390490) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 57728185999369) (lf 131956697751652) (lf 57728185999369) (lf 57728185999369)) (node (lf 680003) (lf 1080990368768245846) (lf 680003) (lf 680003)) (node (lf 136904835899593) (lf 7231817306008113594376) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162395) (lf 9445777888822361391136) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 129754989428796) (lf 1204357)) (node (lf 7181131821) (lf 94568469331996) (lf 7181131821) (lf 7181131821)) (node (lf 56630687948871) (lf 135804450734131) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040960235) (lf 9127460872) (lf 16040960235) (lf 16040960235))) (node (node (lf 13825851550) (lf 3211615) (lf 1062946276331208752) (lf 13825851550)) (node (lf 1466419) (lf 1966280) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 990890334647713818) (lf 6107603027) (lf 6107603027)) (node (lf 1153054011731804336) (lf 720652912501719052) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10404369013426366930962) (lf 13087752250) (lf 1062970465587003472) (lf 10404369013426366930962)) (node (lf 94905178124558541550665754) (lf 123158725361692) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1567320846287716380) (lf 882803945067020336) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8389615675) (lf 6936696432321592819738) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625612834976808796184) (lf 123158390014004) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523341883) (lf 7084387492795500675124) (lf 8523341883) (lf 8523341883)) (node (lf 1099005867797004484) (lf 129754385449040) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 70926889590849) (lf 10738073632) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 130855172161606) (lf 13221568645)) (node (lf 59927477723149) (lf 125355600674856) (lf 59927477723149) (lf 59927477723149)) (node (lf 127556839325892) (lf 135798813491208) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104127639781) (lf 8707709954294892953608) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 12147990681) (lf 3228009) (lf 990895278423507004) (lf 12147990681)) (node (lf 466983) (lf 138553766936676) (lf 466983) (lf 466983)) (node (lf 121510330785989) (lf 846764694902824992) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056403) (lf 6936768482219049484300) (lf 2056403) (lf 2056403))) (node (node (lf 51129237069837) (lf 123155503407128) (lf 8781713149551467921500) (lf 51129237069837)) (node (lf 33539064438813) (lf 6862963506918730334248) (lf 33539064438813) (lf 33539064438813)) (node (lf 9298167940976811344076) (lf 891816085010481203) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 68727732019293) (lf 129752707727386) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 864779649745649816) (lf 131954483134528) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 70922862567457) (lf 1080990367291850816) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407143526599) (lf 1071977664975962163) (lf 131407143526599) (lf 131407143526599)) (node (lf 141303419248833) (lf 8560136014899087638560) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1122313) (lf 3227973) (lf 17180917854) (lf 1122313)) (node (lf 11879702695) (lf 15033810990) (lf 11879702695) (lf 11879702695)) (node (lf 1925325) (lf 16577036300) (lf 1925325) (lf 1925325)) (node (lf 69826438291503) (lf 1062924286098538504) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671562903) (lf 3424627) (lf 1062957271447371844) (lf 10671562903)) (node (lf 1368215) (lf 123158725328920) (lf 1368215) (lf 1368215)) (node (lf 1108003719927611542) (lf 12013928496) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852433461) (lf 882782499087351820) (lf 7852433461) (lf 7852433461))) (node (node (lf 121506572230797) (lf 878300894658461736) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187757) (lf 1117015864165466152) (lf 106115557187757) (lf 106115557187757)) (node (lf 17181712544) (lf 107764152778820) (lf 17181712544) (lf 17181712544)) (node (lf 141304224719085) (lf 8707709964190497603610) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11342766215) (lf 1135023667417153620) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695665) (lf 138554572865660) (lf 141300197695665) (lf 141300197695665)) (node (lf 132506789404901) (lf 7231754255613330292744) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227913) (lf 87967239110688) (lf 3227913) (lf 3227913)))) (node (node (node (lf 147336437276676) (lf 3178833) (lf 891809488611885104) (lf 147336437276676)) (node (lf 1369129474381414440) (lf 16107651130) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5436465223) (lf 1071955127001006092) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762365821102) (lf 6493947545257412608012) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3825410057) (lf 3473789) (lf 1044943972181082182) (lf 3825410057)) (node (lf 12416622761) (lf 1008900885000323100) (lf 12416622761) (lf 12416622761)) (node (lf 8255168603) (lf 1466462) (lf 8255168603) (lf 8255168603)) (node (lf 2040055) (lf 1152998479011381260) (lf 2040055) (lf 2040055))) (node (node (lf 52229017165851) (lf 963877534184423468) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100905971885) (lf 9298023798844391161900) (lf 139100905971885) (lf 139100905971885)) (node (lf 64328745918533) (lf 1062958375723958342) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023726687) (lf 1062934181703188506) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 97318121824393) (lf 1117019164512288870) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728707) (lf 138554573062268) (lf 1728707) (lf 1728707)) (node (lf 136905372803241) (lf 693629115714191368) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326235) (lf 103365904662576) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 11811930160) (lf 155653)) (node (lf 128104984289417) (lf 139654084452478) (lf 128104984289417) (lf 128104984289417)) (node (lf 1459212463387459588) (lf 1117024664419237990) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8855486620552901755048) (lf 7305631303900850290696) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 94568470126724) (lf 3342673) (lf 8781541988576371720240) (lf 94568470126724)) (node (lf 132503030849705) (lf 117660629778496) (lf 132503030849705) (lf 132503030849705)) (node (lf 7449862223) (lf 12013748250) (lf 7449862223) (lf 7449862223)) (node (lf 132507192107185) (lf 693631314737446924) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10805780617) (lf 3277185) (lf 8707854103567829532742) (lf 10805780617)) (node (lf 16711688377) (lf 7084360458003596869660) (lf 16711688377) (lf 16711688377)) (node (lf 16846135515) (lf 16577790056) (lf 16846135515) (lf 16846135515)) (node (lf 8658034793) (lf 1062926485121908748) (lf 8658034793) (lf 8658034793))) (node (node (lf 105014166282395) (lf 1116999921515298860) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808194401697948) (lf 131954818514988) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13134604257418583777348) (lf 1153057307581481030) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 141304358887615) (lf 8707854079378573721626) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597575) (lf 3440943) (lf 120959433146436) (lf 1597575)) (node (lf 1342130966965370914) (lf 15033663516) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 98531217821735768159698950) (lf 720650710592782344) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1126030764565946594) (lf 130851011411976) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1269907) (lf 3375461) (lf 8117450201319434911804) (lf 1269907)) (node (lf 1482931) (lf 15034138710) (lf 1482931) (lf 1482931)) (node (lf 14430134419) (lf 135800021565466) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 96766418878476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073901723) (lf 1835203) (lf 130849266450512) (lf 120409073901723)) (node (lf 9224227824150620029082) (lf 131956428996636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766869) (lf 990888681219186736) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599019) (lf 8707583863400931000346) (lf 16980599019) (lf 16980599019))) (node (node (lf 1297071879269613592) (lf 109964250529850) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 17114341567) (lf 131954818629690) (lf 17114341567) (lf 17114341567)) (node (lf 57731273252903) (lf 135805658841168) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304359002337) (lf 130852622024736) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2617319431) (lf 3440955) (lf 15838576720) (lf 2617319431)) (node (lf 103365905588364) (lf 102266124582956) (lf 103365905588364) (lf 103365905588364)) (node (lf 127556839309448) (lf 1062947927477813256) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104127590605) (lf 882780300064096264) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 810733705035399300) (lf 3260781) (lf 1062952873400975420) (lf 810733705035399300)) (node (lf 1515699) (lf 138555109113976) (lf 1515699) (lf 1515699)) (node (lf 16443482325) (lf 891800691847618592) (lf 16443482325) (lf 16443482325)) (node (lf 9224480056518695862450) (lf 792710506539778060) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51131384569869) (lf 878294296783290396) (lf 8781713156148537688168) (lf 51131384569869)) (node (lf 68723839311925) (lf 9150359772062875484200) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298167940976408625308) (lf 103360401735731) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 68726792364093) (lf 792718202181648410) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1335331) (lf 117661167542358) (lf 1335331) (lf 1335331)) (node (lf 106115691421857) (lf 123159665246294) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870068535266164902) (lf 130853897093214) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9482770504547611443392) (lf 8117450185926272122912) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 110511187370119) (lf 3211591) (lf 140753461313646) (lf 110511187370119)) (node (lf 1071961176731410598) (lf 125356405981236) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1925315) (lf 1112496869495832588) (lf 1925315) (lf 1925315)) (node (lf 140203907735787) (lf 8707854069482969071624) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671546503) (lf 3375481) (lf 8707854102468317904964) (lf 10671546503)) (node (lf 4362543157) (lf 131956428963864) (lf 4362543157) (lf 4362543157)) (node (lf 8120868889) (lf 13154803780) (lf 8120868889) (lf 8120868889)) (node (lf 16712114357) (lf 8117459182130410602508) (lf 16712114357) (lf 16712114357))) (node (node (lf 103914654638221) (lf 123158389915688) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021045) (lf 1117024660258488360) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772459235) (lf 1071964475467087940) (lf 15772459235) (lf 15772459235)) (node (lf 139104664527069) (lf 882790195668746266) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15503581351) (lf 1135024766928781398) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545760) (lf 1080990368634028116) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132506789404873) (lf 8559919828922833928200) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195149) (lf 8560280130087163756576) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286727) (lf 3326241) (lf 140749300564016) (lf 286727)) (node (lf 1044931881915957384) (lf 98966247473176) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 125908377215173) (lf 1144052859924365436) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449976939) (lf 8707583853505326350344) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828892453707908) (lf 3178845) (lf 1062946276331094064) (lf 918828892453707908)) (node (lf 132504104607917) (lf 136352327729216) (lf 132504104607917) (lf 132504104607917)) (node (lf 22549241934) (lf 1112492472388780058) (lf 22549241934) (lf 22549241934)) (node (lf 141303419347177) (lf 9445426597056309575692) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 828750302635278472) (lf 13087506460) (lf 1071965570348073030) (lf 828750302635278472)) (node (lf 9150449853405299277976) (lf 900822190524940316) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1126020867820241050) (lf 15972810803) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 9445854497302812360888) (lf 8781695091172493295628) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12819095707) (lf 878307492130979886) (lf 12819095707) (lf 12819095707)) (node (lf 1564735) (lf 9150548925446248644652) (lf 1564735) (lf 1564735)) (node (lf 134706081112293) (lf 6308888627) (lf 134706081112293) (lf 134706081112293)) (node (lf 1153061709118619838) (lf 1071941381092261914) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 873787397950718084) (lf 3260721) (lf 130855037943876) (lf 873787397950718084)) (node (lf 7315267629) (lf 15033679902) (lf 7315267629) (lf 7315267629)) (node (lf 8486430125394151096454) (lf 806241099449761800) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68726792478765) (lf 792708306576998408) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10537345171) (lf 3359079) (lf 8781532987974186729532) (lf 10537345171)) (node (lf 1387141674337476658) (lf 15436873830) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 6241820755) (lf 1112519960179884058) (lf 6241820755) (lf 6241820755)) (node (lf 2007251) (lf 9395896332) (lf 2007251) (lf 2007251))) (node (node (lf 981886983818403986) (lf 1966275) (lf 1153049056546455632) (lf 981886983818403986)) (node (lf 35738222026805) (lf 1117024659453181980) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890928797) (lf 98418102616112) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816731) (lf 103364428267546) (lf 17114816731) (lf 17114816731))) (node (node (lf 106113677910169) (lf 1135014320964337722) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819226783) (lf 1008922877649125440) (lf 12819226783) (lf 12819226783)) (node (lf 108203214755541699262988326) (lf 120952588042291) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304224751809) (lf 8117360113933724549152) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 127558113624156) (lf 11208302727)) (node (lf 129754989961356) (lf 125355869110316) (lf 129754989961356) (lf 129754989961356)) (node (lf 745539) (lf 806229005090111500) (lf 745539) (lf 745539)) (node (lf 8855504637150434525356) (lf 891787498379329544) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954862087519223940) (lf 3244399) (lf 891820484667686980) (lf 954862087519223940)) (node (lf 2023609) (lf 900814493674995736) (lf 2023609) (lf 2023609)) (node (lf 6376054867) (lf 990890335050367008) (lf 6376054867) (lf 6376054867)) (node (lf 8121131093) (lf 7305757406889440149516) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521223397517) (lf 1116999920441557020) (lf 88521223397517) (lf 88521223397517)) (node (lf 33538661785629) (lf 123158725460008) (lf 33538661785629) (lf 33538661785629)) (node (lf 12913148743045081579550) (lf 891820490371940420) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 114852565098911132447113276) (lf 8707655920994969059354) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 124256760676515) (lf 16107765955) (lf 124256760676515) (lf 124256760676515)) (node (lf 141300197744801) (lf 1035953272043389028) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731273498665) (lf 1153057309863182440) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227907) (lf 8781532972581023940640) (lf 3227907) (lf 3227907)))) (node (node (node (lf 756688309476966532) (lf 3342663) (lf 7305793455477668479024) (lf 756688309476966532)) (node (lf 35737416622121) (lf 138550545711156) (lf 35737416622121) (lf 35737416622121)) (node (lf 15906480325) (lf 135799081926668) (lf 15906480325) (lf 15906480325)) (node (lf 140203907735759) (lf 1071931485487611912) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1253401) (lf 3473785) (lf 1062957271447486532) (lf 1253401)) (node (lf 4362543145) (lf 1008893188418813980) (lf 4362543145) (lf 4362543145)) (node (lf 189124053729304) (lf 655411) (lf 189124053729304) (lf 189124053729304)) (node (lf 16443547861) (lf 8781541968785162420236) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832345229) (lf 1116999921246863400) (lf 14832345229) (lf 14832345229)) (node (lf 106115557138605) (lf 7084360466799689891884) (lf 106115557138605) (lf 106115557138605)) (node (lf 15772442787) (lf 108857020432435) (lf 15772442787) (lf 15772442787)) (node (lf 9445872513900345131228) (lf 891797393983979546) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 26940786663433) (lf 136354475827320) (lf 26940786663433) (lf 26940786663433)) (node (lf 1597507) (lf 1035951073959657558) (lf 1597507) (lf 1597507)) (node (lf 136905372803301) (lf 5903651732698609958920) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326221) (lf 1071944679627145248) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548899) (lf 3522857) (lf 120958896275516) (lf 548899)) (node (lf 3959808045) (lf 15033630744) (lf 3959808045) (lf 3959808045)) (node (lf 8412670170696942895236) (lf 2023475) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 909419) (lf 103363220307976) (lf 909419) (lf 909419))) (node (node (lf 11678236806) (lf 3293533) (lf 8707854091473201627184) (lf 11678236806)) (node (lf 1080969475564880044) (lf 1835208) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 22549241934) (lf 891811142845382682) (lf 22549241934) (lf 22549241934)) (node (lf 1153054011731837160) (lf 7231844329804901122060) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10404224882845128286226) (lf 13087653934) (lf 9445795924111591833670) (lf 10404224882845128286226)) (node (lf 4228341787) (lf 1008911880116764700) (lf 4228341787) (lf 4228341787)) (node (lf 68725718556701) (lf 17181892736) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056315) (lf 9445804899425009385484) (lf 2056315) (lf 2056315))) (node (node (lf 35736342749213) (lf 1135014320159031342) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523358271) (lf 1026930677881012270) (lf 8523358271) (lf 8523358271)) (node (lf 9003074085041039229124) (lf 127555362160720) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70927023841401) (lf 103364830920736) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4630618117) (lf 3473717) (lf 13288325190) (lf 4630618117)) (node (lf 33538393350157) (lf 105564391079976) (lf 33538393350157) (lf 33538393350157)) (node (lf 110514274869385) (lf 891811141637423112) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788191944845590572) (lf 7305757404690416893960) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14295474323) (lf 3539303) (lf 891816086621175868) (lf 14295474323)) (node (lf 16443220149) (lf 17047486590) (lf 16443220149) (lf 16443220149)) (node (lf 7852499029) (lf 10738393120) (lf 7852499029) (lf 7852499029)) (node (lf 2023635) (lf 129751768203276) (lf 2023635) (lf 2023635))) (node (node (lf 33537319477275) (lf 878300893584719896) (lf 1044956066809102428) (lf 33537319477275)) (node (lf 33539064504365) (lf 1080980469405351966) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510330736797) (lf 1153018270220443696) (lf 121510330736797) (lf 121510330736797)) (node (lf 9372081034554964132026) (lf 120956614574106) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123705863938201) (lf 123158390112320) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738356162593) (lf 1117015865776078912) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777095) (lf 1112516666074136668) (lf 131407277777095) (lf 131407277777095)) (node (lf 141303956250849) (lf 7231970441589584003104) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1630343) (lf 3547567) (lf 15570108510) (lf 1630343)) (node (lf 4228259887) (lf 102266258800686) (lf 4228259887) (lf 4228259887)) (node (lf 1695949) (lf 9395658764) (lf 1695949) (lf 1695949)) (node (lf 1957999) (lf 8781541966586139164680) (lf 1957999) (lf 1957999))) (node (node (lf 5838675991) (lf 3482023) (lf 9445624786226239815748) (lf 5838675991)) (node (lf 1564839) (lf 1008905282778464280) (lf 1564839) (lf 1564839)) (node (lf 118211661586583) (lf 1044933530578911264) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566517) (lf 7305793435686459179020) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684861595) (lf 1116999920575774750) (lf 12684861595) (lf 12684861595)) (node (lf 95509714830349899919687724) (lf 1117002670025932840) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 17181712604) (lf 990899676335603763) (lf 17181712604) (lf 17181712604)) (node (lf 139105067180253) (lf 8117414153830718210074) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6912598055) (lf 123159530987604) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728433) (lf 131956832010342) (lf 141300197728433) (lf 141300197728433)) (node (lf 1621353597059760168) (lf 5903588682303826657288) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3383707) (lf 8781541979780278698016) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900812294652502150) (lf 3260747) (lf 8560172052492199690288) (lf 900812294652502150)) (node (lf 1369121227842879528) (lf 15033909306) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15906480269) (lf 135799082041356) (lf 15906480269) (lf 15906480269)) (node (lf 9372026984762366017742) (lf 9445804897225986129928) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 31338296188937) (lf 3375485) (lf 9445804930211334963268) (lf 31338296188937)) (node (lf 8120639529) (lf 6641602571436743295004) (lf 8120639529) (lf 8120639529)) (node (lf 8255152219) (lf 14764703795) (lf 8255152219) (lf 8255152219)) (node (lf 1040503) (lf 1044912086343876620) (lf 1040503) (lf 1040503))) (node (node (lf 1302559) (lf 878300894926897196) (lf 1302559) (lf 1302559)) (node (lf 139101174472877) (lf 1080966176693501996) (lf 139101174472877) (lf 139101174472877)) (node (lf 64328745951333) (lf 1112510067527876678) (lf 64328745951333) (lf 64328745951333)) (node (lf 9335178535360133824700) (lf 990876586591518746) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10920724719606218145800) (lf 1135032463510175844) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 811075) (lf 1117024663345496150) (lf 811075) (lf 811075)) (node (lf 136904835899561) (lf 7305604282303086018568) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195163) (lf 8781713116566119088160) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 130854501072956) (lf 1335429)) (node (lf 1342104577880981538) (lf 98966515908636) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 12027736550504854511682) (lf 135805658841139) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906726115) (lf 120955406614536) (lf 15906726115) (lf 15906726115))) (node (node (lf 113261375897734) (lf 3244383) (lf 1071953475720167472) (lf 113261375897734)) (node (lf 434227) (lf 16644636792) (lf 434227) (lf 434227)) (node (lf 6107619411) (lf 990876588403556378) (lf 6107619411) (lf 6107619411)) (node (lf 1153054011597586608) (lf 8560009903114404757516) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10404369013426501148690) (lf 13087801408) (lf 1071977664975962192) (lf 10404369013426501148690)) (node (lf 105016045559963) (lf 1026930676673052700) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492372788973043740) (lf 1112496871911751728) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8523833451) (lf 7231844337501482516506) (lf 8523833451) (lf 8523833451))) (node (node (lf 1297054836638056472) (lf 131954483036212) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 8523341855) (lf 1080966177230372916) (lf 8523341855) (lf 8523341855)) (node (lf 1099008066820260036) (lf 129750358917200) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1729453183866994808) (lf 120957017227296) (lf 1729453183866994808) (lf 1729453183866994808)))) (node (node (node (lf 1155205) (lf 3424567) (lf 140750776959046) (lf 1155205)) (node (lf 103915728511117) (lf 16107503656) (lf 103915728511117) (lf 103915728511117)) (node (lf 110514207752328) (lf 990890333439754248) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104127639725) (lf 8781496930589865377800) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295474329) (lf 3309929) (lf 8560280145480326545468) (lf 14295474329)) (node (lf 516147) (lf 16108011622) (lf 516147) (lf 516147)) (node (lf 14832804051) (lf 846775146974248992) (lf 14832804051) (lf 14832804051)) (node (lf 2056371) (lf 7231916387398939181068) (lf 2056371) (lf 2056371))) (node (node (lf 51131384569883) (lf 123158389784600) (lf 1071984262045827166) (lf 51131384569883)) (node (lf 68723570860077) (lf 7084324435803647606824) (lf 68723570860077) (lf 68723570860077)) (node (lf 8265136760400524181660) (lf 891816092325429308) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889492573) (lf 130852219371546) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1008894837821505688) (lf 1116999922857476160) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 70922862469153) (lf 1117024661869101120) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407143297191) (lf 1071977669606621276) (lf 131407143297191) (lf 131407143297191)) (node (lf 9482770506747171700960) (lf 8707709967489032486944) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1188963496369373188) (lf 3260741) (lf 129757942218856) (lf 1188963496369373188)) (node (lf 12819243183) (lf 102266661453876) (lf 12819243183) (lf 12819243183)) (node (lf 1695939) (lf 806241099718197260) (lf 1695939) (lf 1695939)) (node (lf 13503584176538450182222) (lf 1071931485487497224) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10268893319) (lf 3473779) (lf 1071964470836330564) (lf 10268893319)) (node (lf 2023591) (lf 1008922874964770840) (lf 2023591) (lf 2023591)) (node (lf 135254360244374) (lf 16577331248) (lf 135254360244374) (lf 135254360244374)) (node (lf 112434676557187076642734132) (lf 8707745985290935238668) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 121508719730843) (lf 878304193193394216) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187741) (lf 1135030262674980904) (lf 106115557187741) (lf 106115557187741)) (node (lf 140752589652128) (lf 135802840137796) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304224719069) (lf 8781496940485470027802) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15503532199) (lf 123159665205334) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695649) (lf 1008923978502946900) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835916005) (lf 7305541231908302716936) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260681) (lf 1044923081460154400) (lf 3260681) (lf 3260681)))) (node (node (node (lf 147337511018500) (lf 3211601) (lf 8117459201921619902512) (lf 147337511018500)) (node (lf 97318524526761) (lf 136351925076026) (lf 97318524526761) (lf 97318524526761)) (node (lf 6376005711) (lf 1112519959240359948) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762097385646) (lf 6936669403027247153164) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10330428900450345598984) (lf 3539325) (lf 1062958370958999622) (lf 10330428900450345598984)) (node (lf 12416622745) (lf 1080958479038251036) (lf 12416622745) (lf 12416622745)) (node (lf 6376087579) (lf 2023518) (lf 6376087579) (lf 6376087579)) (node (lf 2089207) (lf 990868890144440332) (lf 2089207) (lf 2089207))) (node (node (lf 52228882915351) (lf 123156845584428) (lf 52228882915351) (lf 52228882915351)) (node (lf 139100905971869) (lf 963880282963492908) (lf 139100905971869) (lf 139100905971869)) (node (lf 107598678076773038304280644) (lf 1112518863621029958) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 115457138711704186634747966) (lf 1071941381092147226) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 128104984289447) (lf 1135033563021803622) (lf 128104984289447) (lf 128104984289447)) (node (lf 1859779) (lf 139654084690046) (lf 1859779) (lf 1859779)) (node (lf 132506789159081) (lf 8707556831907562078216) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375389) (lf 107763951239216) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 286725) (lf 3211553) (lf 127555160834096) (lf 286725)) (node (lf 128105521160329) (lf 1135043458626453624) (lf 128105521160329) (lf 128105521160329)) (node (lf 1459221259480481796) (lf 1135039062928752742) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9150666052579047833768) (lf 720650712538939400) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 112160656171140) (lf 3211609) (lf 990888681219424304) (lf 112160656171140)) (node (lf 132504104607919) (lf 15033958464) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040714439) (lf 792718200235491354) (lf 16040714439) (lf 16040714439)) (node (lf 141303419363561) (lf 8559982881516640485388) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12416458905) (lf 3309953) (lf 8781641079862801956934) (lf 12416458905)) (node (lf 12416524441) (lf 1008905283046899740) (lf 12416524441) (lf 12416524441)) (node (lf 14832853147) (lf 15838576691) (lf 14832853147) (lf 14832853147)) (node (lf 113643749955258445950943288) (lf 1071933684510867468) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805829783) (lf 1135014320024813612) (lf 10805829783) (lf 10805829783)) (node (lf 9298023808194401632412) (lf 1117002670294368300) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307766132963) (lf 120952453726259) (lf 130307766132963) (lf 130307766132963)) (node (lf 140204578824383) (lf 8781641055673546145818) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1335443) (lf 3178801) (lf 13154107460) (lf 1335443)) (node (lf 1417261) (lf 16107405340) (lf 1417261) (lf 1417261)) (node (lf 127008023044231) (lf 12013600776) (lf 127008023044231) (lf 127008023044231)) (node (lf 1941613) (lf 140746616209416) (lf 1941613) (lf 1941613))) (node (node (lf 1728659) (lf 3391845) (lf 882808887366418492) (lf 1728659)) (node (lf 1532083) (lf 126458199326806) (lf 1532083) (lf 1532083)) (node (lf 14698569875) (lf 1062947928685772826) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 103363488743436) (lf 2023669) (lf 2023669))) (node (node (lf 837756402579759250) (lf 15302418532) (lf 140746079060048) (lf 837756402579759250)) (node (lf 1126003273486450842) (lf 1117015863360159772) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053766813) (lf 990890336124108848) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599003) (lf 8781370839695903424538) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521357631641) (lf 123158390063162) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325103) (lf 1080980471284400186) (lf 12819325103) (lf 12819325103)) (node (lf 61029808365639) (lf 140746078945331) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304358904033) (lf 140748226822176) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 15972810832) (lf 4764803079)) (node (lf 129754989985965) (lf 105564659515436) (lf 129754989985965) (lf 129754989985965)) (node (lf 647235) (lf 1071955126732570632) (lf 647235) (lf 647235)) (node (lf 139104127590573) (lf 8560172030501967134728) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954848893111255172) (lf 3309933) (lf 8707908141265799938108) (lf 954848893111255172)) (node (lf 1564857) (lf 139654620758136) (lf 1564857) (lf 1564857)) (node (lf 16443416773) (lf 87966299349024) (lf 16443416773) (lf 16443416773)) (node (lf 2007157) (lf 8707655913298387664908) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020239958042) (lf 878297595318222876) (lf 9445795942803289505896) (lf 10478164998020239958042)) (node (lf 35738221912093) (lf 1008908582387138600) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825364451415) (lf 1044938474622779443) (lf 69825364451415) (lf 69825364451415)) (node (lf 114852675792889672658419804) (lf 8117360110635189665818) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 319523) (lf 15034024131) (lf 319523) (lf 319523)) (node (lf 141300197744829) (lf 1035945575461994582) (lf 141300197744829) (lf 141300197744829)) (node (lf 9076870067985174806694) (lf 140749501890654) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9482761497348356702400) (lf 882793494203629600) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 110511187370117) (lf 3227975) (lf 7231970450385677025328) (lf 110511187370117)) (node (lf 1450033) (lf 126455917625396) (lf 1450033) (lf 1450033)) (node (lf 1925339) (lf 891811141905858572) (lf 1925339) (lf 1925339)) (node (lf 132507192090799) (lf 8781641045777941495816) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14429708439) (lf 3408249) (lf 8781641078763290329156) (lf 14429708439)) (node (lf 3825639465) (lf 1117015863091724312) (lf 3825639465) (lf 3825639465)) (node (lf 189121772027928) (lf 16577495108) (lf 189121772027928) (lf 189121772027928)) (node (lf 16980549861) (lf 891789698342109196) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506840682637) (lf 1026927928699289640) (lf 121506840682637) (lf 121506840682637)) (node (lf 103916399599773) (lf 1135039058768003112) (lf 103916399599773) (lf 103916399599773)) (node (lf 15369789603) (lf 1112519962998456388) (lf 15369789603) (lf 15369789603)) (node (lf 139104664527037) (lf 8707745992987516633114) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15503515783) (lf 125359359549540) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595480224) (lf 1117024663211278420) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 132506789404841) (lf 8707493781512778776584) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244301) (lf 8707854082677108604960) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548871) (lf 3375401) (lf 107764756545596) (lf 548871)) (node (lf 1044936279962468488) (lf 102264782405656) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8412670172896167502018) (lf 98415686901772) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 893035) (lf 8781370829800298774536) (lf 893035) (lf 893035))) (node (node (lf 11745353863) (lf 3195229) (lf 1071953475720052784) (lf 11745353863)) (node (lf 864788446912544936) (lf 138551351017536) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 22549241934) (lf 882803943590625306) (lf 22549241934) (lf 22549241934)) (node (lf 132507057856689) (lf 87970325725196) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269787) (lf 13087522846) (lf 1153030364848701510) (lf 1269787)) (node (lf 1531963) (lf 1008908581581832220) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 15973376110) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284664) (lf 9445777877827245113356) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 855771900802187414) (lf 109964250431534) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4362592315) (lf 131956429127724) (lf 4362592315) (lf 4362592315)) (node (lf 130307766132933) (lf 12013256784) (lf 130307766132933) (lf 130307766132933)) (node (lf 1153061708850118846) (lf 8707908122574102265882) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1089541) (lf 3309873) (lf 140750642741316) (lf 1089541)) (node (lf 4094009357) (lf 94569274638376) (lf 4094009357) (lf 4094009357)) (node (lf 8486466154191170060422) (lf 846775145363636232) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1639378441399517284) (lf 8117360100739585015816) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 12147957907) (lf 3408231) (lf 9445615774628938547260) (lf 12147957907)) (node (lf 11363716799950966136882) (lf 1966304) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5704933445) (lf 1153006175592538138) (lf 5704933445) (lf 5704933445)) (node (lf 2007219) (lf 120955675049996) (lf 2007219) (lf 2007219))) (node (node (lf 981886983952621714) (lf 16644595832) (lf 1071986461069115472) (lf 981886983952621714)) (node (lf 35738222026797) (lf 1135039057962696732) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218701) (lf 135801497960496) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114816699) (lf 107762474844186) (lf 17114816699) (lf 17114816699))) (node (node (lf 123705863954585) (lf 1144021520219095098) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325167) (lf 1008923977160769600) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777123) (lf 120958292312156) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224686305) (lf 792721501656055840) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 129757136912476) (lf 13355786375)) (node (lf 1062952877965025420) (lf 16107536428) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 876611) (lf 1112473779751305228) (lf 876611) (lf 876611)) (node (lf 9298240007368015970476) (lf 8117459179931387346952) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954862087519273092) (lf 3260783) (lf 8560181070686570725444) (lf 954862087519273092)) (node (lf 1564851) (lf 7822194189957278826520) (lf 1564851) (lf 1564851)) (node (lf 5839151175) (lf 1112510064977739808) (lf 5839151175) (lf 5839151175)) (node (lf 8121131061) (lf 8117414146134136815628) (lf 8121131061) (lf 8121131061))) (node (node (lf 103914654638235) (lf 1135014318951071772) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570810925) (lf 1026930677478359080) (lf 68723570810925) (lf 68723570810925)) (node (lf 12913288357382577569822) (lf 1112497972765573188) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 114852675792886373586534460) (lf 8781442897289941483546) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1368103) (lf 136352865214584) (lf 1368103) (lf 1368103)) (node (lf 106115557171377) (lf 131956697792612) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500754985) (lf 1071986465699643500) (lf 66527500754985) (lf 66527500754985)) (node (lf 3252619) (lf 9445615759235775758368) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900803497552822404) (lf 3162443) (lf 882802289357127728) (lf 900803497552822404)) (node (lf 35737416605737) (lf 139650057355316) (lf 35737416605737) (lf 35737416605737)) (node (lf 13758931085) (lf 990890333708189708) (lf 13758931085) (lf 13758931085)) (node (lf 140203907735727) (lf 9445777875628221857800) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 18143619768329) (lf 3539321) (lf 1071964470836445252) (lf 18143619768329)) (node (lf 4362543129) (lf 1080950782456741916) (lf 4362543129) (lf 4362543129)) (node (lf 1794139) (lf 1466448) (lf 1794139) (lf 1794139)) (node (lf 16443547829) (lf 9445624755439914237964) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832607389) (lf 1135014319756378152) (lf 14832607389) (lf 14832607389)) (node (lf 106115557138589) (lf 1080962878158569516) (lf 106115557138589) (lf 106115557138589)) (node (lf 8634112179769926238370) (lf 108863664291910) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445872513900345131196) (lf 8117459189826991996954) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 57727112241161) (lf 138553499082876) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 131956429471830) (lf 565315) (lf 565315)) (node (lf 132506789388489) (lf 84671522357256) (lf 132506789388489) (lf 132506789388489)) (node (lf 3358995) (lf 1153009474127773728) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 9518817198302440767492) (lf 3162411) (lf 12617236540) (lf 9518817198302440767492)) (node (lf 7181033517) (lf 16107372568) (lf 7181033517) (lf 7181033517)) (node (lf 8412670172895966150788) (lf 135801497608240) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876643) (lf 107761266884616) (lf 876643) (lf 876643))) (node (node (lf 13825720454) (lf 3342685) (lf 8781641067768174051376) (lf 13825720454)) (node (lf 1080969475564880040) (lf 15302459492) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 2752593) (lf 84667764465690) (lf 2752593) (lf 2752593)) (node (lf 1085498367919587504) (lf 720652911562194956) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10404368998033204142098) (lf 13087703092) (lf 120952588042320) (lf 10404368998033204142098)) (node (lf 8254906427) (lf 9298023790048298139676) (lf 8254906427) (lf 8254906427)) (node (lf 1567320846287716436) (lf 846773490995847216) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 8523849851) (lf 87971265249306) (lf 8523849851) (lf 8523849851))) (node (node (lf 35736342749209) (lf 1144021519413788718) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228341807) (lf 131954818531374) (lf 4228341807) (lf 4228341807)) (node (lf 1099008067021611234) (lf 135805256138832) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023841345) (lf 107762877497376) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9463472261) (lf 3522869) (lf 127556637229126) (lf 9463472261)) (node (lf 59927477755949) (lf 13423149096) (lf 59927477755949) (lf 59927477755949)) (node (lf 128106595147913) (lf 74772159815688) (lf 128106595147913) (lf 128106595147913)) (node (lf 1639378441399468076) (lf 8117414143935113560072) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 14295670931) (lf 3178857) (lf 8707755018878469062716) (lf 14295670931)) (node (lf 1098981675520925874) (lf 16107995236) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 7852433477) (lf 16577200160) (lf 7852433477) (lf 7852433477)) (node (lf 2023603) (lf 130851279847436) (lf 2023603) (lf 2023603))) (node (node (lf 51129505521691) (lf 878307490654584856) (lf 1062970465587019868) (lf 51129505521691)) (node (lf 33539064504349) (lf 1080981568916996126) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053717661) (lf 882808893070671932) (lf 139103053717661) (lf 139103053717661)) (node (lf 2072701) (lf 10335535130) (lf 2072701) (lf 2072701))) (node (node (lf 123708011454621) (lf 1026927930309902400) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738221944865) (lf 1135030264285593664) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407277777063) (lf 1062970470351863900) (lf 131407277777063) (lf 131407277777063)) (node (lf 141303956250817) (lf 7305757417884556427296) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 15838576734) (lf 13355901063)) (node (lf 7449485359) (lf 13423198254) (lf 7449485359) (lf 7449485359)) (node (lf 1679555) (lf 12013633548) (lf 1679555) (lf 1679555)) (node (lf 69826438324327) (lf 990866690986868744) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5838725143) (lf 3359091) (lf 990899676335702084) (lf 5838725143)) (node (lf 1564823) (lf 1008911879848329240) (lf 1564823) (lf 1564823)) (node (lf 135254360342726) (lf 1071944679626792992) (lf 135254360342726) (lf 135254360342726)) (node (lf 7852564565) (lf 882782498147827724) (lf 7852564565) (lf 7852564565))) (node (node (lf 14832345243) (lf 1135014319085289502) (lf 14832345243) (lf 14832345243)) (node (lf 95509714816837451367415836) (lf 1080980470076440616) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15101296800) (lf 990899678147739716) (lf 15101296800) (lf 15101296800)) (node (lf 139105067180221) (lf 846761398649716762) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11342766243) (lf 131955624009812) (lf 11342766243) (lf 11342766243)) (node (lf 141300197728417) (lf 1117019164847833190) (lf 141300197728417) (lf 141300197728417)) (node (lf 1621361843598311464) (lf 76974940848136) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3178761) (lf 9445624766435030515744) (lf 3178761) (lf 3178761)))) (node (node (node (lf 900812294652502148) (lf 3293515) (lf 8707746005082144538672) (lf 900812294652502148)) (node (lf 1369129474381430828) (lf 125356808634426) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1062970472097415308) (lf 1044933529236733964) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9372026984762366017710) (lf 5903651734897633214476) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2214797321) (lf 3391869) (lf 990900775847329862) (lf 2214797321)) (node (lf 8120639513) (lf 6862963500321660567580) (lf 8120639513) (lf 8120639513)) (node (lf 6241869851) (lf 14765416540) (lf 6241869851) (lf 6241869851)) (node (lf 974951) (lf 1062926485121794060) (lf 974951) (lf 974951))) (node (node (lf 18144022454295) (lf 878304193461829676) (lf 18144022454295) (lf 18144022454295)) (node (lf 139101174472861) (lf 9297996777246626889772) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930430971973) (lf 108863664406598) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445872510601273245884) (lf 84668704227354) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10920940896786848227366) (lf 1144039662764933220) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1614019) (lf 1135033564967960678) (lf 1614019) (lf 1614019)) (node (lf 128108474212521) (lf 693629114774667272) (lf 128108474212521) (lf 128108474212521)) (node (lf 3277083) (lf 9445795903220870905888) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 140750105870396) (lf 1597573)) (node (lf 1342130966160048162) (lf 102265050841116) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 12027664488512300269574) (lf 806221308240166920) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846266603) (lf 9127575560) (lf 16846266603) (lf 16846266603))) (node (node (lf 1204243) (lf 3277151) (lf 8781695110963702595632) (lf 1204243)) (node (lf 483379) (lf 17047289982) (lf 483379) (lf 483379)) (node (lf 14430150867) (lf 1112510064575086618) (lf 14430150867) (lf 14430150867)) (node (lf 958563) (lf 8707583855704349605900) (lf 958563) (lf 958563))) (node (node (lf 87421711769747) (lf 1638595) (lf 1153042459476590672) (lf 87421711769747)) (node (lf 138001394393243) (lf 131954818383900) (lf 138001394393243) (lf 138001394393243)) (node (lf 1567320846287667228) (lf 1112497971423395888) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 8523833435) (lf 720660608143589402) (lf 8523833435) (lf 8523833435))) (node (node (lf 10625612834976808796184) (lf 1116999922052169780) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575611) (lf 9297996781644673400884) (lf 12953575611) (lf 12953575611)) (node (lf 1099008067021611204) (lf 135805524607056) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 1729453183866961984) (lf 10738188320) (lf 1729453183866961984) (lf 1729453183866961984)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 14764703824) (lf 13221601413)) (node (lf 130304812916909) (lf 138549740404776) (lf 130304812916909) (lf 130304812916909)) (node (lf 1044945627757707400) (lf 98415418261512) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104396091621) (lf 7305793433487435923464) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12147957893) (lf 3178861) (lf 8707854098070271393852) (lf 12147957893)) (node (lf 417831) (lf 16644964472) (lf 417831) (lf 417831)) (node (lf 14295916741) (lf 1112492472791433248) (lf 14295916741) (lf 14295916741)) (node (lf 1859795) (lf 7305703363693911605260) (lf 1859795) (lf 1859795))) (node (node (lf 33537319477261) (lf 131954482806808) (lf 1153049056546455646) (lf 33537319477261)) (node (lf 68723570860061) (lf 8412490009113151242280) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811344028) (lf 990895278289027123) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926889492541) (lf 140747824168986) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8265006124671624773784) (lf 1135014321366990912) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268288241712) (lf 1135039060378615872) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076870068535266394310) (lf 1153042459476590643) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 9482770506747171700928) (lf 8781496943784004911136) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1188972292462395396) (lf 3293509) (lf 130857453863016) (lf 1188972292462395396)) (node (lf 16040468655) (lf 105565196386356) (lf 16040468655) (lf 16040468655)) (node (lf 1794255) (lf 846775145632071692) (lf 1794255) (lf 1794255)) (node (lf 13503516619794991923246) (lf 1152996279988125704) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14429659287) (lf 3539315) (lf 1153029265336959044) (lf 14429659287)) (node (lf 2023575) (lf 1080980469002698776) (lf 2023575) (lf 2023575)) (node (lf 8120885333) (lf 12616958003) (lf 8120885333) (lf 8120885333)) (node (lf 16980582645) (lf 8781532961585907662860) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805813389) (lf 878307491728326696) (lf 10805813389) (lf 10805813389)) (node (lf 139101174472891) (lf 1144037461929738280) (lf 139101174472891) (lf 139101174472891)) (node (lf 6913040483) (lf 1044942877702815812) (lf 6913040483) (lf 6913040483)) (node (lf 141304224653533) (lf 7305793443383040573466) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11745419427) (lf 131955757334595) (lf 11745419427) (lf 11745419427)) (node (lf 141300197630113) (lf 1080981572540874836) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608659657) (lf 630578719991365640) (lf 128108608659657) (lf 128108608659657)) (node (lf 3293449) (lf 1062937480238071840) (lf 3293449) (lf 3293449)))) (node (node (node (lf 147337511141389) (lf 3244369) (lf 891809489551409200) (lf 147337511141389)) (node (lf 106114751783085) (lf 138550948364346) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449747535) (lf 1153019920293822476) (lf 7449747535) (lf 7449747535)) (node (lf 9372022478413690945710) (lf 7305604284502109274124) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10805780631) (lf 3359103) (lf 1071965570347958342) (lf 10805780631)) (node (lf 16711622837) (lf 9297933718055750565916) (lf 16711622837) (lf 16711622837)) (node (lf 6107586587) (lf 15570108467) (lf 6107586587) (lf 6107586587)) (node (lf 2023655) (lf 8560280119092047478796) (lf 2023655) (lf 2023655))) (node (node (lf 10551960982613844549654) (lf 123158389948460) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 139100905906333) (lf 123158725492780) (lf 139100905906333) (lf 139100905906333)) (node (lf 13134604257418583777378) (lf 1071965570347876403) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 115457138711704186634616894) (lf 1153006175592775706) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 128104447402121) (lf 1144040762276560998) (lf 128104447402121) (lf 128104447402121)) (node (lf 1613893) (lf 1144050659827368056) (lf 1613893) (lf 1613893)) (node (lf 136904835670185) (lf 8781343808202534502408) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490077) (lf 108863462883376) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 548869) (lf 3244321) (lf 129754184122416) (lf 548869)) (node (lf 828759099802173576) (lf 1144050657881211000) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 11953940565910645915652) (lf 1135043461646352504) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9150666052578913616040) (lf 8117288043145546956808) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 112161729912964) (lf 3227993) (lf 96763332132912) (lf 112161729912964)) (node (lf 106114751766697) (lf 125357211287616) (lf 106114751766697) (lf 106114751766697)) (node (lf 1695943) (lf 806241100657721370) (lf 1695943) (lf 1695943)) (node (lf 132507192074417) (lf 8707556834106585333772) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12416393353) (lf 13087473688) (lf 9445723866517553774662) (lf 12416393353)) (node (lf 16711622825) (lf 9297969746852769595420) (lf 16711622825) (lf 16711622825)) (node (lf 14698569883) (lf 15839158380) (lf 14698569883) (lf 14698569883)) (node (lf 141303956185273) (lf 1152998479011495948) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12819112095) (lf 1144021519279570988) (lf 12819112095) (lf 12819112095)) (node (lf 9298010295745849426076) (lf 7896161321232462676012) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 128108474425541) (lf 120958292295760) (lf 128108474425541) (lf 128108474425541)) (node (lf 1153061709118619886) (lf 1044919782925385754) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1597587) (lf 3211569) (lf 127556503011396) (lf 1597587)) (node (lf 4094042157) (lf 138548935098396) (lf 4094042157) (lf 4094042157)) (node (lf 8486466157489772093634) (lf 9127780360) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68726792478821) (lf 7231916385199915925512) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10403111059) (lf 3457381) (lf 8560172059089269456956) (lf 10403111059)) (node (lf 1466531) (lf 16107880534) (lf 1466531) (lf 1466531)) (node (lf 8043744303020015894674) (lf 1071941381091909658) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056437) (lf 107761535320076) (lf 2056437) (lf 2056437))) (node (node (lf 981871590655615122) (lf 15436636262) (lf 1062977062656868432) (lf 981871590655615122)) (node (lf 1126004372998078618) (lf 1144037461124431900) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709890928845) (lf 1112510066051481648) (lf 123709890928845) (lf 123709890928845)) (node (lf 16980598971) (lf 9445453626350655242266) (lf 16980598971) (lf 16980598971))) (node (node (lf 106113677910173) (lf 131954483085370) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325087) (lf 1135039059975962682) (lf 12819325087) (lf 12819325087)) (node (lf 61029808136231) (lf 140749501890640) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304358772929) (lf 7231916398394055458848) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1122439) (lf 3277117) (lf 17180917840) (lf 1122439)) (node (lf 129754184654988) (lf 13423181868) (lf 129754184654988) (lf 129754184654988)) (node (lf 745551) (lf 1153019920025387016) (lf 745551) (lf 745551)) (node (lf 9298240007368016167116) (lf 8781532959386884407304) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 954862087519273106) (lf 3342701) (lf 891820483728162884) (lf 954862087519273106)) (node (lf 1515687) (lf 139654889193596) (lf 1515687) (lf 1515687)) (node (lf 1098999269653364932) (lf 87968916832288) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389599349) (lf 8781442889593360089100) (lf 8389599349) (lf 8389599349))) (node (node (lf 10478164998020239958028) (lf 878307490923020316) (lf 9445804950002544263272) (lf 10478164998020239958028)) (node (lf 68723839311917) (lf 900825489865179176) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825364418591) (lf 1071960072789655603) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792889672658419772) (lf 792718203121172506) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 811043) (lf 125357748936804) (lf 811043) (lf 811043)) (node (lf 106115691323553) (lf 16107962568) (lf 106115691323553) (lf 106115691323553)) (node (lf 1908841) (lf 1153049056546455603) (lf 1908841) (lf 1908841)) (node (lf 3162371) (lf 8560172043696106668064) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110512261111941) (lf 3260743) (lf 8117414165925346115632) (lf 110512261111941)) (node (lf 26941189365801) (lf 16107601972) (lf 26941189365801) (lf 26941189365801)) (node (lf 1053962173398220994) (lf 1112497969007476748) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 140203907735783) (lf 9445723832432693313544) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429642887) (lf 3424633) (lf 9445723865418042146884) (lf 14429642887)) (node (lf 3825639449) (lf 1080990364607496216) (lf 3825639449) (lf 3825639449)) (node (lf 1549304248285167640) (lf 13289021510) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16980549845) (lf 8560181039900245147660) (lf 16980549845) (lf 16980549845))) (node (node (lf 121508719763613) (lf 1035935127954047016) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021037) (lf 1080959579623637036) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772475619) (lf 1153029268759904324) (lf 15772475619) (lf 15772475619)) (node (lf 139104664395965) (lf 8781532969282489057306) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8486285992611741450374) (lf 126458871177318) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933327044768) (lf 1135039061720793172) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835915977) (lf 8781280757807751200776) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260685) (lf 8781641058972081029152) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286739) (lf 3408169) (lf 108864268189756) (lf 286739)) (node (lf 8560118009301034123400) (lf 105563317338136) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7822338331541218279556) (lf 135800021213210) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449960547) (lf 9445453616455050592264) (lf 7449960547) (lf 7449960547))) (node (node (lf 13892968583) (lf 3244381) (lf 990888681353740336) (lf 13892968583)) (node (lf 8855301943827497320616) (lf 139650862661696) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 22549241934) (lf 1112496870435356698) (lf 22549241934) (lf 22549241934)) (node (lf 141303419347121) (lf 6493974566855176880140) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 32437673631771) (lf 13087604776) (lf 8781695123058330501190) (lf 32437673631771)) (node (lf 4228358203) (lf 1080966175619760156) (lf 4228358203) (lf 4228358203)) (node (lf 68725718605909) (lf 16577839214) (lf 68725718605909) (lf 68725718605909)) (node (lf 1121531563521933496) (lf 8781713105571002810380) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1318945) (lf 131954482987054) (lf 1318945) (lf 1318945)) (node (lf 4362592303) (lf 1117015864433901612) (lf 4362592303) (lf 4362592303)) (node (lf 134705812644037) (lf 16576659536) (lf 134705812644037) (lf 134705812644037)) (node (lf 1148555360443678910) (lf 8781713113267584204826) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 872488965) (lf 3375413) (lf 13288210502) (lf 872488965)) (node (lf 7315365933) (lf 98967321215016) (lf 7315365933) (lf 7315365933)) (node (lf 8486466157489704943750) (lf 882803942382665736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639370194860933164) (lf 8707655911099364409352) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14295441555) (lf 3424615) (lf 891816085681651772) (lf 14295441555)) (node (lf 1387172460663054386) (lf 16644833400) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 51132995625029) (lf 10737836064) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056439) (lf 9396011020) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 16913031292) (lf 1153051255569743952) (lf 1286173)) (node (lf 35738222026781) (lf 1144046257217454108) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218653) (lf 1071953475719815216) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250171) (lf 108861986488346) (lf 16846250171) (lf 16846250171))) (node (node (lf 123708011454623) (lf 109964250579008) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325151) (lf 1080981571198697536) (lf 17114325151) (lf 17114325151)) (node (lf 128108608643271) (lf 120954265780316) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224686273) (lf 8707655924293503942688) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1237127) (lf 3440961) (lf 130856648556636) (lf 1237127)) (node (lf 1433647) (lf 139649520484396) (lf 1433647) (lf 1433647)) (node (lf 876635) (lf 806232303625043980) (lf 876635) (lf 876635)) (node (lf 9298226494919463764140) (lf 891787499318853640) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 3285391) (lf 8707755023276515573828) (lf 1237015)) (node (lf 1466535) (lf 7895981166252251250712) (lf 1466535) (lf 1466535)) (node (lf 6376054855) (lf 87967238873120) (lf 6376054855) (lf 6376054855)) (node (lf 8389566565) (lf 8560136003903971360780) (lf 8389566565) (lf 8389566565))) (node (node (lf 121506840682651) (lf 878307491057238046) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570810909) (lf 1035937876733116456) (lf 68723570810909) (lf 68723570810909)) (node (lf 12913288357382309134366) (lf 107764152664132) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 141304224768237) (lf 7231970438291049119770) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 3154452519) (lf 138551888470140) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171361) (lf 1117018065336205412) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500738601) (lf 1153057310265835630) (lf 66527500738601) (lf 66527500738601)) (node (lf 3318163) (lf 891800692518862880) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900812293645844612) (lf 3195211) (lf 8117450194722365145136) (lf 900812293645844612)) (node (lf 11215908654132681343016) (lf 105565599039546) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15906611405) (lf 1112510063635562508) (lf 15906611405) (lf 15906611405)) (node (lf 131407411994799) (lf 8781713103371979554824) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214797335) (lf 3187075) (lf 1153029265337073732) (lf 2214797335)) (node (lf 8120705081) (lf 6346436651858344083484) (lf 8120705081) (lf 8120705081)) (node (lf 6376104027) (lf 974928) (lf 6376104027) (lf 6376104027)) (node (lf 16443416757) (lf 990868890010124300) (lf 16443416757) (lf 16443416757))) (node (node (lf 121508719730829) (lf 1144021519011135528) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472885) (lf 9297969755648862617644) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 135802974240838) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345000124) (lf 891797394923503642) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57727649128457) (lf 139653010710654) (lf 57727649128457) (lf 57727649128457)) (node (lf 581699) (lf 1117015867252473942) (lf 581699) (lf 581699)) (node (lf 132506789388457) (lf 6936669400828223897608) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375385) (lf 8707908125872637149216) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 127555966140476) (lf 1106053)) (node (lf 7181017123) (lf 138548666662936) (lf 7181017123) (lf 7181017123)) (node (lf 1630279) (lf 135802302988339) (lf 1630279) (lf 1630279)) (node (lf 1007723) (lf 108860778528776) (lf 1007723) (lf 1007723))) (node (node (lf 13825851526) (lf 3162463) (lf 1044931877553291312) (lf 13825851526)) (node (lf 1080969475564863656) (lf 15436677222) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 5839167571) (lf 990876586591281178) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731837104) (lf 8117288045344570212364) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10404369013426501156891) (lf 12482797626) (lf 1044956066809086032) (lf 10404369013426501156891)) (node (lf 8254873627) (lf 963880281889751068) (lf 8254873627) (lf 8254873627)) (node (lf 1567303803656110108) (lf 846775148047990832) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 8389615707) (lf 6493974574551758274586) (lf 8389615707) (lf 8389615707))) (node (node (lf 35736342732825) (lf 109964250480692) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228341791) (lf 1135030263077634094) (lf 4228341791) (lf 4228341791)) (node (lf 1062977070778040516) (lf 129749620490291) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 70927023808577) (lf 108862389141536) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1122437) (lf 3359031) (lf 129755660517446) (lf 1122437)) (node (lf 59926672416781) (lf 15033761832) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595131529) (lf 98415418146824) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091627) (lf 846751503045066760) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537345157) (lf 3211625) (lf 8781541995173441486908) (lf 10537345157)) (node (lf 466995) (lf 136354743648356) (lf 466995) (lf 466995)) (node (lf 64327672045637) (lf 792721498770374688) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056419) (lf 140746884644876) (lf 2056419) (lf 2056419))) (node (node (lf 33537051025421) (lf 109964250251288) (lf 1071977664975978588) (lf 33537051025421)) (node (lf 68723570860085) (lf 1135039058096914462) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053652125) (lf 1112496872717058108) (lf 139103053652125) (lf 139103053652125)) (node (lf 70926889607277) (lf 127553684439066) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 123708011454617) (lf 1035935129564659776) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862567473) (lf 1144037463540351040) (lf 70922862567473) (lf 70922862567473)) (node (lf 128108608413863) (lf 1112518865097424988) (lf 128108608413863) (lf 128108608413863)) (node (lf 141303956119745) (lf 8117414157129253093408) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 15972810846) (lf 13356032135)) (node (lf 11142328850567662002214) (lf 117659421818926) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1794253) (lf 9396215820) (lf 1794253) (lf 1794253)) (node (lf 69826438324271) (lf 74773099577352) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10268893331) (lf 3391859) (lf 107758448410692) (lf 10268893331)) (node (lf 2023615) (lf 1080969473886257176) (lf 2023615) (lf 2023615)) (node (lf 135254360342678) (lf 11811577904) (lf 135254360342678) (lf 135254360342678)) (node (lf 7852564533) (lf 8117450174931155845132) (lf 7852564533) (lf 7852564533))) (node (node (lf 103914386186381) (lf 878296496611885096) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187765) (lf 131956429094952) (lf 106115557187765) (lf 106115557187765)) (node (lf 140752589652128) (lf 1112510067393658948) (lf 140752589652128) (lf 140752589652128)) (node (lf 139105067049149) (lf 8560136011600552755226) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 11745435815) (lf 1117009268907638868) (lf 11745435815) (lf 11745435815)) (node (lf 106115288670369) (lf 136355549610104) (lf 106115288670369) (lf 106115288670369)) (node (lf 1621361843598295080) (lf 6936606350433440595976) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3211529) (lf 990879885126402080) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1155085) (lf 3342667) (lf 8781532981377116962864) (lf 1155085)) (node (lf 1369129474381430824) (lf 126456320278586) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1695823) (lf 1062947927746248716) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 84671790792716) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3825475609) (lf 3416479) (lf 108857960038470) (lf 3825475609)) (node (lf 12953526453) (lf 7084324429206577840156) (lf 12953526453) (lf 12953526453)) (node (lf 6376087635) (lf 16577691740) (lf 6376087635) (lf 6376087635)) (node (lf 974935) (lf 1071933684510752780) (lf 974935) (lf 974935))) (node (node (lf 34636831121435) (lf 878307491996762156) (lf 34636831121435) (lf 34636831121435)) (node (lf 103915996946589) (lf 1080969475228434476) (lf 103915996946589) (lf 103915996946589)) (node (lf 64328477483077) (lf 135802974355526) (lf 64328477483077) (lf 64328477483077)) (node (lf 2089087) (lf 1044919782925271066) (lf 2089087) (lf 2089087))) (node (node (lf 10920940896786378440712) (lf 131956831969382) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1630403) (lf 136355549806712) (lf 1630403) (lf 1630403)) (node (lf 136905372803273) (lf 8117261021547782684680) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293467) (lf 9445804910420125663264) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 108864805060676) (lf 1204359)) (node (lf 1342130966965370924) (lf 105563585773596) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 12027736546106338197510) (lf 1112466082901360648) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943843) (lf 127552476479496) (lf 16040943843) (lf 16040943843))) (node (node (lf 10109185075051814371347) (lf 3318163) (lf 8781713125362212110384) (lf 10109185075051814371347)) (node (lf 417827) (lf 15034122324) (lf 417827) (lf 417827)) (node (lf 14698586323) (lf 84668703989786) (lf 14698586323) (lf 14698586323)) (node (lf 958515) (lf 8781370831999322030092) (lf 958515) (lf 958515))) (node (node (lf 102815008792731) (lf 14228676692) (lf 127550328914000) (lf 102815008792731)) (node (lf 855787295844221082) (lf 1008923974744850460) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709890978005) (lf 96762392371248) (lf 123709890978005) (lf 123709890978005)) (node (lf 8523833403) (lf 8117288053041151606810) (lf 8523833403) (lf 8523833403))) (node (node (lf 1297071879269629980) (lf 1135014320561684532) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 12953575599) (lf 9298023803242437673012) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 130849266335795) (lf 1892455) (lf 1892455)) (node (lf 1729453183732744256) (lf 127554087092256) (lf 1729453183732744256) (lf 1729453183732744256)))) (node (node (node (lf 1613957) (lf 3522871) (lf 770128) (lf 1613957)) (node (lf 130304007577741) (lf 95669054717996) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044945627757707400) (lf 1044933528968298504) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057823917) (lf 882780299124572168) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14295441541) (lf 3195245) (lf 8781641074365243818044) (lf 14295441541)) (node (lf 417815) (lf 16913399932) (lf 417815) (lf 417815)) (node (lf 134705007206597) (lf 882803943993278496) (lf 134705007206597) (lf 134705007206597)) (node (lf 1859763) (lf 792710505600253964) (lf 1859763) (lf 1859763))) (node (node (lf 51129505521677) (lf 1116999920173121560) (lf 1071986461069115486) (lf 51129505521677)) (node (lf 35738221977645) (lf 8486276985408123666472) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298167940976811278492) (lf 990895284127760444) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889361469) (lf 7231916395095520575514) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1008911880453079196) (lf 1144021520621748288) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 96718788228421268288241696) (lf 1144046259633373248) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266394278) (lf 127550328913971) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9482770506747171569856) (lf 7305793446681575456800) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1188972293469052934) (lf 3342661) (lf 130857722298476) (lf 1188972293469052934)) (node (lf 16040452263) (lf 13423247412) (lf 16040452263) (lf 16040452263)) (node (lf 1925327) (lf 1112492471449255948) (lf 1925327) (lf 1925327)) (node (lf 13503584176538449985582) (lf 990866691121184776) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10671546515) (lf 3195253) (lf 990899676470018116) (lf 10671546515)) (node (lf 9076653869361316282518) (lf 1008923974476415000) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 5839167513) (lf 12617932860) (lf 5839167513) (lf 5839167513)) (node (lf 16712114405) (lf 9445615748240659480588) (lf 16712114405) (lf 16712114405))) (node (node (lf 12684894365) (lf 109964250382376) (lf 12684894365) (lf 12684894365)) (node (lf 103916399665325) (lf 1080989266169593896) (lf 103916399665325) (lf 103916399665325)) (node (lf 7181475939) (lf 1112516664463523908) (lf 7181475939) (lf 7181475939)) (node (lf 141304224653501) (lf 882790194729222170) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15503515811) (lf 131955758227542) (lf 15503515811) (lf 15503515811)) (node (lf 7121298999747529801888) (lf 1117015867118256212) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108608659625) (lf 8117197971152999383048) (lf 128108608659625) (lf 128108608659625)) (node (lf 3326217) (lf 1071944679627030560) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1206988891270258692) (lf 3260753) (lf 8560181059691454447664) (lf 1206988891270258692)) (node (lf 132503030849709) (lf 139650460008506) (lf 132503030849709) (lf 132503030849709)) (node (lf 6375989319) (lf 720660606197432346) (lf 6375989319) (lf 6375989319)) (node (lf 132507192107241) (lf 693631313797922828) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268893321) (lf 3383707) (lf 1153030364848586822) (lf 10268893321)) (node (lf 12953526441) (lf 1080959578549895196) (lf 12953526441) (lf 12953526441)) (node (lf 8255135771) (lf 15570722920) (lf 8255135771) (lf 8255135771)) (node (lf 2023639) (lf 8781641047976964751372) (lf 2023639) (lf 2023639))) (node (node (lf 88521357615255) (lf 1026927928967725100) (lf 88521357615255) (lf 88521357615255)) (node (lf 7084401006900703232156) (lf 1026930677746794540) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13134568226422340206660) (lf 1112519963132674118) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 141304358985967) (lf 990876586725834778) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 101716705222793) (lf 136355549569144) (lf 101716705222793) (lf 101716705222793)) (node (lf 55531042021381) (lf 1080990369707769956) (lf 55531042021381) (lf 55531042021381)) (node (lf 9150666052579048063176) (lf 87970057289736) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522845) (lf 11811815472) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p41232 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12a40b0853ca4f3093c10f4199a54211dc96892a108ee11ec7e88ee5076a49e409e87e90fc6227c478882d100a09d412780970132011c0b981991c9d4b467708fcf24f204f41da87e90fc6227c478882d100a09d41278fcf012e026402381730332392a967d2cd21fa120c87b52cd88fa11ec885529d84ea093c94e809aa59708ac31852c9804e119a963c0eb01894b1635486b70ee54b0e884925522014b062928466a57f1c9c19052bd87f61b0a95dc0f503454ac67e7814125614abe0a592af01094ae618083dea56f112494352b5a31e22f2959c10705bd4ac68d690f4a55f115c09352ad820601b2955cee5026e3dba954c24914994a9e1228088a4fb49f481752a59f9e04cc7b552a39ed64a0487a4847919e211a950c23504663ba294fc84b0fd54a760b9819ea5370eec0cf419981ea066294cc8cf10114a5e4138274a52b20544778824a52723c444652918276146226cc6ff09b14a3e1888a7ca51b49c4945c01701294a264619285a30a146293ed28524f94a1e188821ea50b089c11590b4a507050428c528181461dd293fc047012949f6224903724f718c445f88f124cd49e609e807ca4ef01f493ac7eb24e7212c4418494a4e311c40b28084a4df00bc03d526d892a49ae13c9269a48a2202933c87b0929499616786bf0b7d498e03c87e10fc623bc47887f10fae0454004805ca4c300bc02e525f813a03123fac8cf0fe9497613a8331043d496e1888116a4b30134219842aa4af492c03d52558e8608e40a1863122ba01f2929c631112748e4449525187960f6c16f524f88aa493615482a70055492e8ae8630a49348f48ab5195805e07bc8ca52478b6610c42155245913e20b2921c883112a12342238516a48308140838070a47f00fc23484c1081d48f60c2818705bd48ee0e89148a473227c462523788da022a91ac305021548ce07084d6a3bf1bec1d491de8f171bec3c5523186ce1c9c3b6431f854a0c7a43bc87708a148be1f68033091a100c916c85710f548ae019922980f6489e24692258fd6212c441484185fa030a18fc3a7063d1c3637c870c8ff7210447f87fb0289468e37c91a2a44701ec3f2805d244323843ec47118df20c0c2fb8710a43f1be4388521d91e222fa8bac6f922e9486e1849174a42f17e490b4319853a043c18c5219853a0c6247ec8ff11f9485e37c83070e1548560da83e4a427481c03d485791e2215a908d1b10809483e8af87e0a41b0fb4904c033241201e28d1c5fd2345482e1f6807b2413100c903c7eb1096217a902c89711de21e2428c85110a623ea901c8ff108117962f292029bd704e46f551fd8e4247f48fd520383b6170215ac6e505fe0a8c1b782b4a403161436151db8df20c1c8ed51ff875a19da8f9c6e523e547f6341876aa2cf07d41609167101920d631f824a8fa31f4441a42ad85360ab28fdc6fb0e421e1a408c8d3102147e6152872d064d239e47488e6a3ef1c843b651f59022234c47551f38c7a1db28f8cf93045a3a328f7c83111c947b60cd91eb8fc647a64788804a3cf1adc3b551e58fa22142458c8d31161478e37c86df23c20b1c38548d58df21b8c17e870a8fa71f4c46a86a2a3c315842e0483191ee20c28efc72d0f1520de3e98837058122ae47f88aaa3bb078c33485c2a3b71b7438551d98d760b7a8acc2a522b1475e15286fb0e5a1b0a8eac2a3056945663969158a3a7401c1188ea2a3a322ac47f880ca39f08c43068630a39b1c843c447758a0a049a3b8c7750d4e1dc28e5c6ff01ba127426b51c98df21b7c57251c78dca1dcc35b8594a38b0a9418f51c38df2470a56fc6e70ee5213616091671099167637c8ade8b2f1bf40ef85690b7d0fa62cb86a90b390f961f482c507c9470e18386e10e1d470616282d3041930265dd8c070f2a30228dfc0a3024d46f60b291bb807a02128dcc7a707461e2a8dbc15d117546d605d88bb807602121e4c3d907920b7a3e7c7cf117546ce8c4918b2363230442cc8e110b146be16983e0a35b11c401d816b010946ae1818710a353215c4788884a2ab00f48aa482384ae0b0441188e9107510ae1fb842aa34f1be48d151a5807a11b404351a3860e1c42331c6ff0cc6119c250872b09ae0b543c551a18d4e1ae4263519f81ba042a108c1db0b85082e10582c704212b96183870e95b72b6c572519d86121c4256fc3090e1d2b6e56f84dd15b5466e0f185610b7d466636f8708a32f03941d784d70d721e2a8cac07b04e6464e3f188f1104d464604a809700de01b407283ab060a456a8c7c8ef102946361f687e110aa100c254807f025e15028c5c3ed0aea00c420247cd80f61f943e68859080946262ba862ea30f1f9c8c2c8cf1121460e30c81cb03be077433b51818f9e20728bfc61908cd45f644f885ca2f7040c061481791e2205a8bcc04500b945de3098255043945d636e870ca2e7080c0375171860a08228b7c30107cd45b647b88d690c323bc430516b8c1a18ba8b4c2c1105e459e47f8836a2cb205447787e0a2c716845c047a3875e1c843d1516182020b7a8afc8ef0fe14576462889f0fd11e8e37d87a30f1502de05580b70055456e37e81db05bd45661d4832686470ea43968322a2af122404d515588da1042338c6fb0ce2454e0f185c4a2a3300c2e58b62a29f076c2df514d81ba135a8a5c20103f60b7a8a4c55d0b51) (q (ReplayFast.packedGroup 6 0x22223e5c8e10f95221e47088b890eb2384443486591c2219241cc8ef10711f1e47787c690e723bc44b46db91be1b6a351c8dd0d4521c646c86a290df236c351445190e61142436c87108a120f64378450907721d4228483990da1142160c83d05811fb641d82c08f9320e4160409f8fda027a00ac7c900291f2e3e580148f8f1f1c00a52338072104290dc6f924351c463da87108bcb1bf42f251e3894648ca8e6c6fb2399477637e91dc8bb7176c8f151e18dfa47828dcc6fb2371465e37d9196a33b1be48ce51998df246628d5c6f923552b9637c8ae4a3371bf48cd42118dfa0842217c3f7085d109e1fb84268f0f1bec3c34327854a0c9a192c2a506491e3e37d878e8f131bec3c444a787f2129a387c6f90e1d1c2e37c870a8e131be4384440f87ea103a3c6c6fb0f19170637e85c0a2a71bf48a945c58dfa17122dec6fd0b79453e37e914e8b7f1bf42df45c38dfa170a216c3f7085910a61fb84288adb0fec2b6440d87ea103220ac3f50829104e1fa841288230fd420841cb854e072a8a6c6ff2299135637f84d489af1bfc26b44db8dfe136a998c4892661499635a9264a39317cc8e4515587ea45529b6c4a90a75233632f854d119a2276467889ca6d71214233532b8a064caa9b4c70315794d5e081931103fe07e491e935703714d9e2678451083a21bc4788862a6cb114c22e853aa6c7096416f48d1913e23429b0c5870b1e1b0a9afc3f5088210429aec7790cbd48fe1fa923ea6b712249acc25d0ced4d5e91e83c705020b7c0278092a6ab058408181c08fc723c43f1534982064d223f1c7e326a5012e024804aa6a708c403d523f888248fa301c59f0c05012e02582dea6934d2406253518c16197a8b3d26100b60bc48b345d18b4217429a7c23100fd4d3647887e3269708c403e5349803e01aa8e8d1d103e94d1e8d8862ea68b11c40b29343806a02129a0c4df00b54cfe0198074a67b00bc03a533b87ea48fa3efc84b0fbd4ce63818bc8a37b11a48de4075a44e01e2039c073002e01d299bc7430a314cd60229260a667011478f516d85821a8c8b688389037111c40d533180a2097c04b532f893e142a996c18905bd4cae28086c2a607003c08c47cd80661f32967d303259d4ca64498632a5d7081416f51e9a3d204f497551e99d2a04dc78e483fa3021fda404c2c110a620fa3f9c8f10fe51f6e02f87db10113ede7db813b02823c727dbcfd702663dca446d1e911193b3630386050ac2171273dcf191d2239ec09a8ecc9e333c64098813f1ea53c667db81391e314c9e0f7805ea64b1f5c991c8f10fc54c861fc8466a63f08948c4531d805e4be2856d0a30e7642b2985c04526154c36986807886470a9419148919122233c42d531b803e025298cd3191df604ec7415319826e050c7bf531783024a0298ac72b0f15498e3a18630a2fb00bc9314815a2fa2052989d19304e94c46023930f806e01aa3c1c78304c219e2986c7e311e21f5c78f530b805e3c7e07a805a9ceb39d409e813302823a0273acf1f028604ec73a4f1f9d2e04dc78f497192ae25dc1358970a5131124223874325114c26002821ca60f0b1c13148c5889211144625305876a09d2457c8e9115d4c0e2409044a603127436152ff800a016a97ec24523494bee083806aa5134a2431852f983de45e246bc8d70d454bbe9778118a5ef00ec0a880a301954bd61888df4a5e7007c09652f186223df2977c00f04414bb60028220a5d704cc73f52e987ea10dc91f4199833211fc23c903e8fb7233c3ed52e7806615d43e652e583de4b8e07a805ea5c305e4857c0f5033506660cc90af08f642ca96fc4470962125496ec51725b74a4c43d48bf917e23c443d52d9849e01048ab52d7827e49da96ac4a90a814b4e01992a2a56300bc951d27500f5018623492a280bf0184000805ea55712c428b52a782864836258920c90530b541ef47d98fb223844145211a31215d490852a387ea4a8c29c52a587ea00fc20a52a3897e12e4924527d8f821eec18183dea2fb23bc42a48c5a31215d4462917d0801496e0eb82629adb215c4024321854a0c820ccd27d04ca066495590fb1ada1d0c39e90ff24b611c4953525b88e21cd47e783b52546496c0ac85050a7e4ac451287b9143d496e0b98fcf088e4a9492d8f6a8fe31fc44778802a5474b4c086815925454b4e87b8fcf088e4a947b5817924b54aae93e847b255644043a19108a587011c04b52b7825e46fa953c165254d4aae8d68198a4e7011c01a806e901749cc40552a191064976425880aa4b71fac40288f10fe6496a924c467103b188430f86c2833349f40cc881d1ada11ec22492c29adb43ec3a190f4905b05cc3f5481d9dd21d0c77147eb876a067a0ccd2a124fa06643f592cf1ada43ec40e8ee090374adc188881b0fea045a40ec73d21fe154439a882d08ca207486381610982150a6b6c735088a11ec77291090e7a44342a8882d0a0a4aac0b085430952130490490ca905b1cd40b0853e8fd70664950927d08ae116423492cf0fd643ec77090c70e7a43fc2a8881d8e7a43fc0198d6d1ade1cd423b844900f61fa444f88c5105a20748c490f90d0a497433c86770f0616d496882c9009e4922968d25105be1c1c3e2525d8892093c92e47eba54249f439a847b1dca4424865873d006601ec88687eb1096217c2a884450806) (ReplayFast.packedGroup 6 0xc99954e1a4fe0eac96154df890a4922a6ec60d04560872a6dc60d043951e60959479024d19ae243804d085619ac21454d9801e0872a6bc47102b20212a6ac2e90e09534e16c8262902b2054202549da93a1dd2a68c53f0a761b9c39186c287531cb41d48788a99f0e9c095484d847e021a1dec84d077953362848507299716242c886c2a993461422854c783be15a40e554c588664ceaa5fc04726c623fca5f54c3806e130498b80c501961bb408391d4a9830b7ca5fc107262152f607284daa353100c8d484e4a5d707f497551898c1a4622a5dc18909ad52e627d94b7890620e2a5ac13109f605e42a5889911361fcc43281152967002420e5363812a4d8c04b54b1a8aa01faa57c509074a0c82a56c13f241152ae12f826105bd52a625d9452a94f137c0cd536387564d8aa52c4a309b1528e0aa94a1814604aa9d5d333008a11fc26793aaa93f032c0c49472a93b062ca4dc46702561cbc190549984624a7c03d5497846218baa4ac8f30e8d524e0bc84fb022952462448094a91f013c02882dea6e712049b9532d83164cb2a46c0a328f646faa45c1d123a2236aa44c55b156148261f79208a90f041c0255485a64a4ccaa34c3f728d1459e0aa9166a90703fc16f548180ae0b7aa3fc60b0c5d51f6237876309861502a3dc541025651e61d388d2a8ef50d43615475886600fc26080c501960364a39c2fb021551c6a2a8078a8df08c44704905890a2412a36c03b011551ae23991b6a8d318649b5546788e608fc04454378dc650daa32c46b0b1a48caa31c4cf28b12f1626785a11789518617f8208a41312c4904545f81861bbc062545d89124cc491e927ea8b7154429f52e789124b9aa2cc4810b42106aa2bc07b28ab481c20254538c3a514630d86c2a6f7030c9bd80c4a89f1cd428a544d899e1072a25c2290c2649bc94f8876a8934cac361861d08cd511e2c69316819b00bc0665445907a2262a21c3f508d6119aa20c6131079509ea13931ca87f16fca1ec6bd09ad50ee8f08676a87307a402e52418c32121433f9240a86f0bf43865435814a129aa0ad41526690336258840310be4a7ca0b40c7819a00640635433a64650c6114807aa85f09548ca542d8302026aa15c46b0b121644205932b0a8218e423354298a0e1b0aa13c7d72646505aa12d19104ba4cc40c38185247a452c1eb8294a84715740e885a90daa508645688a50af9507e237864726431d8c3a9932b26421b0aa0ec1812731506e1d288d2a76b00fc9da5419a82a4c72a0bc22924dd5056992926ea827122493f53a382e64e8aa08c4cf1521232e32e88c91196205c43291770016107aa07c047034a061c0c288ff00d55036237940b8eba191aa04d16522ed4f1e01c8103278d501e11f91a4a80b1cd43235403a31e50063f0807ea7ff137c21053fd8b3e107a9fdc7c50f861c843c753f987521cb43c752018b1648029fbc5610b7d4fd62be93f3914e21ba9f8c45308be192a9f7c24f04e54fb604a804f05bd4fae24e84d6a7d31864341864aa7cf1fd422853e58c3219fc32553e38d1a10e28b0c4f5023104260849160a7c313bc28b53dfa53e01e29eec7e100f14f6e20e840310c221529ecc861083d4f5e081806aa7ab152c9e9c89d10cd4f4623585910c9e1b9c20a53cf8dce1dba9e6c8610fa94f2e0188859271d4f2601d80caa78f10cc026806ca78b144c9d353c385be4f0606f80e300554efe23691b6a77b07a413953bb8e7618d29dcc6eb0b294ede2b793b5895210529d9c04d00554ec639d8630a75f031437693ad85f647529d5c7d510c21072946c48925194ea62298084a74f001420153a5907222f29d1c24f01254e7e9cf821ca743012c035539f903e21da8ddc46d23754e760ae8082a737233c4565399829246fa9cbc4b1080d4e061769380a72b096c1905393849e026a9c8c033271f12c4201538d89ea045a9c5c4bd0d854e261ee868905294e1e3189385889e14629c1c14922cd4e0642683bea3cb4794351537f886e104a9bec8d10cb94dd68af84f526ea04529bdc6ef23a94de62548516a6ef457c27a811926eb004441c53738b42107a9b8c30d04414dbe0178078a61f040c987531788d200fc2608414a5cf097404b52cf8066100a966d14b05294afe3068838a48f10c499d52418b6619da91dc23724dd03f607e810505bd47f62428428a3230974244809896cf09545b35183890e014c04d5167814603120f3c5b503cd452639683a9064124162d9842a9207014c42948ff83f207fc16f48f7890e014c04a48f5805e459a478c45d230519ae02391908cc719ac33148ef88f24cf2474c479091d23861f692e691bf1e848fe478389121e0a46ec0372481236e37a923a91b31bd48a445ab8dea16aa2d4c6f50b51100e1f68402880f0fb4203440187da1002202c3ed08091c1637887048efb1bcc3be477b8de61dea211c3ef0845106e1f7841a88430fbc210441f87de107a155c29b05550abe14d82ae883b0fbc20e48d782924c5a469c2a5257d2286967887188f24b32429c485248d204e42988128fff214c3ff484b91d221c23f6c8e90fd9207e425881e8ff3212c3fc46db91e21b6a41ec8f11079005647880148ffb22843fe48a791a6229a467c8f711ad22e647b88f4914b23dc452409f91fe027a44fc89f1209212644f8848912f233c4814889919e))) (q (ReplayFast.packedGroup 6 0x2bf45b7833d15e52da62d9805315eb135c217434195ea2da41a08b7095fb0d3c19b833515f90d3e15282a316ea2da41a78af4ac2f0a94151961a9d733ae45e4d61717913ae6b138231045e3ae2b13d6071d8958960b3838496f358945bc8b6f06562dd2b12d62516e20cdc5b5562586620d0c5b440d781b6035c015562382c2130401f80caac4300c402d561f806601ea9e4c2a305524f22b0ec1670ec214f2b0dc16707aa1d841c156198aea3ac2b0bc2372c0d58563fa887eac2715d420256118d0255f2b07c585265551c60199470ac1b0384015560b8b7210bab04c2391ff1581e803823320312f26add8eb29787037c0154ad997862b642708bc8892711ec2495605a45a123aaddc237046a3a92a6ac6cd29a92ca62e68b28a417480c4794bef8066482a5efc6fd0df619ca5edc57519c52b6e56d8bdb17de137c5ef4bdb89c613845ed5583809601c29a6d04124ce560c81395bb2699580e305847d107157d63a1807d250a1f9aaddd583204e11b475884692096115c09795f5027256ec7cf534d88d6416c236934d1d6158060b984c90a9d57fea948490abfb21fc2485583ab064102afdc2370c6157de09c84f5022957ae8c38516ab07560c23d9052ab07560c82955e589ea1462ac1d5832bca412aac1c457091a13bc43d8879264657ac7cf95f72b063ac4ad795bbab763cdaac1d4e710ae4a4c239905b2b0657e62588514ab07144cac155f7825e0574ad68eb0abd7414c1f6848d10f64c8caee95eb1d6157d609f8eb108e611b482d902720820fb430695f3a0a657c623d95efaa6257b6277847b107957ae27784732bd3539482d55e789ea04d495555e5a08211bc82d8469204e11c4758854384624b4a29ec53d08ae150aaf1c3ab04c55786098823700f9577e07180d900d95776019954ca2e301b403781d722e1576e8c2851cabb3133c27255d7806a2132aeac16f04760222ae9c87310a9492e925807eaba30f4414955cf829e1dd2ae6c039086619aaae5c31110ee207c10f55c988fe133ca5a55c7820a0f5c0e055c58ef22c9aae1c18b031252faae0c473117556fe08395bd8562030aaddc181237d56e6114821aab6f183411055b5808a1072ad9c4b12b6312349168402ab5f04e4ad6c03300f156ae036806f01b223fa9d4c03527524b0aad4d2db09212136239884cab4f122496155a583a2172c0fb46518f1a1e1c16286a70e19192632484590ca1568e33495a183c616faacfc02b249a077416f47238e461c94233559d8612042aacdc5c911b1566613081870131565e12a821eab2b10d40268904ab270fd42348466ab231f0c3e086dd15c91f361f687ccab1f1c7c90c558d8da2144c3a4558b80a656262438096a39b0d0c15647a18f420eb433691cc97ab1e541c983be979f1a9c35584d705aa1e2a5a9c6670f192d3e1c883be969b2f3c5a98b4f0b922d325e7cbcf0b9e17345e54bcf97aa172c5e7558788f6561624592050a91560e20083ed0c4e20e2ac0d18b23662164224957f90fa123aabec6190c9955ee390878aaaf313bc28c548b8fca4c8c42c948b080955de34184890ced55d624784490c5d55ce23e848eaae30114ab7d3732adb548c474556b827e01d2ab4c3af0f1d559e41c88bd0c6155960e281d30439522e02287d710c6016c02e841f05e2522aab1c8111065533ea6791beaabb07d4aae857ca84b1a1ca12556188ca192aaafc5050a755576452880eaab7119429d4d3f9a7e384aaacc04f079134fe69f843aaaaf00ec0b5808aaa5713149c54d3f9a7e403c808952b1ff155560a891beaaa7551c78f4d3f9a7e10eaaa8d2272a9d34fe80884411a7e403aaa7c02f2a9b04fc03c4d3f88f234fc752554b88f255269999547aa4a1232aa2c16528cd550e282812aa6e3205c991860d046220f403d84ed000a4dc40955541827213d428b52ed902e4c8c3068231107a01f403d811125d954fe8c285149a7f00fc0178045244e01e403d812f044a08c469f8139091a21e443e88612442107420f933500b6133c2cf81e901d63cac05180c528be030c20584bd0546430ca9e868d20d154f6a2890678df2180269fc03f2032163498b841520ce350469f84c5097a1a34a28c6510c961c8ca28553b8f961f92a9cc58d27c9532627794c8aa6f1d742a8853f08ca191aa9ac6bd0c4554ce1278098aa6321ec246552f8c3a186c25f84b90d8554ae23c83ef237646b4a95815120263caca96c60d091a13d4a94552ba34a08fc80c5529907221e2a93c879091554963ef8882aa1b543420f552390ca21f2a1dc6190d06097424493312876192aa90d2db0a39547e306951d8c5e546e45f88e8aa3350d440e5517a4725456440848eaa2700bca88c8e9244a01eaa87c4f5107954362e59178aa170fdc2b285610056478c21654df87ee537aa84c5b705bd48461f69210aa0f00c49c755058c3219e29d7c03d275d540e37691d4a6fb4df441d550180123c7a93cd279013553fe3128244a9fb51142a554fb899e152aa6cc60d10ee1fe440f94d8a31308ac8c454f9806253de25894f5a556224420154f389025102a6cd4d9022953c60ee81caa9df13d495554eda3420c82a75c86510d94b1e018840300b612a496354958fa65252a74d2ab1116223c8af8859022a000c20154e7a5264aaa9d7c0a3275e4bdaa72c60d1079519621b9464a9c7) (q (ReplayFast.packedGroup 6 0x18b2bc8c4ef0a955e3e902854caf0f21549c855af84665e1a8b0c1392b5e483c8b0578d806e040c9c1516185420a748b0553b85420a7c019953b2b5947fe8ff8672a6db15842ef914ea59f4b3c9b695acaf1704646535237807a48da940c155250148ce2199232af0f0a7414d813d2f0d5e2628194caaf0f0ed41a85785808a5882bc1c4792cc55e06282815b0a815dfe0a68126aefb0904043577b82d24d0abbcc4cf08fe152a956c03725595dde184870caeeb08dcbb9c48d244a5b72bb8c18725d55dbe01c843722e55db60199430aed700dc9a45769806656cabb3d6032a4d5d96093845d01294d069a0841caec71234bb0d4e510f55d7e241937caebb12c49f0575b88de14eabacc0ad00555d5e2908466aeab452c14b53cba7961f92ba9c4a917dd5d4638084c909d15d3e0208f1eae9b04fc906574b8452465227bc4f70e931f4c4798748a57b0fe495e56c3ad861f92a4ec019003a5272a3dc47102d6028c282947b2aa95d2601895b2ae8f111c246566b8ade59aaba2c00d00b95d0e50a8aa789c22a9a924c6e10e11147e1fa84b90a3e4922ba0c47d2e7f123c3f1c7e310f55cf61189512a64b00bc98e93252cbd5cee1f784ef08fe20e29cac50901324e54b8e57398cee19d41d786210f155cde2188d3eae6b00fc9af573388d64a92b98c04528995cbea798862ae5b01143f0886128995cae28b847b2b514cf609c933cae5300e4219840eaabf11c4aaf5727814604b2b92c4a9259d5c8e24e84d4ae4313bca5b54d5808e4b9a8f7c56f262d19ee0d596328ceb19ec22f86748d9b1b348f794d4ae3f11cc045566fac06222cb37571d81460492a26c47f28995c6e3c691df07460e12b8cc7190e9139ee73a8e7aae2f1b242e7971585e61c12428c6d305590efe17786c706621c641df88510e8d469e2fc91a68d9b1b34156571385ee5c4637491d48f571eac1819174ae1f08c47d0570d8dba1c22b85c71924315c261d6878c8efb1e5438a877cae0f0e9419357058dbe1672981d18f22be087c10d844f26055a4e27a9693241e01f2b81c7610a7d5c0638f877cadff15bca3842fd8dc60bf2b7ec3a107c50bf617e870eadf70bf437191d4adf30de42a056f780fe0d54423c8470fcd5bd6347875f0c995bce45f8630ade323f440656ef8ed21932b76c85910d95bae1fb83f92c615ba6491802aa55f06040a592af010a007cb73c45301295b961d5806d00de577c08381d705bd20fe27a83112d3e20fcacb4305860a0b7ab71c37107c95b8643d88e8adbf0604a0956dd827e01f2b4dc0352d355b6e13982eb04e95b66119814300f95b5e03685fb00d55b564749433a86621eab69c02f2da301ecb67d3232d9b21ecab947678ece1b0ab65c05300555b260a888baaa6713d4188969f001e54cab63c18b0146526ab62c3b502824aeaacbc6132b2d5b0e91092e2a2f301148bc88e8ad831ebc0e056bfa6461fcc03c800329255af60e5802aad771124247568f80a62204b4788d1089e196ab5cc4c9085d4dde188861326ed5ade23e873f2d6b122cb59d2db0a315ac62f683e8ad5f118c01556ad899e2a8ab55c25d2b1542a629480ca9db73b6c11690a8ad53028c9cc85070eea517c26380c4ad4f005c04156a582e60ec40cf56a38042165c21555258ef22ff29e6c5610b7945e6a92805c8fef0e3c411444d808a45e49e693728897112c008844d2d3e0c443fb96a1a3020882b4fc31102760462b4ec47102b24d0ab4dc16301055a660a087ea920b014c482569782be0f541c45695814203fc064569382720452b48d18700f959063099640919b025404b8173049e2332b47c487110221e446888730a9a15240b984c9013610bc127859f0cc15a360d488f6ad1711f423d90ecaac3115cab056898072104ab43c7430c16492ab42c1d10b5715742d5568386e61dc2b40c48900a616e4215550d806221ec43c887d10ae2184910950d08094b26284831d259159fe30691b2acfb182c30893f4acf71864237931508cd584eb029612acf31834117831108a220ec3fa91810232003cadb567788e609040445675876a09e29eac045099e4f5420e567389ea04d408a5671828259be2779336acdb04f403f5533a2be463c08b821b02e654cab35c22b0c1a124445f862eacd300c42015667886e48cab32d56511b118de23784650c6e1502b31c045083d598639a862cacbf08dc03d565d8776068ab2dc5890b224cac29c536d825e4db2448c403112214529cbc859272d596607284d6acaf14649efd3df1129595605484a6ac5b03d4b165653a41e01e2b28c30d2c9f093c111564da2960b7cb25c3cd051d59263af8648ac8f04fcaf5d5eb00f9520602a9480ac8b11b42075643a44a23a2aafc1592abd59063bc865aac7f08a4969563d807a1052b1dc04500b557f694c95fcac7349d4ad6536b87ee4daa8b6c55d22d958de09895acac6b014c2438428ac670c041f1563181ba1362b17c2d5058a042ab16c05f244221f424a52c9a59204aaaa3d54700b558ae2348414ac5305cc8ab5627865a2972b0dc46916eb00e420a4b7188e205940444b6f8ed21d9c2c94b6b82da031a57bc5290dce1daa579c3af0f191fb6238816f011502fe37882f501a21fb2057c0bf015e00aa1a5c34506960ce45cc434186822bf4579832b15ed2bf61a0832f066a2daa1a7c2a3069e) (ReplayFast.packedGroup 6 0x184c4764c1780f24c8c43d8dc098231bf4833481990325ebc60b4407880e237e150829d053e00cc1f68cdd045a01ec52187e10f8e01046088293012e0e7446f4c11806608b403d87e923020a7414f824f04352b1612d964e94a300cc6e3440794a20a648f98c1102e6101c5624c1194a20a6463f82910526024c0fd83c107a2013c608964c98ff294414c825904b632bc60983d11833057c607c0fd03712b1614c8ac505220a4c1e083d1182233248a59161031231fa562c29904b632bc1e8818503020a5c8a58c0f22c23062528c29d053e36fc23787692dde192422f860908ca15bcbdc8ac5008229426dfc2991b7e47ce12e84890c322f7c97386790522026407183af2295371e66e822d2f41101e23787692dde1924232856f080e0a8414e8033025e056c03c87e122be044c640440780661504254840710b221f46858dc1aae633aa6dfc0331b4a01e4991887b1afa367c2498dc09b4b04fc6794d7d9a8a33aa64fd2b7193d351623e933e94bf0a6c65783d1051a083417c8a5e9a730a84019813100f21f84991915f10f6524c6e095731b15327e09f8131192d3246a4193a09787120c9ae4b9b808e23fc0338bc2949f00cc8088d9f1b0a331411697af027e500a476c29d053e205640a822291bf0a7414d845308be19344699713173520ee07f931083e7535464888df08de327c346868f1afa07cc23b845f090e3694ae1856f0c9e47ec41d957310f6220440b88d12f5e407469c8d430b422bf241dcd451b8e36fc1168779149d0ade09e933e83e7327c6be868f0d1a011c64888df00b2099415b82bd053a0a6c04a809707560a0c1428da510761d4c8f987a111a629d452d8a7f146229bc46a81f314f6204c3cb88ed2e2d369601997ab202135f6a6a8d0a993f535446f846f0066327c23b845f090e192c326856f0ea61d743c38d7d2b8636946c5978d8ef22b02ae1c0331b725eca6bed5c31af9327e46f8c91008e0a7404a80970756093c64f964f91a629e264fc46f053a0a7c32686490c1211942b797b904453246648868f0d061a3446f876908de00cc1fe8c9f08ee117c243864f0ade5eccae18db91b4a362c3bc9471025e5a4c21c8a9c9b7300cc6dc55c39b3e36e6bd288e8993f011c46f8769012e36e4675883b849e11bc14e829f07da11f464f864f0ade184c11191812f7213b441d4c9f849e327a6dccc910d06342a64fc29d053e1824111918111021252648c8df0ed211bc326864908ca15bcbdc8ac500821da4237864d0c12117c14e829f14a3593c04b48df91be33cc528868d0d061a3c8b080472b8611dc22d845d090e324464f8c951b2235aca0e80a3006e16842ab802b0b2e2aaa64fd161006655cc43d932310ae01e4aee8403028612a4644978d197132466cf8d4702864cfa528ccf322c2237c6dc803307fa5354ae1845b08be192c326856f0dca294464897a7008e00dc051802b0aca1662648cd47028651c2528c64d053a0a6c1018291052e096cb8988d314b5237e6dc8cf32f861a3c341916100665efc23b845f2f92237c327856f2f4e29441e8814d030229962a981be94a34e5c662813f28e1237e24386830d1a0a6c3b288df0c2629445324a6dae7621e2528c047006e2942532cc9f19225cec43c97ba94a3117422d8153014646fc015812b0122165c1b18a6514a2196453657c9a2c20a6460d8d9f194e054c9ab933f027e3352be3c4052f8b48b424957c3a9aa5efc22f864b2f8315bcb8dcd0b19d64e5e01997949b73114c9cb8db92b87458414e829f0066011cae18095012e184c127822323021fa403d95dd045a32e40c08c889b7300cc69e94d52f5636e29cbc453272e1a0cb8d97bfa2c20a7414f80472b86025404b824f0c26088c8c087e911025774bdb81812f7755cc64a57b7aae63312b8dc453053a0a7cbdd8db9008e184cab9809710f6093cbdb5397a72e5c6c324577d86ba0dbc52d571b853a0a6c533836314f14e5e229829d053e00cc2b7971b22c2011cae180970c26093c111939710315c6ebdd979529aa36e2ae1c047012a535414c8c1b2b86329ab54c1492d514dde09d9376ad0f08e4b43550b8d62542aa5ac47f296951d6a3a933aad2747ecb8d483f844e20fab20c1392d250efe3cc83bea7ab11fc9ea4afd890659021a5c34b15f954de2379536a75f4ebcb1e46cd80623c7a174c2e90d995a7e27a969e8897004c225566d805e59b2b3fc22b2cfd582611b9608ab7f00dcadf557784ba55da04fc2a1013d5a56239977c8cf70e8433d477d806e5a521c9c3930ef95c061cc9700ad0b172cb42560b890a582ab0ec5512c39575623895d4ab1f0e64ac755998912566246dc5cb11b54d1e9a38404aaaf11c4aab571386de5c4a3d4c7a92435591601e9644ac7b11b4b1e51e38dfe478abdec45f0c995eee2378d84af7300cc40c918110b21fa420395ad25ab04bc96a57b7902e088abdacd0b158f0a7414f861304412b1601983ed05420a7c3e3953b10aa04bc96a8406951f2b145478799158d5ece6b597b1af4a123ab77c46f2ddd5ebe309979caf5b14149b557ab853a0a7c11686132f5301ec8b2d16504415e9ebca8c94af4b48b420257a38fd25a8630996a0af4301ec68587e90c264604bce579f8c125e7614e829f045a0882bcdc3bb04e95e661148beeaf2f1da4bc05795880a48b4ab957938a1e)))) (q (q (ReplayFast.packedGroup 6 0xa7414f91770436306c6a34a5f85420a740b9811b09f6350a529c17d11ae0afa1b0c0e300660d82400c2a1053a00cc68a8801190a04dc03c87e90fc246048af88158232113cbce4801821a141452f42bf94ce038c01982bf1a3e40443e58cc4857f038c15f8033100208cc03d87e92646212443d95af0926333a400c0e30066350c249887b26460d86476807a857f345465b813d0066205215ac4931a5105f653380e306c205f468f90111b0a294c8b08735192a2db4a0e417d86c2299c15a80e30066211c0be9161057e32241198a5300f61cfc9918cad10f61a04bdd8ca6857f00cca0e845708ca193c39a8a53181e350a0bec18f057e0a8435082bb0d3e0a7414d8625006634f4119807b0fd21f84424915f14fe325c09b811302320d541a884fb076e05f43a288b9100129fe0c0803307da0a7c1508d3d046601ec3f087c7008250740a4845d08ae1194b8e809b2836193a423c0331a2a348c0a1881594fe01e21b0ca6701c620541b08d1f20223314aee88472b5d0d860718a67102a0d8453380e3056a294468a8cb70e7e577469993230d0221ecab98d2e94cf0ad4071803314ce304c237876902ce193c304863709522ddc611c403245a1252609ca6701c60a8414e829f00660fb46098d1f1b0a458464a8181045250c45b987e90fc2184c8c087c71b3e4b6410d4c1b849e455a609cc13182f33cc8b08c80982b32148b08d229827038c150829d053e00cc1f68181283a1174609976d0fd21f848c087c70082026c12795b89827348c6948c0f88f656ca562c4a9018d299e15a80e314ce11bc3b4864f0c122b145bbcb731a3d2b1630d861d08ca05b4562863696e70a7414f803304524594a184ac5853251f425d86c32c7e3052533c0e314ce36146629161027e2b1464a4b6d88ae11943274ac582a6347c1148a1894cf2b145334b05abba04fc991887b25be1232562c0e3158a29460198b0514a2333a582c29d053e57743f49323230221ec246844904520882562ccb72bba29fe9918d2914ef21ec2494a6781c6348c0198dab14a350c446fc47b244d0ad607195610c921cd415a8a5106c2237c8b08a5f14a650746444a53853a0a6c0198a5294bf50746424361853a0a6c019881506c232dc65c8a538466050cb7b4a5181c60a7414f803308de192c30497a911db08a41168d1491bf0a7414d80331a7a348c119807b0fd221241aa8137283a325a40cd28102aa5b1a40ac0331a7a348c66487cb846656bc423807a856b192415a86492ac2038c40a9161283a1f2c64248158c921da469187cb84520a7414d8b6d06c62dca15ac73501c60ad46578361abba04fc3f391850962147215ac75f0ed20a6c6918cc91b7a0eec1148b7706de2db2091c70309d5038e0718683024629420f9c4430855048e071868d03e60ff440c958b087a1a3c341829d1a165c6c2b782b5051a08448e08123031e297c028809303021e344768a7f14a6196453b4123ae3615bc40a87cb00a2048c1b047cba3820a7414d820d0f960be452d42b583e6038c34188192e3615bc1e083cd07a24adc40a8407056a014404b481981c61a3c341868d03e60a0c12c825b050a5f0446f8815053a0a6c6098a6711da2062533c299029a060460748ed864e3204397872722c2193c2378cf291bf23b414e829b0f96206652d8a751462235453d85cf19f91f2e68582a1053e00cc1f6881911be025400f80410f95237e14d845d080e1da41b18369193e286a40ccc13053205cc46f8c811b4a062440c82de91bf0a8414e80330262594c0894819856231fa40ac03307da33546118cc52f6e184c61a847d10f611bc3b4932310ae20f403c966909da4b523e5c7cb2a7621f40978131027e5eec3ba8cf286c334e46858c811b4a0e140ad8c16824734e414d8d0b1902048c1b0809b08ba101c3b483690aae327c58243619902369463f412386c60d84203809b0246305c2378dc0880f114c22f864e856b0a646858c1305be0ad40978d7c856b013c69c8c810312029c04d845d024d038e14c906711be299c203829105260bfc071845308be4fc432682b5102a0e744694815853a0a6c52d40e385420a6414f803307da026404b83a101c6010402882df0f96206460d440794ce237c14c90670066093c12c825b158a15bc40a8407052e0f5c6e388d323e5371e14e8a78880f07cc2038ac504b609645338dc6a3e747cc1904dc787fa0a7414d820d1b8e0be41908a5a958b299c5628648a3e71abc397923d05be193402796e6902b0a7414f881519a9371e35386b70b3133466b5842e998748f49f64a6791be0a64833840703e600cc533958b05220a4c0f483d119aa3344611844d1985299e0f9840711be096465783d114ce0a5a61acc231b8e331260dc29919aa306c91e48df986a237a562c29d1589419e12e84890c3255dc973867905220a4c04c80e3075e0bfc8ad4c35a3e615bc14c9067080e07cc9ae958b052207a461a8d0a94cf0a6c10682f914cd4d7614c906723e623b6127856f006623b468552b7853a0a6cbbe51f38c920a646d2906784ba122430c957725ce0a44149809901c60bfc1e0915a9b8f332425896692f8a333a40ac613102937062ac853e9b7f1de45fd4d6b8dfe039416f4c3580664e5c61a8d91089a35aa60bc033182d369668580330ed2305e6d28c1698ff0e0408f838891db) (q (ReplayFast.packedGroup 6 0x107c40688ab2cc95be626792d8adef002ca2656e7867a1faab72d31f1d514c1611a9304a313462475156c7902a21e28c4d31f1d62462475440e981fe0284074518988f2545c8c456bb82f2559ab26c54508394c7e02383f7090e593401a927f258649343358173086a4c7c8038487258649fc0b9804707ee00d4926866b086a4c7ca708fa102e600d4023849510f6220c3f9925d235a413425896991846406400181692ce63ce405181892b7e567a98fd6bb006a40142ba96c710ba216c42c9239230a21f424584472dca112498f56e58106021c097847125564002b63c401096246b480056bbad76093c7cf92b58aea4ad2b5dc49510f6220c90e925d23124d349a1977b025e1fac80b52b58c1a08ac95a8005268d5936b268eb2ac9f4cb4940564d9d46121c023964d2b2a10d4215859f092a22044688eb508fa45cab26ceb10aea125443d921d29a153a625884f5026a53a2af1c4f5027659e2ae1c4f5256d4ad68c492b529b956e62548400aa1310d446e9509085555de1d28262a45b089c91651738c2645caab3c1330fd554ee13091829a3f121c68f550d846a498aa7ed1e300555346115916aa993182c4689245247208ac12a947f0c62197c32e827304ea5b6c1c996f12b4950a627a9428a947093cac554838346223428e547b8c16559aa24d2f702a211c428295572df251ea96ad2d50c6950a609a8516a8075324b3853ed89ea5d9a9cbd60310f14e4e9ba8878a6bb029c096531b8a0a1502979c80110f14b7e0ab8244a5b305e427d854aa5ab4b5413c5253ace21d0c92952d5a43a209a95bc1332cf148b61da8133062209d49818824a40f028c0a880c4a3e713bca7e51c1a9a2119a8c3c8f72bc6562a8b9c2550cb945960ad853ca2c3011c01a927f2dca4b0a85cc1512e39419e23897ac9fa704f40cf48198a0a206278cc505294539d61dc819e9b8f096c04c8dc187420a4a6dec0771cea3c626d2c13d02863f5a6c5d72702e1361601981391a8e35f68c3807e9a8f13d409c85189a874bcc8ab4d3d845a38ea69cc3f7087a2472699c3d1071134be22b84650c9934a602893629a47014c47b818526c5347e37e86ff00a610ba68ac1810251342e685813702863e12685cf5b027242fa679c46f0c9218dc3274cd7827a42e266acfbd02863f9a667c07f240e100a664c033026e0c44bd1807e997308b480d4cb784b6061c0494cad89ea13bc6fc4ca788fa11ec89b4c9f88fa11e47294c9787ae080414b4c9582064c42644c47908f6393a642c25d2b32186424486830cf2419c14986bb07ba1e2a640c23d18ff1da43244c3588fa11e47e9435388de1da41a98c169737019cac5825b04b223dc24383f7008e00dc41d9311249a041ca5f8d6b0dfa10ba033d58b04b623dc24394d5008e080c0ff8b9b00ce10ac214926501ca456a5cdc1ff0406562c12d825911ee121c1fb94d5008e49343358d6b085e1bf42cb8b9a9837011c01b843900dd305e11e96ee982b11bca244c13827e4f825bbc46f0c8e119429c4b7388a65ef253fc4812b69294e23c8847808a5432410c0a328f1205623d880189f620e23e5c4ef0c2652da3a2c04526e51a8627a84ef1ee91a7e27d8179022d0d56023803722e50d46ba38518857b0a8c152838685770aa4152812a856b3e6c09c8f1484af02540c4936281c7294c15a80e3044a0a8414e803300f61fa43f0918122be095c42387cb2022235c64a81371029095e07182b514a6095c400803307da0a7c150822500f61f843e3804125ce038c112803300f61fa48c097b484af038c112803300f64c8c43d829f0fd221248c08a53056a143415e82bb053a1894110821b158e112412b882111721234350869f053a0a6c6629011027a0d541a883b90e89294e5298b730892038c112803300f64c8c43d849119d5294e071823d19ad294611288ed89622fba15ac2b501c6089453f8c168f9733143e59010908f00cc071822500f64c8c43d8846856b038c11282b511da294467548ed806601ec991887b1b0a211eb5d8b72856b0ad44768a53108e347a529c03307da0a7c15080e3044a01ec3f087c70082457c3f49181053a4b9c66e8a7f14a65e74bd7844f2f1529fe01983ed053e0a8403d87e10f8e0104527c181012a1174a0e48ed80660fb414f82a101c6089403d87e10f8e01043f49181053a08f460a8181283a086c22e9392856b038c112803300f64c8c43d88ed056a347a476c8ed01c60894019807b0fd229fc1f6829f05421f843e38041264621ec439918116ee304c5278d8b2f3a097424486830c32455c33c84ef089205cc3bb854c98271234224979c96ef00cc03d932310f61fa48c0829d053e4044b5d822094ff21248c082250d420af415d869f053a0a7c14d86251a7a332409e835506a25ebc10d83b904ae1d1445c882091db038c11e88ec8f9700cc3e54a67829e060498d877494bf1f9c8c2975c94a7294c8b081431911294e69e8137192d23b665b8d23027e57743f391852eba34a21b0c509285105f602392ac81c705f42b780e300660afa1a9c4650a7d038e0718cd6857f5154bb6417d81c6299c0be82bf100211bc0198a5306c208cc03d87e9230221241a9979f0c9d0d4e119829d05361cd43ae835506a604dc1db8cac86c3038c40082a1053e00cc1f68c8906c21fa43f0918122be1f1c02088ed14be) (ReplayFast.packedGroup 6 0x3c7c02f800b29ba093c13597a8af7f1a142ad542188f65082bddc0f51e3e017c00597baaf7b0664a10d21d0c1a4b2c41e873528414b2e30692caaf775374127826b22ae5ee60b981a0af6f089c8bb4277844a555a10ac21504ed5ed6188813316115ece09981a2af5f09d412797a99106497443e922101ea3c7c0d09629808258a2bd3c49b27355e4e710849510f65e4c70d83ed2f3b1834af68e1cabcf579c6f65793892a21e443d8857102e555c11283ed0c1a5e742548403000a56dc1868f192f255e76a2497939bda205470e57438b6610bab8bc2352cff1d0cb37c60b0c615596bc98400a9430fdc2438818a84313b498f53a7849e48b29d1c2350e864e1e0a09386a71f113c42b92930802189c28a531f88e205ac2a052fb876a4ace12a822704e947960a894a08b531574a1085a891573a8c7468eb301be375401891e511563ad28f2c0df1baa091c115967f149a3ac4342855914912f56305822b04aa565c41c863104ea5b6c32f8719066212648f28bd4915711f4ab9887b110221f442b924511a24884b3484050daa15c43e4c60b10ae59a440b921d07da08ac12a8ac729ba087c8b9883d0c625b6c13a956500161c641c686f50932588446780ed0f910bd646788ad11b5079e018954a81bf037c67880df03ce336c68482f505b60b5c16e8263008e4ea4049815103190bd6ad3824f0ca6347c02c82f508f233a217ac48f10f6220443c921d102e49144308ce9256a22aa0f3cc5901bf079c7ff81e705ea4c7c06f979d2566093c822860b045640f41f6903f090613bcb90939f10aa00149c7474d89f659e206fc3fd0e9a1224a709331282600d402391ad2746115492780df2cde4bac97d40df806a0b2406f97432d794e8e01a97168e9b569c12793a72662504c24480350e9a0544051932d010656fc122474d8e9a4e8c41d5445a56a41029d3d2b51b254c7e0f38eaa954f4e7c42a93a68bfb13eca2292d885eb410c0f3d31f03ce0bd42fe8aa71f215e9627a9602954f17f41f68aa7186a3e747d197a30926182cb4e887b2bda3e6abd1cf9d1f464bcc78a579f90025d1e43c8492a56700d4bd192c2954f17f424494132662538455380d919624aca553d79d28261224a708aa7266200d402383fd00d60814b3780df2e86072c01584552e2d5d0e35e86a9098e1df4b93816923a959be01a818d05be05449279342a9a7131c064516185aa534a669c60d29a24d1c45e8005231e5372553d5a7049e12241fe8439154e458255dc4ef2cdd2a9e95a8cd28bfb17f455383ed2cea2aecba19747091621e48019001201213bcb015747ad3a5e92ba1c035008e569ca0980d9031a054405181072f4d56961a182e88bfb2a9c01a804707fa01b42fe8438a3eb569424945fd808e00d4036806b0bfa07f4b6b8cd92cea2aec97597b701ca47d2ad2c4cf25bf21e443992d8a3eb5d0c55e4abb806a538422984892686021c96f97a4954f011c1fe8aa72f5e1254bdc888324ba03ac2e38abb29c2114c8d693430aaa5eb409780b903465ed45494abb910649740758035008e2aec229845b26865ecc04981070156567a55dc0eb24fe4b0cba3824f00d205cc2e3803500b221ec440888310ae491492e97b32f525e7c0418abb0aaa5eb41128aa9146e178c2fb96db0af22aac55795a523ea1c12bdcc2d505b20364bdbd41304c6024abdaca610bee0ed41dd82e9155d5ece097817303355ebe1fe8aa7006a011cb6b979d2f5b155455657ab806a493cbbd8cde9577171c2b785dd0be217b42008a3b15762af40e882f30d961c148fa81f6af530eec0d057a7a6861154acf4aa788722a9abd2c3ed2ecf400c8048f2925e7124c30592f2aceb11e423d907ca7474b0c3a681d7059208226b5c2a905460322553d7471532122434a48eb849e4ad23a6d4e1031a49fa17acfa1200e4c7c0f3976711d607a401a8047092a2204441924524ba0bd407580692e8e114c9a18087025e08940cd93a304e50bd60fe820503d2171c01a804700da5b5c50a85f50bfa2ad455e86c905ea2a9c2299343010e0894b3a827907761c1455688e50aaa14bc45c850d0e9a2afa553c047006a24ac92694e124fe35ac55348eba63e079c01a9767092a220c92e88eb2f47114cb8bc0872ef60912475c047006a01ac07592730b8e49fc0b9979f0aaa2ab40d08a370bda178c2fb83bb15522aac557855d0d925c5c47588a70af95e8623e847922215e7e2389343025e066abcec03508e24d0c043978b82de0912bbec48f24d209cabb3d7670d2a0ff421c8a98aedb05a4041576789120ff421c9747806a011c8b0891d2499079e0f38eb2ae4f00dc07f80a101895b9e08382b116d55b962cf9172ac9b16848b954c985a606328c4c2272ce925e612882530f91079e7518e8d2dca11e48c485c700b20fb4247887b110221e4430964d2dca462498f8479091e21ec441925d10f2218440b921d1102171c023805907da183411594c9048e20f431882551d6a455c0b996e712f25c9c0fe81e692f300dc02382c505923abc26d818d099e028c4bc802aae4f31549968e77102a3abab73c73509da08ac01281c32b6e0c34b738ea52e3639dc27a81111d5a067c0b683b107095c6e0a9812aac9b093ca64c8d1248a205c90e860d29ba22ac41e800b2992593432f48ab8c1a08aca6894dd04e65b6c00581c503ee))) (q (ReplayFast.packedGroup 6 0x35dc6ba83be99434ad48294ad7ab324cc40238035268a569c1279413030a2b5c0b996df07da36c47c383bf249e3284115934309ea04bca6c4f87aa5a328a6d8d5992662011c01a93452b4e093ca09818515ae5b7c1f6952d1f0d2b5e6d88dad22660efe08492eb00d5046e7108047006a4d14ad394132dbe05cc0c297e9209a415423d9599091621e44399791099e046caca8d7b25d6325208dc3fd20aa11ec826848b10f621e44399791099222043e787f3252613bc02393312b3212240c797f507ee347c9be842f2c1604242cf8669039601ac01581e905fe027482d8f390baa046c25884e1062614541df8ad6afeb011c21c92ac956b0fa455a48b5916a174abf9c47d2fe311ec73553eda7da11f473557ef89ea51ea536ca6d09254fb61f68e6b1bf24fb472f57e5846a5f92bf5d2b51f013e1e95a8f86a2674ad4899430b85620c2abf4d24f236d5eee243842b11ee16dc0c3818525d604240395621907a2322ac4c20528b94d46a72889891d73a8c475847b1d5d23ae9a888eb006256cc75653519d6623ac06f8eaf2c425fa4029848f10f6215c1f6803110f2487440b8881248a2344b3484050daa15c40c79589049e5eec9a886f32f715eee247887907da235cbdd8e88afd3037c4758eb31d5e5884247887907da5fa4775860b1002235c73e57e9afd623aab10c48f2c421224247887b10f201641fe83ed2fd65fa4be291e316fe18344008e76afdb03f406257e987da235cbf457ebaf5e123ab10c87b10ae59a4254887d2442007c00b80412c4203ac0b080c4a5231d0c94857e99cfa5f9e27d94e491d723ac6ea538f89620fb4249887b271e57b2b0cc47b2b9f124c27d976096ff0604ae748eb81be0ff41f680471d662dfc62a8c95255a040c01b8c5911d608140fe945d247a3abcb54849310f23ab473b97a51d6923ae1fe8eb1087223acac555bb90fa124a5bfc0df02c2040c01b8c5916fe0aa415180c296ff037c0818047255a32540b08eb316fe08140fe8435247a024c0dc839f25d603a4b91972696ff037c0b083fd16fe10e4ac588f703ae48f415882ff018e07042948cd3848e0e225bfd61907fa0fa412695bb16fe10e4ac5824f19a54df61fb84872b1623dc0c3923d2b3e078c8f1842e9157075c10447c9873e0f8206fc0df0f9222ac9be8ffeafcb1d0c3068632a36310148d88632a6fb4df47cc57e3814200aabf0c8612e6159d61db8fe0a6fb386401883fd07da410c81f80f5275640bc029848726fa40f4a8384b110aa46a426497c50f9641129bec48700a60fdc81f803b07fa0fb4b3a842f08525f142cf8443208a16bc2db860b0906072c12a802b26fa028c27d8f30afbf014cbe2567580761324b3a57dd82e64a02a11c49d229a030a3f8c13328461fc4b5d57db8fe6524abecc5dd085d5f5e305848110715f56305848110795f4e3dc83e4af9f49149595767801656da8e8c3a30f1922ae75587c981be22ac3e491d12ece5f2623e9008aecf1f24be491d11c220fb4247887b10f2215c80190092ece51243e59000a89359a42549448af77183440051d18f9247447c855338062584a8e8c7c92f925f3c8e88053006212241fe953308f65f1426480f5235212a4258803b2f76423aa99c3fd2f8a1324801849310f621e442b88732cd24b642548f29289254cab3ad1a909525eea8e8cf912cea194c24680312c2647447fe57d189de53928e8c03110f6215c202887d244221e443080452cc65e1402e88db91b6074407991d0aa6759a42589000904704eca99430f861e208abe7c7c91c215f360a08b18abb7576c42d57cb82f213ec2a657c98f92401abe2c429085e16cc22157c18b7610babc9c13328470c4434f518b808a11e4018887b10f221f4529885710c24884b3484052cc6508c02e47c9af2600c43e4918b1f365ea62588c22a3175e4cbd487c923160fb46598caf00623e8cab9887b10ae10142b896691102234443c921d102e491423e857917a9462e24497c31f2e014c93388572cd2462c2548f9f0b6600ecbe057c3af5e23a2be0c42f2f7705ac8cf57af90f6215cb34887d244221e443084792f5d5ee61158ac717a95ebeada84df2f095ea63e48fa0ad0b028c0c6539b892a341643d88572a0d1f26bc98d052736125443d88572a0e00c443d8857080a15c4b3486d510fa488444088d1248a5ea43e4904ea737125443d88572a0e4132682c4952f2634149cd80532d09467e8f180cb018a0bec8cf568590fa4884018887b1106497440b97bb10f6487496587350c1a215cb3484a910f211c41f697b902de15042769603107a508623d9056a7375e4c682887b10ae59a425483ed03ce50848194d059a0a5e4a98fc2452aad341624a803107da21ec440887d10ae491446892212cd2101425486d52f5e11f412a91730c26197c41e871d09da126498f84171a0a09dc1394d058aba1bd4b428d0527354c7ebe080eb2aae05ac98f824506f2031abe0d785206d5ebe82f803110f6215c202856f2f82555c112887d24424b8c029848910fa21d4440924503d207bc82d85b3085e03d426484e90e021804342906107765ebabe0c1e7206d5ef60f491788f9311f43e44979919e25e2bdcc03110f6220c92e887d2442205cbde80f51e3e017c00594dd049e09acbdc9182af7b21ec42b966909520fb4bde57a990fa488443d881701ea) (q (ReplayFast.packedGroup 6 0x594c1c98749091215d406f80332cbe1f9491087e9230208dcacb90411c323c7c514800b2f42025a3f5cd2d1e3d1d262b8857901be00ccb2983932cbe1f9442c92210fd2491491c87e1046e565c1f68ceb19de3864822933317de541c305902f095a57ec3f5958b049e5e6c3a48717296e40fa3f5d65f0fce4a643f292210fd2491409e93050fd6093c0b9958b01265d3c7255597aca63e621c9d65301be0e4cbdc9042a8f705b4b934393aca60e4c821528788a611749b2947b0a810e4e06f80332ca63e64b2f87e725321f9442c87e9230233c467686110aea08dc0238077048e18341c9904527222fbc81e84a9250e40440b697272dce52acad39044a50f04f43f5817322ae4a0412792871e610e4e30680370066597c3f49181248a48e46778ceb046e016412a91772b2e57ec982839304ea09cc0e1830d0e6a404481783b103d20fdc21a83812eb201c29f7c1e927dd5ee611b87ccaf43093ca6d576588f65d86114922aaebf49d4a1856f1a4ea597ab42c1550a7959f623d922aaca7037c11494d9a5a6037aa3dc7610ab1511609b81311f7550ce23c922aa5e70284b4252c7873a0d7446944f782c214f21c9c2370066597c3f4923928fe15c42bc860b2bf60fb43f097d70e2e4914bcd8393260a5c8427b4d15ae26031a51fc14f0a0a3452514c04f0082005c00f80df0066597c3f2885924424cc411b807717de498402d92c7095233b467880eb01924bcc51f808d04c228a416f819505ee291251fca3f04d62934522868506da0f929f6c6110f994f1623f8800889b07bc226537da65a460a695d0451a563cc29a8c1312ca64b7a308c57520810e4e019965f0fd223449229239046e182c240865f2bf65b6c13a865d04e60e4c2d396f103ed13e630884f910714bce1bb824ca5bf04c4a4948eb88fa23aa957c47d2455462e23c948a8c1f183cb3e5069a86655ca6dac2f705bd36c6976887a9b5f11ec89f4daba5be124a64dc4fb2ebd3266029848708560efeac581e3230d046e15880c681bf0efc08d80df19363cc4553d765255d0efe64d803b01be326c08d92711b560efc47b8c99207a13d47ff83ed208a182c258902f09025f5c1158255154d3266938903d09ea504c1f68daf10aa23dc3068839205e11fc81f43bf9b56037c64d9271023605cc1df8fff193240f21dfc11b1ffe037c08d8c9b24e240f425884f5021a0ff41df815d010609146d7885b230a12246788ced289e36d26d7d5071c310efe08d80df193636ac0c38185077e09149ce43bf89124b0c12780472662058c042924f19e20efca224dab8236410a696c00b29b534ae30594b89937046c7554c9982ba020c11284f507da4114305903f09065c8412a947b10aa53649e2939e97ab0c44acb48eb8c161972449c8930c69046e06f88eb023600ec64c8bd519360fb4957927125e5326e01d8c9b08f64e3c93892af26625664244805907fa0fb46938f451a4a13ec6618d2b02ba03f49f6817326a2152a695c4890992133cbef907a993749c4957848907fa423c6968d2b1e8e541c25884f510b6461428a85170e6a1d0c0978db520d12f5601d80312f5236c464c8c9b1b6249c464c8031031e0fb40ae8083044a413c23e860b2ae64d1c43d888110f215e42b8921d102e215c92288d12cd236ac6d78bd49b6300c4bd49271255e32641f6918b08f6123c43d88572cd212a40ae808327924cc4acc84891b62330c07e937d018d462e93890489b6f12740624db5ab324cc466180fd05620f3c063838323420c9a64cc03b2f7211ec6da8c9909265e8443c805310e65d8264cd271255e0fb464c4db5af7211ec01895b32662566424486532f7211ec938805907fa36dc6da848d10f6462c42b91032cd2014cbe284a923c60574bf657e788fa56cabd0c0312f4256cabdcd271273644d264dc03108f6123c43d8857080a15c4b3486d510f222044689245031e0fb495792711a0a205c90e97e70c16200464d97b8afcf5f9c7c257e982e623dabb2c017003206040a59764aec3121c47b958b230e05cc0f196b92f2154b630693469a0b341424953ed812a007c06182f703714df61588244918b1324bc8411b81be23ac01d952d02362314957927126fa4e3c9f6537da4e24abca96811b118a0fb47328df70c164df472f48c587da00d49a292af118a4bce979938f1e8e426cb0cd7a522754bce8478ca71e8a4bcc84a48c5806a4abc4629618a27711f4a9348c5a71e12c411597e908fa22844628dc32ec244eabf4d38f194213d479a5619806a4abc9a29619194e0fb4249887b2fce3ccab0cd345209154b608d952d1cde5fcc01d83ed255e49c46fd8e6309ea54a2a20d44110f554b601a92af268a0fb464c952d08f658642455761886a19aab0cc3ed10f21f2c82f552d9f1244fc27a847d2a53184caff4c99a26a44e47c18ca709f62b5e30995290925046e08d90071c22400c9a2938f2001046e244811b15ae326400b8095030238741f6860d1bda4df6b63849299332b5c64c52b5aec2124a899c4931f0f548ca264d77aa2e4ec264cd271255e0fb470e938f2c3237da56bd3312b320fb40238035268a504cb6f818515ae11ec9c78d771b620efcae78c989b6311ecae78c9c9aef2b5c9a295a7049e5b7cbf584fb08f632861f6976295af504c0c295a7049e011c01a93312b322b5c23c8ca12b2a) (ReplayFast.packedGroup 6 0x114c7ce97a31f36133c8d484a926811f0e11887c3158a4fb26e2cfdb30223f7a3e1cac50f86016c1018047052600cc5cd883b262240bc075810719da33c49b1903f099e52d48d48f31095212c40a99287207936d62548c1b82da4a1a562c05b046200cc03d96d1264621ec24994d520ad23d60a991be91c30f4c14b47cd9736306a2a1d2252bb912be09f807e862b04f409f8e348627452c1484201a2ea1c34370854083f70f2414a40f3854636d202dd46f01e6016c82040f380b608c4019807b264621ec470849320a503b6097812a80b7016c2a18e1880b71f0c019823100f61f9491085430b8e016c07681e903f6080499a8dc5230640ba076c7c30a8608c481f80ed0f8600cc118807b0fca21d43e6856f0a86171c13283fd0ca6122434380f3205e014c2d997c50c0203d4ba840f38066522a076c60d006601ec3f292210fd246043f083ed208a2b14b90903d1e321b34186976680b733bc675803300f61f9491087e923021f342b8857917de0994127860d043e536c186800b038a498402d80f301da07d447a880d06260c543e98f31095e3c6481e4dc599e233b40b9932d1e6240fc09884fb22f932ae43087e0958b3cc4695813127b91fae8f580788f87150c1498f988d6b1f9491087e92302093c3f54605950a1e5c5574293852653543028033046250046554605b01e0a4a185c14d03710a4e185829325ce010412e8605271208c40f4860d0066488c9088e1e8c0b0c2cc0682310c1a00cc9a38575225659f489e430b85261a1c11892e700820974ac593312322189401983fd06164e240f482010c0a488c612430b85261224343823104ba5664c06981b0c421e2c33a86fd284a369cb3e8dc485270c2c14982312a590c2e185958b052608c4c06862500660ff48318d0d07ba1a4414a81e903f6080430280930082488c71146058876608a185c25b0b8e0a4c1188265006634348228d0f1c460c2c8a5818500f6462c47b903886170a4cc06906307ba1a44686825b04b2189403b83fd052e092c18586050122057c0df8551209e5e6c82b46059d9a1814661430b80ee18941ee8691052e092c12d8259090e347c69188f7090e0b0c38387c3035a0c2a149d815158a562c118980d0c4a01dc1fe981f30320f74149829503f60804125843b0d6a0264049845d003e5dfc95797af1c316076a5c88788d6b18941fe98230d6a607491e5823830e061491e915b0d4a1ac437c859b0bfd6076c0e8cf8b043050c09b8f72b0336034c0c581f8d226062ac8d3fb2b222b94353878e958b2b14c0ac231280160463059210afd7142c23354018f9a00ccb6886108c0b1bf437c843b0c093b361658ecca5a31f2c0a194008f875fe466182c90e0e4b443e187510f1d2b16c08827b04fe2b1412d825904626034c0c981519da33c470c981f2fd60b7ac0fccf107fa3b36383843b1d9960669579046b0232b14118980d07fa6064348843b17055fae95797eb2f5e40f40538b7e958b096c12c82310c4a01dc68f88f703020614c08824b255e00cc1f68ced207e0b7c6958855080603f40af82b11589604668f848704b60964c0698190d22325cc088d23303b59f46765819a0b259f4823580db01a150c11893ecaa5b00cc655ccab2a5959e627d81372cf1294e52988e8b02f1cf4b37581580665d02c09c8eb11a22204ab9579b9c4640e4bcd9506b02333e467d8cc2b01b603cc0b83fd302610ec118981130326032c08c73b07da182cb3788bd2e426042c09d58b04ba08c4c0a9812b0370974acc8bdf303619e2c0bc3fd302e0974a6a958b08766062c0dd4250d761e2ac0cc6871531605ec07823130266054450922b207a386446b97aeb02b182c1f688f72b1660440c0824f09062f0c46488d129ca220427d848b1e61604ec09967d2089604e9699122b0234abc81f580f84063252c06d0451c465f0c81c57afb01e0fb4c0697af2e623cc443184fb2fa9603e81f90332f5f5ebcab9580da06640bc79784fb272d32ae2ba905c995332a465582deb0171cecb37580982ce0e0a620c6b90ed530fe6208c3f05bd601e37d8674b00b13bc28a580385620b7a9cbd3972ae560062cf88eaafff113c28a534982c24d22bfec1c10f5614f2bfdc87b243a59baa2bc56f28ad5fe637c86fb0f855fde118926eafdb182c8d957eb8c1600cc1f684b108062154bf0d721207d5f7e21a804d25595ee6127828eaf4300cc2588143199d5a1e0a19686a31700cc8c5548b88fe522abcdd7e110a9594e188813726065002afdd32310ae4b3aacbc05308514a6e09881792535562601985390a7e12a40978ccea9b31bcc37a865aa96f14140ad853ea6830554282948ca63701149a04d7382aa4c6a1c9cd1f1ae5037e06f8393200d1d26912936e81bf037c11887489b6f36dc26b4749a9b21d22404c8d71e511d267ff8393aca6410c3a483932ca6037c11b8033296e014c2438e1924de2fbc3e68ceb19de1fa43f284b5096212b42b89181244240f446b8f31012e093c40454b7846e3864937902f0fc20114982c861289a40fa404c60d29b6087c00581c5062e0c4c02d86a301f203c440447498e92594c8214d2d81d228a626a86ab093a5c9c3be815f23a91d261c980df2ca608dc3e680332cbe1f8411b83ed17de12c43088ced19e240fc81e88d7192a56246954393aca6410c06f82370f9a))))) (q (q (q (ReplayFast.packedGroup 6 0x133c2fe485d808e024c22f845b08a600dc5cd95d700ce5354101868d262220ec6668c1701d6063497993411e32522c01584a9061a15bc0e1840110b621744448f052bb23baa42ed6a110b934263e5913a99e70c0c56d4cd788fa11ec7824ccd808e096c04983a1052932ee09f93ec86ab04fc15a406780ce32545cd83fd15220d5265aca91192932461169016861706041854af58d82499457a4c8187ba15440e04c35899e106a033cb9b00ce36d412d825906aa1f0c1fe84391a12341c1018c1390765302491c4a109ad02be019932310ae01e42028403025e33ca033c0af044a019c6da825b06aa00cc1fe94d512462e6c21c88a104061a349888a55052e041c2ac8353192215bc202885b10b2461443e848d207e40f42588c1286a705b41a94923815e08940338db504b609641aa83fd008e5ebc5cd80370872080c346806b10760a5c083963323b20c8461a855519ae15bc491912b182249349b14c358eba3c645b9818d012912be098813f1ee502be057835507fa2e6c21c40af8d1a0d5421a820300ce36d412d803307fa535445080af047a295414b922b0ab20f349098c910ade101442f929f095e40f2057c68d06aa10d410180671b6a096c12c804729aa30d401b883b2622041c8ec8321015e3c6414b818d2c6602543ae8b72986b2284019922b202204f403f87e510b24e4481e40af88de3c640c6809508b6117492682df0d6230440e58645016e02bc2a0406786aa0ff403383fd0f9a32d4c0782250d1a0a5c1e694d51f320d5421a8c3514aa36d412d803307fa15646408a9719213206c07803307da11bc60b8c810ece18242b7840510aa3e8c7ce94b91e2932d61aa83fd196a019e0338a908dcb116c9f88b730dca166435885652fc60b7a65ac3fd196a1f3252ac23d14a932d66da825b06aa00cc1fe83ed29aa10d434688a110764c440838cb5047a0a5c1e98559242632442b7840510aa2164abf981a996b096c12c91d9006e011c1908cb501463c649678cbb04ae3334bd08cbca59f1174048812c996b063404a845b249a32d416f521388de1da469795889b6b0d541fe958b152236d22a1c54311d136d69098db5044a011c04b845d08a611dc3e1828d1f421f0cc0a981f07a6123c99f887b027e15649918857259e4132909d58b06aa0ff4548921299af00cca3897c7027e335a909cdb5044a562c1aa83fd27c60a426dad58b07fa0d545488047012605cc04b84772b161f0c019807707fa0fb4a6a87cd262203ac0839213304e48ac89690fb2242184c26791f3235236d488c582784960a4414686912df9484e9888107008e025cac583fd0f9a20ec26d845b006e493422f845d08a6024c019868d05220a5411e83a107c60634051802b24261014201856f0952191c60884a70eb21d3c99681c90d852a5e2b797b09523080c21c4355808e4ab41aa982705062a6252ac68f11c103fe07f806c948f09ec523435586aa1f0c01983fd008e535404b958b012660ac112982d30521f341088a55152e00dcaef84db152260bc82b84cf207160bebca8659153215bc54e868f23f6101ac16c47700663e84c0f8a93091a48bc2aa887b09524c8c03c812f027a4a1c80c582b808e025c23b922b3053011c049958b06aa5354c138211006e577c26d9041208a40bc5e2903eb04f0d54c12c3fd0f991d9e3b494b68eaf1d5c3b35823846240dac0fc2312085606e7eb8fd90f963f7a8ecc6af23b160561189814b03312ec05280c4b02f37fc09f8e1a9bd737ac09f81311bed5116658813f19e9044e0898117001e113c1104f59a88a3d6409e8f22a17b0ddc0644fbb9f7604f40a18fe49f773eec09f90bca4bf145cafb84a924bd60561169018b02310142018cf38ade12a4679580f845a3e4ac06c00928990786acf81e105bd5ee61168e12a8df11bc3248d2f28de14fabd7c22d20214306a2690c0af4704dc03f579b86225bfabbfc23d15895d9e34686490c964fa414b82910c361eac8a98600aea3486c3d581c0a8ef11bca3e85410ea651dab7fc44708924bba648c037182219243b297130f560dd430081e32dfe131c3608c90adff00dcb9380cb05520b7aa28c23d0c921d94a2854b58066050c6be94b4aa5b057c1e881c0a96b1cfcabc548b88de3c6494083a719020c84469861d0c8d4d2611e96489c7311942a046038ade180a1b3c03726910d7609e81311c7237ec78c8d73061a0d9c1ae97b90435521e39f851ca8df04bcb7f5401844a31fc3b48c170b160af46978541097630a4a2953ed82623e0a9eec0a30292030a9a3cfe502723c8a99ac68d044a31fc3b4846f182e16142c582bd1a5e2dcc2318541097633c460a522386c6032a908c13f2099462e3a786c2a2fb1f0c80c4c23958a12a4611513d8ed211bc3274deb9bd6381a895c68d27e1371609c8dec804b009400d80c498ff1a3463f4ac58ed233ca3e1cd2b0f86016c14980330462535456290111b8a04f403f87e510b218442024073806e01bca4380729d9b605c665c8bf2ae532ee66597a1197534ae02d804729aa08c410187c300660fb45cd883b2622041c766912b202204f403f87e10fca216420184a919e233b49b197a108a640fc81e93411a5544ae01996d1286640e2766c2931f32016c988810701d620ec149805b1736535461a80470f8600cc1f68cb1196a3e4c7cb93632f42) (q (ReplayFast.packedGroup 6 0x2460ff8091173640cc0ff809100ce326c0ff8091173603b42fe8f9717363cbc146800325be1f363fa887f2ae517f603381ff01222a42146c13111be01e2076c1ff006e2e6c033804729aa028c14683f52ede00ac2cb8a57262220ec075810726c617f422e8f21012615540b98a911f2e120c555848d14b2220c32c925d1566066c9fc80ec851b2e6c033901e83ff00dc5cd8047196e32549ab88ff03fe503c696409181223abc048828d1f39170e26e9458851b46fc02388892ede024482985c32ae621ec43c932310c24dcc0008079026204fc09e8f7f051a3d522e1d03f012346fc44480910902170c45a8e7f1d2a05e43e645c3808e5dbc74d8e85099e05e442e92d91d9e226444d87f310ca513400496731dfa0a3626096e7183507e63e68f30812322248df8c91008e5dbc1fa8091006e2e6c02394d50aaa0a340fc82110b86028401581cb0d7a13545f545c3851a2e6c02394d511fe136c12d85c301250a365cd804729aa4c4441d80dd051a170e2aa818d17d60b4c2e14091911246fc64885a1008e5dbc5cd94d509824c5c9e6809103fe306ca81877d09b632d2048d317008e4c4441d810726c6306c048828d8126096412d8c12812306341d08091199a20d41464c91808e5dbc7cf80472ede0fd424083ef006e2e6ca6a8db5092621ec43c932310c2324486081ff03f2306c2aa90e105aa028401581cb0d7a1adc26a878f15462acc2a294f2a1c3136c8704c1b808e13040b68c1b2e4e4d8a860c04717364c4441d810701ba4d8c8708c1b8982306a648cc91245201f4000813d218136d624083ef1b6a3dda8dfc889008e00dc05183f50056295c988810710764d8cbb794d50b2e46fc79090530b42155455551bf808e2e6c895ca57262220ec08380dd26c63c848704beb8b422faa870c5552d593c8622984c118364d02523c5c70b4210e45234dc19f2a3cb442e900c99ef120486b90d90c1633da52bc1f903fe00dc02380a3265a095c049845b08ba4b3c12d802b237e072c0a986b70641222624083ef00ce295c3098f95204a22247964d09808e03fc0498037173656ac0c68439040620ea67bc3ef1f8222247af4a579736011c07f8097012652f40b9845b090200dc03380a30316062401588ff1826077c8109025099e123452b8aa510f21964439854e97d7133c5f540ff806e2e6c023825904b6304c10188ff087203fa65ac4cf1549326e75395cd1d51313686690e921c20fbc240912a97c3165c0e5943d085d2f4e249887b10f257b44008fe32d3a3c825e2d01110ba3dda5c0c70317ed2a4681095cd205d1f3627d87cc948f01bc1088bd305122e0245ac6b328c51f36267977927a65162359c8652b75184623e9229000255ba23bc2311d4d0a462678bec81bb037426d40b7845a4032055c8bf28fd019e01b8b9b0522535403391ad016e02ac7d1905f2072413c30690572e76222cb38901b033b08ecbb640b7806e32540ae93a904f6020a055c0b700ce291c05591ad173660940f483ed0c22410481e902f207e16843e588b4816f019c52380ab07fa46b45cd87cd03d202dc23e860b07da57cc2ba848b10f6487442b956529c902de8259031209215d42d08bc48157291c03391ad05220ff40238203016e02ac37e86a50d5e1ac435986f919ee131c2cd860109621a442ad876b1a261cec5f040b7a35a00dc1fe86c10d5a1aecbd5924d19ea131c194874309621dcc4ec40ab84064c4408380eb1076291c3058067235a00dc023936308ee114c22d8085010e5dec0978151015602dc11285fd0386024c0b9818d199a1a440ce903f207a3e649299010833b182c548848b10f6220c90e881724ba18c4adb819d0662404c9c7901495233e4c7668fa4948f019c8d6829107da41348218d0920a917f612d959e80cf019ca6a8eb50bfa32545cd8047255a0ff454845fd80ce3aac1fe85fd0f9a07a45cd8067148e3aa475885a10aea3abc5e2c5d30926221c43e4a478522019c75945fd80ce3aac1019311020e03ac41d8291006e2e6c03383ed08fa3acc7548e8d23b2182c229845d1d5e122c267938f10fa17f475688751cee139405181550952032c2a092872e212176267817925b213ec099889911361fcc432980d02290a46023829107fa2e6c65a92ac8dcb313462582de85232e6c14892c3049e575c03383ed008e535437281ff04063ad462c8c551d523ac412b86130b4239dc64d8eae8dcb0a44aeb806723e50a4642e82252bae019c1fe804729aa11dc24382910f9a3ad47558eaf0dca124c3478283110221e404988d110e605cc52346e58f9a07e40ff804708b600dc92686e504b63704049429190ba0894101868d178a0a42523ceb11d523abc75b85a10ef2196c227854c90bb21749618b9b07fa484c3e68439148d484eaeb8067040647ce41d91d9a586096c62c8c55297d44ee35881ca90bb21745e2c047006e116c926845d08ee2e6caeb806707fa535412c825b012244ec9888c130d622f140e580a3016e049a89dc03708b649340ff820304f60a0c3724bc587da319c6288c7b18e636d4626485d808e11dc5cd95d700ce53540498bc510ba3ad40b983ed1d5a3aa4757912b8c26133c8f94f739d3213bc74b4bc5808e024c01b8b9b2bae019c1fe94d50f9a10e4aef8eb509b6535410883fd0872019c7588ea9178a3aba6dac6131113) (ReplayFast.packedGroup 6 0xd7402d91f12a263a32308c35d00b618441188e8c8c235b4c746435d9f32016e1ae805b14fe184401d884d1a55184624083ef007606740338611091621e46da87cb1c6d18468d6851d80ce386a1aec61100b6019c53f835d0a3a3f4470f957310f621e4991886126e60004c0b80788a3b019c78e8c1b1bbd0d7601f848100ce0d746dc91bf1c4211ac2c6868d082a1234254887b26464a4c89582250c921cd4c0b851d1c3546feab9887b264608c4895d6dd1c3536e6033848106ba377c245887b00ce36e21aec0672676130498b84690bda15bc2c685f51baa123443d9323243a205c1ae82311c410d7603d807d28fe00141ae50c582da1502722c00100fd370641c97868c23016c0338e1500b618446968067218a150c70d4db98c260fbcaf68de0986315bcadc4c23a54e4042308c05b00ce29fc6188e150902375430887c3006608947108db9267e15bc097813d1846384a308c481245618447224c3180ce016c6e08c3118fe5ee4237868d02da5002618c06700b629fc6e08481218a44ac9158c31185e2dcc718512b890243be09e90e1a44e01f2862c06700b63752860c58b2c1d37065488d2b80ce3882548c067152131fe0338dd4952337546958e1494ff34b402dc481082e019c02d8c7f235a00ec0ce884d14fe430423691a5106a5cd4112856f152234246e0848d2ae221e47c6937721893426305951c95232a448084a7f98fe00ec426819d235a016c2e390c1234a20d411290e114fe120424688791b8240649bb8f3894ff1204305957310f6220443c88d110c25364bc18a7f0b4a205c90e83ef099a3424a7950e1a02220d48d68a9189020fbc8218a912079430663f803b109a06748d6805b0902430481490231b6a4032860c05b204131fe2408c7f199a4302861c60b2ae64e5c43d84ed243a59842a050c198fe55cc43c8861216b0114859d44d1d5d34263098ac71a113f4620b923e9e3b105c033923e995700fc0b6933b09824c5c23485ed0b0e163c2fa932b051e15041b78757014a032a63fc05b1e3a40847558c7f047a3f4467890a5208232ac81e50a582da1da415e8f549fa331fc6788ced1efd31fe01790112f5e31fa7bfc46b007e16343468415097a51427aac46b07ea05b43b4933b09824c5ca158f2188ba150278eceab20863b36017948526a5016e766805b1d9f00ec0ce405b83ce016a3a6c03102da1da4b02981080b73aac02d974d2079016e7668eab006205b402d823d0ed202bc43187453022217c94f807b266a410202dc3fd00ce1d3402d90428e9b1d3477a4ecd83ce3b326dac22f1b693b36766803b109a0ff43a690429d9b079c7664e8586223a12766c04520223aac09e95ad1d371f9491086cc9d0b13ec9f3869e9b83408ca03904c9b6b1d0cbfd848a9a5b019c70c4cab8e8a32acaa74d0f8ed202ba684d47f0c621c5c36787d31146160267bc7350a3933360179548996b011443d887910fa215c4309221080a5e0c02e856f0b3e07a4300476788de1d9a64dc0af2a6122feab988bf3015324628097888d671accb984c7fa90a59b2626c3070419306eab9887907de1f2c6f04beb91a22bf25e9c481099e5cc43bc8bc590ce22742a44b738ed205b411e846f0d1a31fc60b8d2f16e616142c584630a8212ec60a4b9b88e608fc01d80868e9b40841f78f990f863aac01d91ad033a40f4808874302821d3481f4a91ab863cc252bc0a32e35291e1f784ef113753acb98488987de5cc4277972e90cb11c4a6b850502b2527241dc7430a391d363e5888b2af1153e098807c8523210c90c41ff81464dc20fcc0012899024632c821c80cf024403394d51a1d019e0488d1f19d2024467d81f9008e019cbb78091116a340a0fcccf10121019e048806719c90246033804729aa02440fc80ff1ac507e60fc809129aa07fcae6903883ff019ca6a8b9b21a107e604894d520ae535404881f9007207fc2a7874d082e22841488fa329aa47d479d483582a246ea3a6c41711423bdc7ef9123033a46ec808815110ba3dea2a7c09129aa415c0ff809129aa0a447d195c91e750a4602381f9082e07fc89541f98122019ca6a902a8123019c023809119c603fe1fa8039249903b62408779099e153a048c06729aa2e6c01b81ff012246b4aeb819d01da228480f91bb234a04bc0a8822501fe07e47e8910122123dbc859828989ea112c95b41f983f2440c85a8f710bfa124a0fcc49310f64a4c90e947f0ade58f425493e1206103fe7e790f721ea43ec808860b24a503b604895d7235a07fc5cd80470aaa03b423691bb2ede4694bbd812f02a203fc0498173297a07e414484811e6a0a4489a90c32ae617f69bb8878852312041f7848b10f25e948244289808e5dbc24083ef2bae0a2445a8fef0c162f4a144c04708da5decbb784812bae0a2427d8291116a2174862429187de124cbeb8878851346ec0a880472ede575c14488b51f190a268d2822508da124c43d921d28fe15bcb1e91b526220a2414841f989020fbc80881f91fb244847ba95c3222907e6808848107de07e478e874d1fb907e624081f9178909ee8dd803700da02ecb2240ff84b2096c13d8c1281db120404895d7235a07fc01b8b9b00ce011ca6a80ed01fe342467b93a9012e024c0b4845302e6021c1128a47189a080c6668691205237048528ecd21dd03b60a880ff2751))) (q (ReplayFast.packedGroup 6 0xfbc6548d490cf21ddc2a6889926461fcc41e807d04321a7a6a4c3ef0c1218649e28c430fc24d2a654c683092236c46214c7789f605e414488f727aa3192144c02f26a204c4004930c833b0b34168818d08f6019c277819d18ee0a2465483f7054e0aa4029802b005a019c69d8fb908f6554269dc28d183931de23d82cd05a20634277819d00ce30941f7841709de11ec249955110f621e441e88610c1a31da654cc4b2aa23082144c47b18665544632419d8076464447b884d033a32a46498d791a7608bc1444ca9859e0b3416182d107de016c6e68d49256e32a2622c067188a016c6194c7999b2019c6128cd91ee633d4249887910c221ec94984ef08f655447dc8fd118f259c48618c6507de5392861c03b106a067469a4c7998ee054441a95c11ac131de6328c7700b65e0c63c8fef8b3e3f8e12e84890c321a0c33b4fd19ee633d423d95511f72124c43d8857054659a425492f71f8f079c6324fb988f60a9c15483f700a600ac016803f007656cc6304f73854a3c6271bc2a705520fdc9d94db982d64f22628c3f7009a31426dac04701fd2c5658a8337161134b616182d10215286e15282a3143a286c1958a1e9993042c0614c9b84825c7a15dc5050575314601b924c801f00cc116807f19921f840078c1ba2be5a7a53fc0c505f6032a4a4c22d25a123ae029848707ee565c21591e30b6e5af2436c58b18291d2623e8db4813b4574a3f40438086027415a8ea900ce385c23e9551005e1d244368579220121b623e860b09824c5c234856f091e21ec991921d26de18b409887351ae63cba3a4c7c3005e15e48654571891e04c43a440438086027423e860b0ca6019c6288d2d0ae2122c6f0887b10f24a4c47585551bbe59c46eb886d1b723742436c4ef007e014c24383f700ce028c4368153005603ac2cb80c5085e12a464d93e091d73784329803f098229fc60d8dd71ba204cc4a445718ca6010c04e8c511a5a00fc3f18053090e0fdc23e80672ae621ec44088792526234443985710aaa38dc7578f73095212f42048fb9085e167c2cb88eb0056093c0509183031a0b4c2df85670d6e5faa7dcc4c919364b649f08e809ee700fc71b8f732ae622044688053090e0fdc3298067085e167c2cb88eb0056093c0509183031a0b4c162962f0b7e1aa43878ada9ee755cc441925d193611123f1c053090e0fdc3f14e3780ce15c4329803f00a6121c1fb80a30056165c2178e3702a6467c25e94bb11ed38deab9887b25263abc75696711d4915c6ab9887d244221e401f84c1183639dc757847d0c1613ec2b888009a5b019c6ea847d1a5936e609a89489a5b3a9c01896131d6131460338c51127255cc43d93231a5a36e46f5934a9b73194cab9887b264600fc029848707ee028c0158597085e326c9a54d2d8ca655cc43d921d10f200fc30584c1262e29fc60d856f28fe08e471b8def0262252264dc12f007e019c8cf84bd09ae039447b4a9180a6121c1fb84430fc7565cb5194fc8bb3453421745798fc6124a021c09d0086014c24384310856167cacb933b007e55cc44088d111d6093c8c180e50aaa135c25e84130bb22f1a2b8c545000e3c7a021ca91013a314415a80428a8b0034b014043aae63a9c43e887524422204468887b10ae21e42e3847d0c1609940189669080a15c42bc83ed1d5e314c07a86cd095a017c021854498a324e403397410066385249cc02f2e81027615a902f013a34b2436c3f70146054c0158597085e13248cf84a92396139449c887510d929fe01f8053090e0fdc260931702da467c217859718a125268af94b90022524a41dd15f045e5e6c9bb431d81460c74b8d4611828220ea04ec09d1d5512be3f39299088b23dc0b990ae813b00bc64d8db9007e014c24383f70ca63dcc30884af00f21f848af8445085e165c015809d1e62524c81f444590e6182c2648f3114fe40fc22292d88c2300bc033935300a6121c32983f7014600ac2cb842f09921fa43f087e50fce460443a92990c2204bc8cf84a901ea1392308c5550c1618448088153129229fa308c02f00a6121c30582390c22492a7b9cc9b1e3b00fc029848707ee10c4acb842b23c616dc2d796bc9b7336e4a4c88c69b734c5c2b7860b292d326e3e1902098a34fdc8cd802b05a64bcc8c14c4f801a57b2437c86f2b2522c6bf4819a90df135c35c953490234fac2a045678ace16fa32dc19b2f2221cc40145459072536427c886f116220442d581f50cb60bcc2a284e894ff5f8481e4611a15e4aec0b9833124f10d762b78d3f22a90ad615a803b109a016c7d0835d056a00ec0ce91ad00b63e6c3088f930e8608bcb374611a47222042498f9c856b019c02d8dff00b60ad41ae95711f3d0ad6308805b09020fbc53f835d2a26313cb9e8225005e00fc0228fa108d61a342c684152ac212f4262848d10f621e443e932310c248849b7978300ba04bc15a859f03d20aeca9e4c4f89824c5c234856f0b1a3e84c07816d2185306e051928102aa527c8b34b73aa3659ba308c05b09020d743088e8d005e55c47e387c31fde2dccad98fe296e755c47e3951309020894116874d1f7118461ae805b0c222dcc7ca802f090256cc7cd4b739ee60fbca7996cc94ff016c74646118c220d7402d848114fe306ca8982251f4205b43b48c9b057a33045b94c1b989e31445b98e9c94ff) (q (ReplayFast.packedGroup 6 0x152c38d84c9099e1f4c81a88a32f8a15f43128f728ae315c4004800104463cdc82992a71a064cec8d68eb126a212347cf887b264601e403d8137044a405c93890a50882416c033965f20093e1e99594768ae315c47cf9053254e49c481a8f87091949c699d848707ea088c79b92a71a0633fc01f931702c249c4a158eb120b642be246916710f515c682982231e6e13ec0bc874d206a531470f82890ae205ac758474da89a4f4cbbc457184463cdc829828923763ac2111c2231c3e15c424a887d1106488492e928102e606047cf90af025e1d343669027287b028ca3a474d8446387c24a888324ba4a040b981811f3e42bc097874d1d6250f48dd9026a87b088c70f849510f6215ca24474d8002088c70f849511064974940817303023e7c857887b26464a9c6818cff00f65fdc09e822520b6405c7aa874d204d088e9a68223204e503e01c80a302aa1304a619223a4465e02111d053254e0ff4248887b2502205c1119035087252f4a0842239e320c3428280a3006e4d341fb804d0056070ca07905d00ce401424384670c120954111540fa69a51a47b945719c3e414c9538571206950063ae945aa7db13bcb9553e38ade58f29e4d63d246e19142a05389ac7a191c254944ea4d309749c451efa3de534230ec61d08be0134b949269093a10a29d9c2410fd94e4e0a093930482405a9c9d34d025e51b29c7c255045247641dd9312a70b00cc1f684f510721f848fa537382d222ea9b1c7f910ed4d5e2ce87bea6970fdc1fa843912394cd68d68eb0a61b21ec99191d8a5df123443d9293243a4e8a976c02d2b654b463af9610a59f49d4aa752b7a4664ee4b9452af805e5bc2953d2a720a54ab6217866915594a9e23d9040a54704e49b75295a70a18ca911c16d0146488c78c436789820d9a514ca2909b54a1e18186df0f6e1c3293cc7992b4907de156956303ed0b9e17382ae991717ac8cc42f58dea157417a4b099ff608cc806434b8272322a1a0c34106962c24580832d16052c2619f83331611036e06c80db012918163028ab2a4d3532c919524b812e0eac04a521388de1d74b084d23890e348a8fac13900f147ce09b823300fd47c6370870ca3b308a4b6e47f98ff2207c97751bf833a353a8bdd56d2f05459e9919353000e4bb28aec053090e10aa6d8c03b235a057489542bb857636c4671512b8d5a1b0415182a9098e032a861d57310f648a440b8d07800a45da654c03722f50cd6a898d4a8577341c19a90c322560aec65488ec8577341c19a912b19be341c19a90c3045a33d4861803300f6067415d87e122be1fa48c08c83062204dcb7f922aa25706740af82a505460f4411e837ea187067462a8fd182ba519a15fc0330ade0afa19acd07033a51ac62a83352cfa33e27e3c1632ced0a9e15382a907ee5b2a15dc14f05753ee6104806a9ee7019c06f4d79854a0a8c11d8d789b9b29cc53083371561370e0ce8dbb85460aa4b114db19b6236ea6d6c46b1b5936ee01f8d071b760fd415382a90056014c6e183351b71370e6da8c249b7711ac0ce91b718a936c601f8d07280e0fd415382a90056014c0338db1044a31546128db9aa26339a6d8c46b033a501c1fa82a7055200ac0298067190a31546128ce71a1a00bcab88cff0b1a5ef4bb34dad8b1a10c42084d7987a20dfa6bac75f048535c68bb8255252a09ca19ac22919b106760ce833518a906760ce8cb124ea01f40978131288a0aec6414d6ba4d2125265ac0311969297636082d116d1286e235858d0c8d067619a819d18a9283e22394f4833b08a40ce4335866a283c34fc03b2d290cd666f819d066a0ed46584335833a099416682c307be0a941518a5d14de0cd4188869f1435332616182d105460aa46644d49876a25da507c19d04ca283c06f8ce2941f283c236977b141e00f416182d105460aa40b48cc89a7705a491b4ccd83de45e2546ca5d14de0cdc5464a0f833a32c413282cd05860f7c66f8ccd008e06741da82c305a2309408580f5141d34b62608db8999b0fd401e924c992708c49514c77846231160179228985b00fc2608d6a857b05b415e469f82a2320a0cec19d196115c624695232e61067666c82a70552067434f857107ea30b40298c43807e00aa616c067187a35d46388a0b88f2333215ec769057915c634f819d19b2338c1528c771e32019c2b88a0b1f8e3072505c0670f86310c61681e71416324a616c067188a30cc341861908f2305c6168ca5845a48aa621cd7903ce310a2b8c2a518ee3c6416682d118aa1f0c2b8825d031a460a63cc46f28d115c66868c7908fa0a9478c8d2d0ae23292696c47d255e08943a68ca9845a337a63cc067184931de6388d592e9a36b2505c13124ea4dba34fc19d19b2019c34f825d2b16282c61e8d7503ce356250bc7431561283623c88e9026a4e4a505ccd9033a1a7c9738017109a0974ac58067234a08ec41a8a0b184230cc6218c2d07de11e48d695c31875282e66c91a5047611b442686bb0d5a46b43b98d2d141603d463b4a0b854a0a8c07a8a0b141a0cdc50b4c779a7e284234fc2a70552370c02d8d7507ee014c01d802a833b336416682d118f206340ce869f232223dc8d68dbb00b635c234fc2cd05a2063403382a70552320c63b8c1d0d3e311469d83f700a600b4015469f826213ec0bc847b00ce097424491831866) (ReplayFast.packedGroup 6 0x19ee33d960498bf02f404146e58d4a47521a5c6e518be0d2c6a04c5f828604dc64e46e585b60b5c63786e50276317a7accf592cc15b9eb88853cad970becb8856bd8f6a235271cc2b51c052a8e22c8e388a8f2acc551854714555aa638687ab0f6e14f23ddc6f90df61eea856d6a9215a4062b54c73f0e7a438ab50caeb20295a3e0319670894f129c39986c2acef1bec1d180f2ace70e7c37e81e301e559c60db810aacc33a1c0998e9cac4708bc76456118f262d72b07c1311e55580e033810aa2a3077cb074c0185f60e74b0191d496bf2d7c8a88c00ac1f0794abf56098a262a7ab03c4dd12412bae5758b1f0a8e2c9ab02c05104b2024ab01c6a7064155fe05e975883b30764abf55f3ab4210ba67fc10319fd57a61f694e4a96719b413154a7886e011c13d4a118a2e59cca5394b2901705cc405819a8e9b2844236874cabbf04fc50755d98e76351aae9c5030a025736a659316ab874bcca3a55bb8ef24072adcd1ff2af556ae018945524dd56a638491990dba191aad2c81729ca095400994dc860b00d4043406d8912011c998806d00de492c06d8304ab2f10c48ae557f83aa00aa2b2c565005555be3948786aadb05b45624a0f8962283cad9556587da1f2a2c2c68b0b0945fe244917eaab715443ae853caa435484246518b88b2556a100c303040116162c294530eb2162c32445858c9619342c58585231546d680094bf1c35217623f885c8e9b46d4b22400989f605e423f96f90e9a226400497da887f0fd421f5563a01a0c447965559898a58f2aa4c5650395551e35e86b70a154a56949921d252954f63068a4788fe291a2b5c02903961af435b856b2fd52ffe35e86a9098d2d8606c818c96bf2ffc5af85c916c12ffe2e785cd17fd10968f1802b084a039c26d5535a38a0c840518509293554c63fc88c6aa131fe444a54fd895233daa79c13525c100360069552a9d711acb9454d9830249faa6ac033051947b60bc813123da58da742c6131d09533e22e942aa69b0584a159316a4f300bc9d540ab815655ca90cc0452699482e13091569e4f1c643a3920b2431340e2e7927898130c447934bbf85460be416f4b998bba4fda19dc34d06762e625cec32d068e0cfc5ce4bbd977a30246818bbea9870b1c16c810a8ae300e42b84071807210cc0268070a983384ca5fc1ef04452ef63bb8bbca81f11a4a07540188de500202dc18f00b54f161f793c49a47347c69153af82a24ebaa5dc3ef29e519ae153866a9af3058c6bc54a58146533a173c6d905cd4d266da95cc81d31a3c9a44049809203a2a4fc01729ad366607293ea81c30384a524b6985763662466c48516d1149e24188cc8a3f149c28f542b87ea50aaa4ec4832d1d2fae3a285a117d621a2a4cc72908cd157e23f855ea92f47acad64219a3da4dba08cc07900fa13d4001883d04320462527c047149d51de0269508a8db0fbcbeb545bab52145a96ec49109524b72a2cc229245149ce93985ef15315146127822504e5513e0f7962c90db16144365449807a36b2a22c68f0eba34bca004dc7a2ee00149994313a5ce013c12e86871b8e0c4aa1dd2e700a650ea9e9d2e7266255629c9c853002e36b29a6c4792a8d4cd635e8594a56f19cc8ff9314a54f08945f75271807e36b291ec3bb2039429622f8646a0bb466492492a4814f093cba5405580aa029c21480e50ee9416e3a1901ca0a747c4064504b85460be491e50418206057c0dc5035a86e030a813c4b12f31405e3bb8548a00b1c0c5c247898cda0eb43c44f9f85ca07da79bd6092c0d3ac611b904c9c3f492c1314bbd98122ef4681c7971a052ef63c98bbc9a071e6460546c185a21b0426b48ab91563ac2680c2371ff522ae2ba8eb285070a0c4554cff806e5aa238dc56f2279088e11190408cdf14140aa853a8c4f19bc0f185668abf133c9c895d32f21088e82984930abe409c3138eb104461c6c81a4223a0a6088c825849310f221cc43084ef254e133cb9897910a92106c70f81732e76504c32a905c8c4f189c82982232096124c43c887310c221ec99184ef254e340c67f954d00f247d47cf812f02863cdc80b80a31a0240d426797312e76152420d8e1f0caa56fca2e905c9a03088c825862720a6124c43d932323ea3cdcaa68f9f19fb014c24381810129189e82982232096124c43c886110f64a4c2af9027269a340c67f8001289a40d43138cfd1d6200bc70f92332e5216442c484a9097a1b0c9f0813902863cdc80b831d8a120c7267ec55f204e1c6e8dd888324ba21ec949855f204e088c8259053269a04bc9f084a92e5205440ae8e1f1e6e4b847cf4627800e414c111904b09de21ec95395e88ae348cc219804d2a164ada2afc2232096414c27792a7269a0fb4ad9848d096200cc43d8eb12526215caf691b727c214542008f9f2726189c82d4223a0a64a9c67e8d0104463cdc27d8571204e0fb4246887b10f2215c41e886110e64014a26903500a6121c852854d0a961c6c26484cb2c6a110c7b986250abe00cc99a455f8806101425a855f27e940162b8902707da414c1118f3709f64a9c246887b107a215c67e8d01008200042018405096a12b4307905d09124014852c1730129401667e8571204e414c953848d10f6215c0008403095a10141f682231e6e13ec41e8d01096a183c82e84890abe010443c88730a9a)))) (q (q (ReplayFast.packedGroup 6 0xf140db80c100961bb41b5836d06de0bec551810b2dde02b4358859525d2166a056c08f06de0db47478aa3015a02f402586ed05f60a8c515932b0a8e1652371c08f0f720dac526407380962d9c03946079d5a08a480045b187461e2a025c0c1009515a611591d2821300d4041406599764d1a025c2fb0ad206dc0858065011e15a40db810900960bec15180bd015a16c22ffc3a1073e3c5a2d8c067008e01bc2ad83c50f7217fc8b88209012e116c0ec456980ca2a4a084c06500e71b8c37c808f05f60a8c17e870d07aa0f1408580f303fa01ca032c04b0212023c1b5836d06de0bec03286e30e221c341e987b7017a020c3d880830ad1129e06f907480cb0194253804b011e0dac47f8a4880cb16c4253804b011e0dac1b68b5f0c0e328c03280831d5a012c08482312099328e0258109011e0dac1b682fb021602f41e88083212608c47604b5f809623fe0db855a8c0f023c1b6836f1e4516c60258109011e0dac1b6836f0b6206dc05e808314923c8c47f45b1894e012c084808f06d60db41b780bd010616c430388ff9d623ab2303c55b1e4516c62ad8a48894f012c084808f06d60db41b782fb07aa0f4c08580bd00d2018c2538a4901062acc2b4cf231d59129e04783c50f4e1ee425388ff0a7b023c15980ad017a0d5c1b782a30dfa03cc0ef84072d5e1ccc95e9150894f023c15980ad017a0d5c1b782a30c02304407985b103be101cb5784a72dd64542203c4610055012e047836d06ae0dbc17d82a307160304551853d00962d7c23085010a0645348dc80bd015a0accb548ca30f720f142ff80692d1e1804608802b0ad2101a2ffc60722b617fa651c38b180306dc2ac4b5f811e0dbc1c581b701820db4025853d1d1e2a8c2ac87a70f720f143db85470dfa304403485fe8a8f023c15980ad017a0d5c1b782fb054628aca3b80dd094d012e05682fb011e0e2c0db804b0dfe5bac05e854705fa14f406e8559009a1ee41e2802b01e6077c47f47b195662932025c53d0096019c17d838b0df20b6c16b86fd0f62082447fcb5f0445012e047838b036e30041d1836d0a7a0bec3d383e7054623fcb3b836f0182586c74782fb0546012c039843907ee45442174c01811e0acc047836f06da0e2c0db80c10a7a2a8c1ab82fb0546101c05e8a2b078a1562559c22923a528ae1fd82a301e6012c0e4802a8a8f076407983c1041114f61c581b728e5101e99584a68717023c1b6836f018214f2084c08f06d60db408480c115890426084808f06de0d5c1b58b6d14ad04262a3808f06da288c047836f06d6101cb3b82a306ae0db4600810918de0a8c047836f06ae0db41b584072cee300408483290a8e0e2c32496bd0c4a2acc515839714e50e2e324862505f61a3434583e707160e84a1b8ab394562ac45578a731566043c36387931e4d151e151808f06de0d5c1b6836b080e59dc60081090c921ee42ad410996da06dc0d583c3021204a42a34c01880e59dc047836f06d62db41b6835728e606dc0d583c3025203cc2a3c6ff0a8e300465147ff85b634a2203c08f06de0dac47d840705f602f405680510ffd3c8e7a98a22980328ac539810f14452a7e01997a88fff0b4c16d87fe91f71154231864e8fff567c04b441588d610523d8c1b70f720f9a047c2fb2e22023a1e3c43b1531023e3d882fb078e023c16983df036e300453947b1953e0bec1e3808f05a60f7c0db87b107c21e440d58f250a261b4419e8f2311f61ffc7c14319872e0c627c1c18f028a043c5154f2585f60f1c04782d307be06dc5584a9f85f60f1c04782d307be06dc0608a9e9e470cf4b8c47b1878e023c17d82d30f620f7a78bc0470125023e78b80b9011e288a78bc0b9011e0f1c1a58a2496cf17c417e47b1836e06c451146e58a0a14e21a5c1b72fa5023e1a583a1180204bcb8e80c10dca0f1c0db83e50f6204bc78b845905f659dc04787b911762d9a78bc2fb01820f1cb3b808f0dca06dc1f287b90f622d9c097834b1e2e540c7908f2308e24d0cb174f2188e6191a78bc2fb01820f1cb3b808f0dca06dc1f287b90f622d9c78b812f18bd3c5e1e394fe96cf04bc73d8aa31d1e19e45b3950328193a3e2298f2096cf09247ac8f83045e3a3c7928b671cf204f478b4f259d1204f47924e8f845e04cc09b8e8f16ce3a7a7c1cff904562d9c7ad8fbd02623b427accf5920311b96372918b07ee51cc026957e9e473e0c80c814102763c8a7c1d0191fca04cc7c1518bad960d2c1d0967701820bec8ea86ab2c6204bc29e8f530a8e412278dd18b1e363f0c0998f60a317428c7a781351f653c6e0a0813b1e353d4eb048ab09aaf37dc6ef81371c69323e7fc8143027639e2372cc012cee0d2c1d083cb0dca0304097971d191e405457595c10ee229cc19e8ab0991f151c8a686ab0d721dbc5398a9f14562ac40878513067a3d4a575d31920291b9609780c105f65b9a1a5c2fb0dca03ca047d677078e300406082fb073e59cc3e483df01e606dc0d581b10dfe5c74b018263011e462c575834b277e570406f8d371aae04ec647518b8a7a462c3d78672ac070bec1e3839f07be06aca488262aaff0bec8ea957f0d52072a6a0c22d2ca532760d58c6f87420632575cb0d15d65a841888ca28d4b10c411143c785f60f1c1ee96028cf7015c24297c0878f0bec8ea86a50cf603cc1e380672c5d) (q (ReplayFast.packedGroup 6 0x124a0e6c1f3089a33643568d610732073463046bb8c16291a356c44d03e61894311c2bb1a9d14de29484c6889b11340d2449b8c26120443b444d99da33640ce829318aa06741cccdb103e733640338399044633b415d838100ee07cc66c8381089a33b40ce807b0fd2234429b8ce709365b446418d0d0a7b06048c845378576014c243958b08624b9c215824f3002343224dc2bb00f61f8430693c519f111360178c24878b110456c439999b2171c1cc85c7017a110454c439985a2014c24392e715e90e0667683c503390a960d78094817b126c05e82a519da08940ce91a51b610a965b480bd03e708c462a41cd8526338a086c053090e07ca05ec1a5021a11341cc8691017a33b40ce8067039a311cb6993bf18f907360ce8067117e370c61d96d3277e31b205ec10d00ce0e6405e8ce7056a0a946a7853d154e0732152c2b5052636c462a40bd821a11343488625017a1afc35d86ad054a0a8c1fb84872b160a1413f86230d960e041bf876b0a6e4b02365c6250d761ab415282a30eda1c7a360c48700a61656b1a85e3085d14f63658d4e889b33b429e8625021a113413f958b00ce0e642ca8c252da631522cac6bf0d5a11b401e859526bd14f631280bd021a113413f958b24ca019c1cc86bf0d761ab41668593087a1e3c29e8bd1179619645c9444d8c4a04340338399017a1aec35682a505461a4c360844d0dc606746bc8b7107ba1dcc38fcb7919bd1b8e30586cb0f8630748d98c748d973184b698c2e889b0434033844d1a9d1b0608691a500ce0e6416782cd05860b4467686c1187e5b4c63a46c1817a33b436091a518aa02f4932810d00ce0e6436591632da630ca365c10d00ce1102360c2d100a6121c57a45cd8b96088a29ecbdb044511361cc810d0d1e30dc6c997ed16d10f169df8c54873302f4686438b96922d6c3ca879917f90db6017844c813b0274937434f8aba083645688a50b0104366768cd9017a067415d86250d2e04340b0819d017a0aec312869719b20434b0b820d2aae53fc15d420d817a0aec3128697054a0a8c1268cdf06821ebc1a7410d833a0434106836d025e057c93b8c5c86db04341b68d0c85530a8c1548ca886db0aec0ce8cdf06da1cd4665966e86db0a9415183d5070508360ce815d00764efc895410d9a1a33d415d860b1996543205ec49b16d20e6408682c30d5a0db4344870b071602f435f86bb059e35e43b6820d0b2a088c1e2853d1a22337c39e8a3c878b0a941518a6314ea292c55c8ab705160cdc1e28a868a7b0a9415185cf14f629a4561833719bd0db608682230716309405e838b021a14f416182cf041e07bc5168ced03de1afc356819d031e165451c836d048914f635d86ad054a30ac690819d2b0234648dd91bd02c6052c69287731a2e321c3a1928e878b1e6480e4399833a33b21c5c0bd0716126c1cc438b878a067205ec0bd0a7a0e2c05e8ced19b20674244810d0d7e1aec16782cd0d1209748c8958b0f1606042e0867d0c121b046328c710b9a312a360cdb9186630f461085cd87de5b1c474454788f648a229ec6250d060aec69040bd817a126e31281a5857633b205ec265091204345b480df034a011c6da80bd073246fca6c8097191a3564127847b22ce209c9de8c94883b546ca6841a585860b3c132820f034a091c516438b80ce0e2a1e2d3bf1b610e667b98db51a9d0e2e7b98db51a310db65ed8cb1066b058c8dd41a5a97e3092086c6870cfe043434281a519da067433f8b690d0e037c2448aa7277e29740e642998d8210ba0e6cd4b191a35641f784792b9d06965b4865301be06944828431185e31849588d4e834b06940e68d2118d2369c61b802f24de183492b87e90e7648e48f78d86839b171c14c81cd18b631946068c1d07de11e4022917b11d2183443d88792a3a487440b94e510c259942ae92cb0e2e107445686cf0936233a0e6d2b11866311c23c860d1b8635dc61d41a5985e318419a8d4e821b19fc08680351ee6011ca098db5237e493cb6b81a5268505ee535832b14f9043633f8687006e091c0238911249902f67b98db518c1023e1d780e50f161ae426c404b811e0dac1b68c5f011e0f44086804b06d60db41b780c101790436025838a821308ac1188eba817b3c8c3038a48815b1cec5fc407395465bba031c39f050a0f9a025cc0102f6012c3d387b9018201cc047835706de0ca4056806311c6480c05e8513181604245d340bd97d22e9438f958f0632043464e8b32815b301c2898be480c705ec02587b9011e03041b782fb00c602f42898b55015a2f0205ec7b916ca02b45ec4063811e0dbc0db80c10f7207340bd804b0f4e0f143c882fb02165c542e680bd0a262f040318be2817b1e9c3dc808f078a1e440db80c106de02f45f341cd8d961b1c5f3417b8f72023c1b5836d06ae2c3c57d817b04262bfa0bdc08f06520db43c883d3078a1ee417d836f06ae0dac03987a7161e2cac57d8b2f165a1c640bd88e30d8e59cc0e68af1015a2c720e6cb292e2905ee1cc86f1053a480c47e82132b1e5c043bd8aff021a194c64e826315da07340eb817b15e20bcc41b4109811e0dbc194871f0632563c0868c9d166d02f6047836f05f61b2cb8a85cd17b23014085806380c614f2056c0692ce1012e371808f07a606dc1b5836d05f6042c02581090c0d012e04787a70f72) (ReplayFast.packedGroup 6 0x399c6238a509a0f0d444a382251976587c991887b08c211547b988e91b52369c3b290c5223933e665d894719f204c4904494787ee360c6c0822519760d44230845507f60fe45f784a9128e441c528c7572189251e5288cba905b0fd41b28edf1ad2012c7e68d6708aa04fc098882d21ce3da495e894709865e02416c3f506ca3b7c0258fcd08c6115422d812f02624b247b443518096411c11283f507ee341c1a88fd528663f322a1c04b07ee3f54231845b00ce0ad47078ff71a1a5e0a1a8d0471a0e4074112813d06a2402c80e83b5027a01f43f392990fd24914011845b04ea093c416809a86a3089403e87e110c2118c1fa845b07ee019c2a1835121a6392402d978321e634362cf935886a301f43f28859006610143e183508a87008c22d827f012d0d462b7807d264621ec3f3918508c611541fb8d0d0a860d44a0291129a1b012c0ce8d2103ce31246864d2188c60fec22d83f71b06444ca0f91069a1b118c1fd845b1ce2507c7334d0780960d9482383f507ee3b7c7508eed1a0e019c0f38de89a0f0d940258ea1203a402c1f28d0686cb0074686900b109a34341b2900a817302e448a436588aa0074011845b012a025c043808504fa0d9411d891b12324074198892f02d61dc2686c04b1f4a32ec1328d0d01bd345e22a801d010e0dc40424d0d8096099434f83e5203a341e1da891a99f3012c7d24cbf88c6116c65f4cf587ee40ea670c22928652c5601796d480973384025900b00ce2c52673c46308aa08f45974ce18096402c00e80230202080c9eb4cdf844a4e7a025c455236e012c75b4cdd83d203ac0354cbf97be373a025c04b02030fd41fb843b1239012e9a5891d009624b42fb892a809724749a58cbb197e01a448783f907ee58c449081010b8e3374119826d05d2246c025891499bb13745f74cbf803a008cb6b892a99770fd48164cb187ee0fd421c4b1587ea34e24a3c3fb07ea0fe46b38d690ead03ee4a389a1067a26f2068c0d1032a03ea588cb1506560d0c5884ca98a0a31e2651c0312f8d32763a28ee4992308a4a17489189de2242615cc2b23c219ca646cedf1c9223bc8694c87a03a08cc8054c83845256aa2b2c3fb0ac931f60648b552df5224eb229155095215bc449851a98eb23a4249903298e34874949873b2ffe4ec2636cdd50f86388243bc3ed10ed31963c987152b1931860e6844d03e632fa4c9c9930f32264262fc23126124d4a62ec5dd2799170621b84330b8102661d0839f01310e460688391106d0a061cf828107cd316e0b090848da70b8c3694adf8a6a2b7a1b2c365023d312e0d892b8987f0bfc14383de987b0bdc1b583de8ff71fecb854c3ba90210ba61bd48f013507de36b81f698670c0c8f84c2f85ee0dac1f045ed8bda10e2615c67303c619e2610c46b081d1a7630c867f0ce5036606c8c9c8b0711b49b9457f8afe1a742c14c1d8aea088a559c56915663aca606c2d90411302e59b917e97271504551846117252246258889080e71da40394c0794c62a8a602c5030e461502039d6ef14c601ca600c0af2dc12fa62b780e897cf2fdc5fc879917612f6e2a886910f892e9e2a89702958750043458ba6951f1c0c5478ac30f2a2a2a5e8c4692e5212e425f9233009a10cc01c845d0a06109c71b950b0d852f2e8cc92492c552f06913965e974f4304a9b4ba5830a5dc2464c8c917852e4e59b86468dff4cac8e044278dfe1bf42134b6d99222db25bfc2932031008623485010a064d8420684bf08ba119499585af0ada00842154b69844a02ba5b3c6832af92d96995864389722074ac946398c72190c2334b5f8ed201ca5aad0bd01892d3e01f84690982488a59bc50108ba21b2599c11110712cbe3b2864c965717bc0374b2980625ec2593c6e7098d1d963aa8765257918b6227862c964b05bc5624b1d80661da4b778647044a515a57fc1d30cb223623a6c1cf04d607d2049cb7f0302007c049417782ee0ef60338e1282ef40440bb900d235a404c0188a0f025e2bfc45d417784ca11b40338e1302ee4efc1118f932e6e1d320bbc0671c2600f480891ad202633746708265234a46ec4268225025e406430693bf1f2603d424a887b10fa220c90e922124ba20d4318805f0336068c795873b03e207b40bb817507792bfe80891ad20262bfc23e847920365aac8074aff88e64064306846d201a0fb4246887b2bda405257ac471236d1d3607a874c95e354bca064aed83020524a0e94af2e392b662219680956f50740c0814908ba4e52543c4a10a1529f638c8318840f0bfc0eb820694f75c3c7464a75868e1462535c15b2a8529a65928797164d298e232947d295116ee925818c80af015c2dd842a94bb1d0ca8384b12bb5292e23c94fa947315bca064a2baa7e230a47fc60d045e498a189c489062523f623e97488a3f12fc28f487f8452341ca18462b89ea04e41f7848d10f64c8c949883d00fa18ac6a3478f87fa00cc813878e8f6300cc09c84f529e91ebe3a1965686ab14341aa47a788822a4a3c7cfad181e3e9a296c52d2ead1dee0c98b4e8ee70c0c38543e387464c52094c3e32dfa0e74094471f87564f0a369c6d323991b8e3709776823f047c18f40e781ce5832365d56f23f6193235fc4a927c51ab68d2978b2375112622795f88733133c2278449073222742a486550926548c20d439990fe))) (q (ReplayFast.packedGroup 6 0x1e8c4b585fb1399209616497108f471e5c4b785fb13a117be23184550c9609a44ff4365840e1794025863d06ca17949a5862507ea0fe437d87210c464802103c207269625744dc85fb135d14de37385368bcb081c9a5804b0bde179232cca070f2a28122f2c2072696012c52b89690bee257a096c2072696012c011845b025a25742f28cbf12d219fc579809a8bcb04b44b4804b040e04b44ae85e50df20fd405e86410eca255cb7d900d067e25622f2c95d0046116c52b896b0f2e258c4b7857b8f46026a134c7990f2e28243208a02825b081c9a5804b025a09a44c585e50af6264a2f2c04b0bca265437d8765017a263a2f2c797131e17e44c84269825a081c9a585430096118c1fa845b104a20b413486f90bf21d9433c8d1904aa358a134c3fb07ea0fdc13489b9137e02f433f85e50eca26dc32c8d64905b18941fa86fb0c461d92134c3f5105a1e5c4ff80bd0c821d941348982905b0fd450180bd0c821d944c3826984d2346a412c2072696012c011845b12ca15ec04d85f30e9628143cb8af314111d2e02587990f2a2bcc50345f3809626f44dd879315e626fa096c2072696012c09685ef8af610fc2fd89a68af7118c22a85f90be6191a096c04b0a864d2c103812d08aa0074043864112550b36011874a825b11841fa802704862c244a185ef12ee260c3cb897d130e45243d18975025a558a140c27120ca0eec7d94271876e0ee47d34207a696150c025846308c211541fc857b05fe256c10383e105ae0b341d1839d0e66480432385fb0bf22d52103d34b0af6256c2f782250762150c23083f507d6009c1fb837106b204ac4168ce31ff6407c796820712ca40ac12a8613090209c44c4894516662092103c2ff073e0a04103945d24b52596231845508b619fc33b85df0c8d17be23184550c9a17bc47d495b8af60bfc2a18cf507c20dd44ad496199ca1d924adc76907ea0074416912b0ec9250e23184550bf217cc32548f9a42a030a3a5c45b013515ee2a183f50af61d2c4b480bd19ca1d944a1474b8af6150c16582c30eca25a422a83f5003a190462489568af74d2c025896d12d219fc2bd896b0f2647444b7457ba696150c4b4896d188e189423184550bc217ac18189670c9e25942ae86cf0af6229c47c874b128733d41f0474b86060ca41b883591286256c38c874b0a2647c44b04d138f3227aa688c66d0d3134360118cf988b6025a67ac02308b60e7c1d0809a8b7b199c2de4ce7858e46ba65fc96d0f2a25ba65dc1b7018532362e58968990f1bec39092bc990726ec2e489b49893021c584cb091d4d311e2e3934a96ab27344e7879313a1264e4c9898a94af295c4b64b2f87f60fd436f85988a870fdc2a183fb16aa16f41118b2f07ea0fdc21c89c8965f2cbc5aac5430d060fd41fb843913952cbe1fa83f7165e168480f4b2f87ea40aa4fcc9f913f5295e4ae879912d527e64fc8799136d269e4d789cd0f32273a2a1c26507ea1a342a1882d06be339a416c3f519c9150e346804b08c60fd422d85430df62f7c6b28a030ef2356a2a1c3f50a8620b411f8ea6905b0fd4132835f0d1a118c22a83f90c9619349008727105a26044d3832d066626e4b89899a905b099422a83f507ee3b24aeb882c94a30fd4806482d9a7e272a2a1c3f520420fd41fb901f08f2150c0338c451c29150e1fa80b6887f28044ff879913710d96501879713fd0d7e0e691be86a3280c3ca8a00857f17c44e5407b9afa1462025c3f506ca01ec76f8cbb00963f341fb8351203a04f415f435187ea01ec65d836507ee20b415fcc8d21b901ee65d8cf900f633d40258d0c80f70d7c15f835100f61a345aa900a80f70d7c019835108c61154325856f28aa0d7c21f846306a21154326803300f634446898765190d10fe231835108aa192c2b7864d06be00cc67a804b04ca113421f9471080a215415a8861197e150c3b28a50887f32ec52b843f1c49295e0258fe0887f0d7c019846306a21154325856f080a217c3ef933319e90afe65d8365057e37a47868cf514a63be215fc033087e402c5978c4714ae0afc34d4a57809633d46438a572a223f8215fccbb017a00cc67a8351057e23ec7128765199a36a2623cb2f017a012c65d843f201633e41a8846308aa3fc47368dcb19064512597c43f19f20d44025846308aa311c7f88dc91b9645145978a56988f32ec21f900b006633d41a8846308aa3484325864d0ade101442f929f0fbe587c97c8c871892311c3b24d21997610fc8058cf919ea509c7384d0da25e39c40f38ff4887f343421f89ca9a1b10fc67c8cf5009634348a28683056a451a686c3f7197633e467a83fb1a1a1a0c2de89c90b4244c45298e729a1b44bc5298e70887f0fdc65d843e99f30d7c67a8cbb00960fd467c8fcd1d9a3922683d48500f533e61af87c306ca3adc805823706a22442641ca570eca193c2b78c8282270c440894a57990e402c1a8804b14ae407265dccbb00ce402a65dc35f06a22d56114891094af0f946a44a51827a40724a3c029003a008c01396e886bf0d9475b435186ca3adc1a8894714a212a4230801d004e295c0a9835f019529469538cba928f29444a382251976587c991887b11d23df2528c2251976587c3f288592e4a32ec01982252c3e1f949108947003a009c1a88b5501d658ec230845507f60fe467c8d071892) (q (ReplayFast.packedGroup 6 0x74151877106f2188c045826d0f2e25da151c6e9004e04bc22a83f5003a0a8c4d98529018a4eb41bc8977011609b2151c2a30dd2321c013812f003a1e5c2c58529018a0bec8ea862385461ba4643845507ea00741bc808b04da261a2dec195025e018c025801d004e032c373839f0a5226cc2c589e90df61c8405e92bc873f06541bec12f003a009c06586e707ea0fe42634269865e09a2184c195025e007401389eb06120dee29480cb032a27ac294812d025e0074013837b01890d8e374872706c61db21bdc2fb0dd204bc8ea837788aa0fd400e837686130fd41fc8b27025a1dc40ca812f08aa0fd400e830906ef0de404585bc861304bc00e8027019506560ca890b06fa0c240b696fa86130df41848195121604b402583770f3224bc025852f06f6188a1bbc37d06120654485812d00960ddc1cf852f0c471ba48fb858a86ef0fd40b783770b7b09b44c1439f809604b41fa9029140a1cf4806437d832a242c096804b07ea0df42de90290c460e7c50246238b7a012c18485c58f3224ba2dec37d12160654297853513a627ac27184dd12765bac4ed458b93de1e5c4f5437d86fa242c0ca852f06120fd467186dd0df20fec1fa83f90eae4af43938999201a0cac4d2437d86fa273c1f38a0086fb0c240ca890b06fa15ee1f3891c86fb0fd44cd834306f911de4e383e787ea0fdc2fb84388613018c4858195061226f429789b2873f1cf41bec16d20190c2609683f52052012c39e8195121605b45284195921606540318309137a04b43b8837d0af625da0cac30903290dce1fc83f709a90c26025812d07ea0f9a0cac90b032a24bc096877106fa012c1fa802308b60c2413689830f2e25f44c3839f13010c2609681690ee106ce13f8372832b06540d984770612487c4e785f7140111de1fa83f908ee150e37084c688ef00740138c7c836706544c2812d0af50656485812d07ea1dc436e876b0e4e0df42a18477032a25fc0b4826c832b0dec1be83f507ee06cc4cc89730f5240a413686291266055c0b18f2d1f2a407c8119021032a28320d9c37d06520fd417186d7036615ec4ba9023055a183441786312406230cac791852bc915ee22a83f5003a021c136454387f60fd42cd44778dba04b43b5872112161dc41be89870e02012c1fa879b120240a4949847702ae3cb4af2902287cf40a439d9022873f1e842bd436b8096118422a801d004e25342a0879912961b8c81a436589be277a152c01d004e030c0db89e880c7018c495428b95ee032a136c4772051081e37180ca80c7081c1528207025a0074013826d1a1a018c18082f705165b8c061428b840e343403182f7060204b41b5826d07ca012c1b28983051626143c9898706e719b434b428b803a009c1ba80c284db0fd4814828b04d90dae10380230606018c67c42a588aa007468b808705160f92103c12d054a0d6410383d112220d961fa8108840f0a941ac812d07ea081a1acc455003a021a152c28b025a0914096828b1a2e091a136c4771221081e103891084cf0fec1fb85bc840f3b6c118962283670fd48144109821240a2096cc47044606cc133812d0cfe09b42a182071a1a0e7c9838062840f012c8e8820713d627bc3c989ec840f008c22d82a4836704b433f80bd040e06cc1fa8ce5204240ac3b2900d058755cc157d7cf1101099e09685f7123904b62318455025a191c2c5826d040e150c1fc82af06ca099c1ac920084cf27a416183e523aa06dc13343658c4a0fd4311435988c60fd422d82d705b62f7c6b2826304aa263a161c46308aa19341ac837106d627a4230801d004e1ccc1d18cbb07cd0abe23184550c9a09b42a1801d004e0c0417b826706e2030a133c9e9003a009c47c412d8a8611541fa801d055e04b416582c30eca31244c0412d84da081c096854307ea2604133898f19c633943b287c8855f09b43d5854304da0dcc673812d03d21914623862507f6116c1fb860106ca1714a82839f0f9230bc170899b13e21b5c2bf88a90fa20aba1b2c12d03d21914608826d06e6150c231845507f6007422d802707461c8461783e105860c0499093cf01910afe1fd83f70cd2454a136c1b3123509a60878f4e840f0fd42a18ffa83670fd42a18ffb040e04b413681b300960afc1a882690cb217dc1b245ef93da1e544f74365939e1e544e842bf840e06cc1d8804b08c611541b28647057e10fa1b2c2070cfe2bcc011845b012909ae3cc892c840f012c096826b03660ec42a1820706ca264c688843e8bcb344c4f64365a33a23549248271803a009c0644207809604b413681b3003a009c134865911aa49248ce80c88367311c2a1804b07ea06cc6af8d5d20e61d941db90a6836704b42a1804b07ea081c0d982a30dd209c41b292bd0e421c9c2f2826d20ca0cb44d487971359179613489830c8227fa134c79704d2261a1b2cd1b076e34da138c2a3076207a41fa845b06f21d9437e82d705b61bec68d869d04da098c4b841b383660fd467189608367150c02583f506ca403410385430096118c22a83fb07ea116c13883b71a364c841fa83f9164e00741fc802707ee03240659631036627ac4e984dd13b50d9668c83b71a6904b62f2812d040f1b7437c846308aa0fec1fa801d07f2116c0139175286e486c161932129a504b62f2812d040e0eb4abd420780964d2c10383650bde) (ReplayFast.packedGroup 6 0x210c05f91d116a619b449381d31225033e4a381b51215022e1d191f88097022c497804b0f2624b2045c08b019e27a407d89d5286e04444cf86d923564a1c2e380d5139d044606789e901f62754368808b23564a1c2e389cb01ab468c2f3804b14021bcc38a899b13e225a44fb829b05ca157406a96eb13be125c3e9882f11460ab439e857c81ab12a413840cf81161c444e7810f08ee022c38880cf138a03ec4e040cf81160c0c37983f907ee46ac2e385e10bf227244af81d1286e265c14d82e501aa270c26c96eb297a033c49b895105ce0e6c8b440d585ca07444e286cf0e2a125c06a87d11026137c15681f5126e0ca4132834a81ab157437988b30d462bfc14d829d131a265c4d1828506ae1f22045c06313720f9c4d740638096018c3bb879506f20d441f389ce80c70ec402580631412035421f8a05022227cc04585c70b92099c4fc408b80c6282402580d507622814177811113e6269c21f83f507ee022c336812d132622cc40984390bf61d3452b408b80c6282402580d507622814177811113e6269c1b989e3087e0fd41fb83a91356138426e843b087225044ec80590bc617ec06089f914ae022c4cf412d887e194c3368667132627e40e988d88223012c1d880d5134e035402583b1087e0fd41fb85ec81ab018c06a89cf0be232c206ac06301aa280207dc01d004e1b8c8f880fb1081035603180d50bee273a06ac063141203544fd89cf234627cc2e6896c81ab1784133408b8b96074419581f680c7012c06a808b00c617bc4f487890d4e485c09640638116018c06a8111028a051c1f382bf13a20dcc3c486a70e261cb4bbb921712be27044e389371386268c4e482eb03a21b4406986f7092e0a741c6916c828f051402583fb07ee0d444ea89f106e619c436889cb13be27dc8d186f7092e32342ae943713360a6c369882f10661f4c45387370af9051636f9777021e275449e837306c9022e03180d500960b340a28111028e022c1a883e713a1022e231845b07ee0dcc8ef8af301161c4c0ca81930bb6043c33b419588b632c41f385e72e71064e32989cb12be27044e389c31346199c3688497053a0bd44e44147a346274404586a7242e272a0a2c04b0bde27a48d3812d828a04b408789e4828b27a42fb89c4825b258c13385cd13cd04461fa83f90dc203ec1b584c6821f17ac59740fb87ea0fe4295854281ab09ac025406380961e641d8801d004e04bc1a480d5087e0de42de80fb018624fca2f80c50566065c4d4838d021e254c1d78b5300c5043e1fa83f9021e1fec28684c681f704bc02580d50bca0de42de879901f6254c09680c10222477c4d4412d83260d24097801d004e032c4eb82b30a2626a41c6810f0ff50356097801d004e0354371943701950356097801d004e40d2031c9f901aa1bd4097804b0bca0de42de83b1087e12a41a4879900c60fec1fc850d0986475c4d4829d071a0444060893f05da065c3fd810f12a61d2c6cc866d13c2264c06981d305821ff40a3821317dd04461a4812f003a009c4ce80c305c62144417920314fa254c07dc3af035a2d8206ac6f500960de41d8843f0f320fd41fc84c723421bbc5e78789133a27844c9829b05c621441c781d3105e20dc06a895301170ebc3c540638116018c0ca812f003a009c047c0cb0dc6030a045d43700c724b415180630b8a012a031c08b004e06540978461036604ac0888063025a012c1fd83f507ee26ec4d086f1053a09a421f89bd01f640a413386c70e6e1cec4fc8145129e17cc1d7808f0ca619b44d8878b13261a9c0e98593136a320c2ae88d9219a43a445684d1119d09a603182a31375022e031804b051626ec4df8793137a022c1cf80630516022c4dd804b137e1e4c4de8269032a04bc00e80272151022e0258063051626ec4df8793011626f2145c04b032a06cc08883f506f20a2c3cb89ad14060cbc05e830906c61c0c853436387f60fd41fc875716de1bf46af89f50b9227f2184c08b073d0a2e025837900c609a40ca812f025a0a2c184837706f90c260ca812f003a009c1bd428b832a04bc096801d004e0dec3b841b3832a04bc031812d0096007401381b304d20c2414583788613012c03181b304d20654097812d003a009c4dd89bf0f2626f4145c72706c60a2a134c58b136506ce0ca812f0b7a4562088c195025e018c0258309036626ec4de8793137e16f48ac8195025e018c0d9804b061226f44dd8793137e16f409683f5087e40a439d87370e7a0fdc4d08145129e17cc0478667136226dc0888269070904461fa83eb07ee3d3c850901102221064bb14269832a04bc0318309036626f402589bb0f2626fc09683f5087e40a439e87370e7616f40a2894f0be60654097812d08aa00740428622828b2684097846108aa0fd408783191e9e3d8442283830a821ff40a28191018224d20d9c195025e115400e8085032a04bc025830906f216f48ac81b3061206540978063070609a20d9c195025e012c18483790b7a018c21f812d056609a41c2862315e606cc16646238d0e091a134c195025e012c18483790b7a018c21f802308b609a4579866d012d09a61fa86230f3226a413489528c470fd44d5826912a90ace1fd83f906460acc8eb45bd88c2009c8ef812a86f319643cc879714110c2618482a38b7a022e0968195025e018c025845507ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x782073c01d01cd076600e81d881af007406b4623803a45fa212c01d0849187600e95348bf3007443645f3803a20622f8c01d182917be00e967a8bdb007492645eb803a1c8a2f2c01d2935147e00e866288cf0074233402b803a00aa030d21d09125394a6892cb09da15bc39a962b0a3e01822f1c76918020894a1945e1aae6176e43d85cda646205c43f45c589520d6478a45bd844e095430988ca8b3b12c420045938486192a20cc01d0cfe11bc8bf8b37083114662cf93d887ef0fdc0338dfe89a309ec74644c78f1e3e6a1f5c7f910ed0e3e12a800529b909ee1fb827b00ce13441fb827b00ce0e3c9738017109a382c70183eb1d9e38021f5c60d1c125cec45e88fe84f746b428c858307d6131c28c91a504f614dc122427b8a3246ec78a83eb098e569c127941302e604bc8d2822504f611e440d8fb484f746941128f151f36122413d810f2a4d09ee023827b086e1224a7094132662067465e858b98260824164818c8afb12a49f6457ba9965cd22a1c6bf0c6914668d685188a775a7424494e1008e00d4a099331031a0b2416e80db075a3ee228cc4c7006a1464b4a80df1f923efc7e1860d07de11e4af78fc48a333e447cb83eb098e0fbc23c85190a6e037c7e48fc31f663f1430688ff09de4e9229bc01d282611cc8bf8121268514661f584c70a320fac26395a7006a011c295c43922e1146678a8f9b08f206747c9851308e6037c7e4822b09e1144e00e95a70912538401a941326620c1412286190cfe2f7c60982050ad61c7a27cc731064913c622595e289a346b470344c787ee37fa1f5d1ad07d512e6345940c875b007430c847322fe19fc24483ad166e16b4790940d2b721a7224dc13b021e215444584050a3215bc39a8f20892f184c27a83110ff206c223bc73d2de623a2231c23b1a75118637e9806810f4b9c00b84890d0e0c4c043845917bd116e30c868d09123f8c5ef85ad075911562209644889b05cc276955485e311e4bd895b111d2294c8bd91790aba1b5443e81d1244255741789784841b15741069664887f23a48bd887b10f2487440b88610456183496594d129ca5994ada87170d9e1574bd34419848655821fdc3b704f1022e99d84c102d64c5ca67808a85eb5394278921d29ca4b2ca6884f30e820bd21fcc55b15590fde7cb8479091a21e443083f5ae623e721f5cf971f3623a47d1887907de1f2c7ce43e7803a11ac9f48b6704ba12247f1917f0e464784a6582d9058e0b4c283831887c3050c99b43ad803a1864244846f1816507a1d4c7430c624a24a8b43a3892a0edc935439f891e0e6e43d921d11fd0e5e15a8f96871f019c71c8e0c871b00740518c4286fb0524b8e437b912e20aa1bcc61304aa58845e142a1853e0a843e341db83b6177c8f043778eba51bc1b9c22524550dae2328a3886cb1bac98042b9ac16072a080c8e7115e040415c959a86c714ac294838886bf03d43ed92ba86b311bcbcb934086a30c4479a434b8a0a5d6a1a4c2f92a05079625c853a83bf00740ef81e500550d1e00e931529321e2a19dc3ef09de4d9a18cc18d186d0c26029958b090e093cc00842e85e710ccb1a42efa97e425c175c1ef20050ba61ea87c485cf124c83842e5846a403211cc13d047201f2166c4932aca21e2160c2c910510afe277847b25690a9613280de851703acbc240279f6e4042011c15719350076495857b0046007448e4023804e251a00ec92b07ea0fdc21c801d004610ecb6b96eb125a581c48f426b846a3e82080c6c90b921c12060c0df1da9009e01383f507f214da05cccb91d6901be1168ff8804f24bc013826b003a008c080806b00de016449580c101721ecc3da828b0bee0bf42ce86c512c627944cc89b303a2172c1a18f9e817302e449640c1925609ac00e8023020201bc49383f507ee178c21c40b9928e09ac00e8023020201acb75802700de24ac1fa83f70f7217b421c85c7054a246c013892f05e609ac00e8023020201ac4958921124a030468180b9121503061a487910d8e1c1447288b90f4a24c463284e1123e241c17480c112290ace84490790b424232156cfab20f63d1442e908e854b09ac48742a3836e45ba14dc03329610a2e36f801d004601bc03585f10b3909c679b8eb284d724ac9a585fb123909a674b87431d21033e09d80ce84cf0eb4a594213844e2f52103c167174d07de1208b24836708f4b7a41b187de126a0d5c3470675065e23f96f8832b00cc20241938076481a0a3c46b2a710516226835e825b1284b2c4057890a015a088c4732711043e8af882281f700cc8c640d588b21872067d18f107502fe23c933e811f11bca22408b88d24f22007c137001d010e0c7804280c7120c27c404b87de5f52013c92f128e009c2ac40298c4a037a013c0630052012c0da80fb004e00740db80c48097012c04583a313dd022e045802906060f8400e8027017e033c1b88c2f011d033e0af804b0052022c08788fb019e50dc1c340cf86b22acc8ef8986817f022c05f83591302118c22a864d156502fe045802906060f841b88c2f0549022e1e880290606007401396fb20a600a41e896fb035606c4014801d004e081c0dd406380c6246a014c063123624b40258029003a008c01396e9019e04bc2308027035e06dc093890d1262241c05f808b123102fe1d1892b053a1c6419e83970632) (q (ReplayFast.packedGroup 6 0x5ec4ad88063096a12b49fa472d8e5a38523dac06110f51eae30c940a8f53527c97343ad8c3219fc1d6848917bd1e968d681108f47088c81594651c451e8615a80de8f131e2499d479b8dc2402c1dc8ff88f13511c2204765858e07823a6d13320491cde3ca8ac08e4718ec60347138bfe30fa14ecf3b25663caa088c2230e9a019c3b284370e6e1c4c088829d0e461e222a2c8611d6a3abc27785448f1311e4248887907de1e22391c5690e451e2675a87cb1d5d1d96088829d0e9a1d567b98ea68e9b044414e86d68e9742d46ea473782220a747564723848e2df4bdf8b828e27044414e8eb285eb183411782f48de305dc7fc429d8de21c4c14e4711849e569a378c7110de21c8c14e47338e86123443d9293243a4e1a396c0671ff51c9e01a8047258649fc127817304e633740cd47238e3e0fbc23c84912fa221ea38fcf7320491c667b98f2c8e230a74388871788da019c38ac3050b060912389c46d044610dc93996668e230a74382cf7320511bc614e82230d8b3dcca539022853b0a74111441f87fa30741f4843d15290bd63a1803d08da591420884a90ade4ca4308429d87ee1b1420f829d0de20bd22a2c54528991bfe12e84608def1d0c94146f188f2124443d83ef2f390bd61fb841f0d8a388414ec6f111d221e443097830b3e21ec23c829d05ea0ad4474887d2442220c92e887b08f20fbc37f868701ea017c0f4825d23221bdc8dd46ff906a1834a878f3a85eb0fbc15a902b0d0e4d6c30684592a1e5b24796429d91d221f491086ff01ea017c474887910c25cc480188e910f22184bc1954b000a11e443d83ef102e08ac17a860d04430a7411046ff91d221e4430954b2e620014474887b102e113480146fb8f96409237bc12f2d4a0a52378c8e910f22184b9890548dc758f4aac938a8d8b1b1470d46d988ee4142362c8e910f22184b9890488a270ed4bd9444d84aa537220fc3f7083e037c474887d244221e4430887b10ae09941f7819d089a194c289979d0c07011401892192f06017446d84048a271a1c43d88571c4200ec01892192cd232d404392e701d612a400f8c7c889b0ad40f38e22883f5f0c70d41118222019c22681110a26107c6f188e910f22184bc1859f056a3f8c785441f82221134289847907ee107c30186190d8a3764235858d028e4ed411e86f11bad1b16474887910c23fbcbc14603856a3ad220fc1110d1a1134289847907fa23a421d841f1ba9144e289819d07fd144e289823f056a4694815441f90fa488402280312872107a289c47925da213220fc87b10f2215c43084050c06107a226c11117363ab21ffc473047e021ca1d411187fe113436281110a251b1e27784cf0a92106c3bb859f0d39144e75382230c3219fc50d85130ebe0fe2289c243028d04460ce84730222144c36c86c707ee11e424688790dc61bdc2398489060a14dc112810f1e911bde1fb86e308f21234441925d2d321ba60b994128dc711e4246888324ba21e4430887b0fe64a4c23991bb2826188c29b812f02e613b45088f568db3357c21c806c8d8f0904182411184460fdc30c84790cfe123443d92930d8e00f42c681471436044420a82410e6a13bc25486e92a411b1e1fb8ffb0cfe1b62362c44d07fe3ab41fb819d0d8e1b14289c19d0d3e144a363c6c7041646d4220855516951b1e811858d2c7a155482497232d5911361ff83f70d8e113436b86e307ee0ffc363844d1d4d1bc6246887b25260504a4395211bd21cd43458a1a8daf375402291331d5d11361fb844d0dc61b5a34bc69710f51b5e23c848d11024914368c0351ff640acb4a86d0889b088c23c848d10f221842268e112e62400a226c3f708f21234441925d10f64a4c36b803d0b1a105425494290de237b422680231c251136a148ded02825a6422685168de311e4246887b10f2218440b954b2e62001482b869f2f6e4052363c6c71d591b8ea3282228d8f1a7c827900120260abe24a83b5055d0ffe23c86e30d8e23a443c88610de21a7c11183f711d221e4430887b10ae4a4c30c84790cfe56cc2588001080251341ff86e982824052363c6e31d5a0fdc37481e70d8e3982374c69f07ee079c0ce8e1b0a2711cc29b85128dc7088c23c86e30dd223a443c88610d3e1bc6ad9800121651ba634f8eac82375c9c16f810702351b8e37183f70dd21bc4474887b25263a940a0975d1d5d1bc6474887b25261bbc7fc81412eba400a377c8e910f64a4c23c95b309620014a14847311d221ec40b83052d9208948bb8f3a8dd30fdc80088e911024914338c671209d1b8e1fe843b1526156c3458a988dc30ed491e46df806a011c8b895a68db3385447488791106218492e97830b3e1a7c80681412d3205cc34f900d0c32122433b86732292093c11390b91e5a558c98146d787ee2204922902b0da71a7c368d2fb20191b1e0ce86c5a12236cc01a8473008e1224a098305268614dcb4a93312496047c7c090bb18260ed41888c3f14dd0ffe2b783ff19ee3c82036c03500d91a8e0a081351bdd064e0c996cb25ed1a5e27a94ba8ce34bec80943f787ee3e5a336c7690c8d199e341866689a3102c57843f787ee1342333c23d0eaa55f2331c231117d18e62f5850a89a33e4426882292a2200048998f9c803b007431c4659803a301231ac01d0dfd14b600e852c8c5300749e041e1803a) (ReplayFast.packedGroup 6 0xec0ae8c952752160404142e79ff6105c21e820b07d238540f7917b16a22d2c2cf869b0f662d3214ec51908f21a7c318848d10f20a747fc82e7116a400a14ec479082e00a410185190bfa18c49df83f7091a21ec34f84730cda054414e8f2b087e13d4a5d901a853b220c92e8881248a11cc34f83b52d3205cc21f8f17274e0a72336c5190052080c8dd85fc8c631a7c23c841728d60fdc246887b0fe6570409781510c623fe47949793200518c623c848d11064974440924510f61fcc31881ef199a000c8c48f2b29264052318ce131bda5aec70e44a5894a101a301c40b275d17f634f847308f2105cae0815d02a20fdc24688790c0618c47fc8f3f060a17f411290770c871224087463191024914239843f0da1180e20b820b087a3fec20b83f7201a38541da81ef168e2d44be98b4a8b4b13b4233459d873e3d3a27fc39f2051080e1018f7309fe080c20b8473236e0fdc34f95d708f24004809848f11025b249228f33245a1c4433844ff840613fc7b945198052088a27fc20308e6575c23c848d10f21a7c27f85191ff25b249bb8f288a33194c23991b7082e1bbc13d44ffabae11e424688790d3e13fc1738ff889ff11cc8db841704f61bbc23991b7082e09ec23c848d087f22ec182812f044a10fa173d5d708e6402424483050a6e08940878f28840701dc23c841705ce018c27f82032a66386a101c4ff00ee105c17380630406294c73144ff80ee105c1738063040611e4246887b10ae13fc03b841700c611e428c42e7840600a420b82e7083e4132173c2030052105c23c82e7083e146671088470926415227fc5750b390b9e0ae820300520ff420b843d05ce3b3c20f8a21203204ec5538f8c85cf037c101d46b05ce01dc20b820300c50b9e03b841728d6018c1fb8479091a21ec42395c102a24a4caf3420394a6386a0f3c4731ee5012e249887910c211e40f3402980ee105c2e3806300520aec101804b0d0e46dc22c845303f1080e03b84170b8e018c0ae82032b82037a101c02900ee105c2e38063277e51ac8144029809601dc20b85c700c6057401d84790c4a00a49df810305ce1a1c7678203261e5dac00f804117fe517c061859b2df61234300851910f10b9e31280df09fe01dc20b85c700c64efc0ae804b08f20fbc173848f10f64874a7292cb0a22288c51286850aa513fe01486250d8900a603b84170b8e018c0258029236e114c22c8265039a1a1c0fccbdf284900a60148077082e171c031866d0c4a07e427f80df1c4d13fe23c83ef2e920b9e553860d1e7e543c43d82e683f300a4336847907de07e4312860d2bde037c72141f9805207e40254029809619b42e3802889fb13d4948420da43a4eec9db8c70840b1d0cbff950c83f3194c2e3820c809701dc20b85c700c6081402591b708e6417a025c205009601dc20b85c700c605740fc94671a5507e603b84170b8e018c8db866d040a11cc55381f8840b081403b84170b8e018c27e8625009611e41f7904f09fe3dcc71144ff807605748db8457277e3b3c72384ff02064e0c8f294a529d9081627e8625009601dc20b85c700c6057401d866d2256037c8db8e471aca114c64a94e1040a07f466144fd80ee105c2e3806302ba00ec27e8ecf010608942d28ccb0c1618c43a181768b4b13f4025851c89fb012c27e866d0c4a01dc20b85c700c6057401d83ef2ae658644409245154e037c6f880831e7e32549d48581844a4fba27ec66d00ee105c2e380630c16189423c83ef2ae621e455380df0c06200486f404b80ee105c2e3806302ba00ec23c83ef0d2e19b40258ecf0106089427e904f154e05dcaf18f3a89ff42acaf18f6689fb105c02c8b7309fa13fc45f905a89ff182c36c817689fb1a441e3404b8b8e190c34b866d009611e427e820d2e9241da27ed7c321c9012e03b841700c6057401d83ef2ae621e455380df010608946848b730d9e1bec8bd85a50dea55cc43d86031aa6012c2c084fd09fe4fca106c20d11d11a5e3218077082e171c031815d0cda1c9c55381f91d9e1a5c80c44978276125a34bc059082e10ec510904d02763ce20fcc1f901be3d9434b84948e4f190c336847921e25d2489c466d80ee105c2e393bf00c5190e03b84170b8e51ac031419183221392316c55b07ca143e3cd8a84887f220c92e8881248a1224393420d87de11e443d94e50c1a4874a6892cb04561d04287887910c221ec42b88172f0659a410640298ca611e41f780291aaa354c720843f20dd180e06f8f60896b4974b6241f981be438a088c1110d7e18420f3c1f92b65065e309950e82231d0c31686f680c7088c1fb847902221e94031848d10f221cc43081e7033a1224753846918b23abcb9881971baa39dc01c84372cce1414207858f0c851066ae98622871f122423786190cfe116c3118bdf071d079e32981e70c4a12d20f3c22303ce06747598c591baa11bc31190c1083112d6474887d244221e4430887b10ae3dcc06f8dd504ca180a20cc4891ee6019c23786190cfe2f7c323876908310e3e20c90c10cd9018e111806307ee04443d28eb5096a3a9c234862500860e3c6ea96670ade2acc055438f80863a8c23c848d10f6205c1c7954a896b18943d08eb4895b4a0473b40638f4a11e41f78eb304463ad462b8c531d5e1254267913310f2000402288611baa106ca3285a51d4e))) (q (ReplayFast.packedGroup 6 0x8c482a42a18d66415a10bc217017e085c0058479092644cc26788b510f621e400082a1264621849a9841b0b3e3f8c69542a180ce388a10bc217054238448018479091a21e443983ef0f9613bc80486e914950a8610b88e910f64c8c40b8479082e4764114943110fe0fdc8708001027244cc82b8e1d2dbe3cd210bc21705423844800900308de002c45a8493201221e4244862310e613b42fe8a4a8543189415d847911d208a4914943310f60014000881722ee44cc824846f20ae188c2818501204a33ecae64217805211e4559922b042e384480090071ff623a443d91670473503c794421780522acc23c88e92452438443d800500024c8c90e88172266085c82691cf2b6e459ca6d86d1067a0e543fd421780522acc23c823924560a8410b8e20854311e40148ab3245223a40009133005a21ec11c83ef008e17b482a871f19f6018211cc029048e2acc00585c70d2a293210bc5191c2907d62c885891f0d07462b78194813f1a04b24409384523fea00ac3af2415002e014800b1d5e1acc00a404b8aa62ab200ac00b009600a463f400b8016012c13287c3002a00cc17840158446012c00580670f86388434683fd082e0f1a005c00b1416012c005801508f2123443d93230126088c0338e2100b6511c2c6846b0f4614749f282252db9024e005804b0446005423c848d10f64c8c11c818f033a027c709805b1c4609740498c2919562d3c112854f1bd9027e23c848d10f64c8c21b933b01271b1c28e4019803251e200ac26514161cb2005c4ad0096099420b83f7044611e41f7800b012602fc022802f2a26590c9b7823120921234951814310f621e443e921910c20a8491080f901e2598cada926126361bd40e884cd09c207d4406880f013e20c44528015055615fc0e38217107a13cc28886db0fa502fe0338e1c8127105c1fb826518c2002c89986b300825dbc6148e1b284a16f4711400b80164ba470e95130462511c82a400b88f2178c89986b30016010424692e710f6388c40b8399017e37b40499651147d178ebb78041226512b602582650e5a01143a64477847a5742031c68700c507fe260961c817f11e41f78399303a1232031c25d08c25092025c02900963a8c34b804b03fe00cc23c80632b664002031c4170bc63fe405f813d026e20241fb404b83fe11dc34b802900c63ab4014804b1d5d018e1118029082e018c256866d1d6912b60148479091e21e475784ad00963ab2256c029095a3adc34586ef8aa22ab2256c873005203b41cc8173278a12b234bc0df03fd19c66398f070c5705845614593873220522a2c6190b2511de67081ff8a8a07fc0148ea283ff151423b90090a8a07fc34b8e1083ff19c4377854508f20fbc111900128ca401c30592551ff218ac2468f2910f6054c0ff46fb956648a2338c545200619c42a286b31c2119c633886ef8a8a3fea321c74f0f7915162a284770bc2190c82f8b150f45190e23c8bc1000244cc82b45bd873211e4246887907de5c822a2c47700523ad41118ea70a8a3ab49748dd52ae621e44308029216915160148479091a21e443085451d6651943a545458052151223bc4770b7a190c7fd46c5a27a3fe2321ccd90052088c66d8643200219b43778e11007210dc36246ef80522acca89464388f2105c246887b26461a5c708864328ca0fdc80386c784625b7234bc6b3200516f623b8697005211e411185bd0cda40a45e080010e9916f624484792046123443c886110e61bbc2de86c7204916f623c8417205216f431583f729b21c62377c4790a563852362c4690912103c20884bf0b0e2d9234bc02904461a5c33692e90a322c54710451988f20fbc28c8bc111d23094614802d0f691a5e0148479082e1a5c321946507ee123443d93230d8a000489986d1209a1b6655996dc8da308dcb6e90488d8b2f04aa6904c8d2f122434b8b151c391a5e23c86b32266386c246800110f22f0443088730d8e3882338d2e9044511de23b8223082e018c01486430dad19b631282bb071d190e21b817c8c6313bcb988a4b1baa17f60b9927e8b7b3404bb945818992405a295c02f28b1146623c802f178113fe1238b8288ef00a4753446389de5acc249441d916a423a0a5c14b23750b9e0b788ba855b16842de429d866a4bf2101c43d146900a68d6802882231d743dd8ac280530a74033802904060a74088803b082e0ab423697350ade469442682252a3e4132156c02904060a7428c81110076105c21e8e41109a3b3c87190a30c1a08bcab884771532439434490e68223019c20b82ad08da46dc1fb8b9b08c6469415a8835044a05dc23c848d10fa488443c887b243a4a4c088841d05ce3ce220ecdfb0c8639ba156cb9b1d9e05dc23c84fe853b14ac20e88350b0611b49df841707ee0a742c082ad1ff116068098f33245a125412a843f209d1076295829d0b024004014846d082e5cd42b7841d20991606014852b082e0a748da93bf07ee1a7c8008d6b2312404a295c203053a408a173c7f329c65a7a14ec519040600a414e82e708da1c542368479082e5cd42b7852b277e0fdc246887b252648742c08225246e05a47fc8111200d160643d921d22d6401a295c417277e0fdc474887b243a5344a278e2085cf0b9c7fd8479082e23a444092450b020fdc295816920524bbc806452b808e00ec29593a88b03) (q (ReplayFast.packedGroup 6 0x188c30c82030052191c1a38523075e105400b915683e7404421e8311161505160f981448dfb034c20b86fd0e231a0c12e84891fc64cc4acc950523c200a42f746fd81a609940e6845a8dbf222c0018c1a8d8f04ec73f4673844e0fea069c00b1ffe034c23996c90ce651ac069467381a6002c34f9011207e002c79887f11f31034e06983e68bbf19fc30c84670d2e1c9439586470bbe19ca357c5050c4514ee01a9345008e17b429d45a984825bba1f1c45d07c619e2069c0d30d8e16a423786230a02105c244927f030a136499886af0dbe1bf46da81f5192a0b2c10446fd8016105c21c941121ad1b7e20b83fd2fe91abe0238077071e00dc2f645a98016034c363846f0c4614147cc903f2b923cc20fac03902060584c0c84c1262e13540fa4421a41e5e4a069c6af0016386406984a5001610842d4804504464c7498287d48b530114237800b0c32189432985c70cfe2c7480882330b51108606984a5082e1e2437e40d3a04e002c0698e18861f108495240d3805e1224005850d01a60c3c33f861928621f9c8c2902108d6286c95294430e6a12a427685148daf06041be46c7894a0bc400594650d8e41b49048139027e3d0cb6f8fa88d8f0bc4a3287108b53587ca0a95ab17de1f843f281eb0daa218491085a927fe5e12210c5eb2a550c3e2c6902085e3034c25241f1a3ea553478a40e382723cc2069c2f101a607cc235841701c607c4b9a82038d06122412e95050c322f7c23586231fc60e042f181db23c24c5416c82c724d20c620f8c06701c507b6235861927a2192c32786810dad038e17886ae81a7088c312820305e2194c00584170d8e40440a186df0d061224033825d1fc610f4a82859f2f5e4524810807d0fca48843f088610016038c6778e19008a5054bc2842103e207b45ca8ba301a60c3a36fc6250406002c363901102860bc4904906c8d8f189410182f10d5e08f40058c852042002ca568f988d5f002c7ff44a5801640f2178c2230c4a080c17886de882311fc61a42f1882e002c312820305e21c54114846b0c46122403b82650c3212945ba864b0c8e127c121875f0bd61b1c208903c894b36d4023803908d6188c2c486af11e21292208c46b0ab656a42088b811fc110460238411208d1c5631282030e23002c114903d11da1bf600590208dbf002c11494191c311abe23586190912188c6da8bdf18561caca66850a882304fcb6e87e90fce491494c83bb25390bc611186810c4a080c00586fd04521b7c81e803908d61a0482382f1082218fc64590048b8312a4b2342f189121864a2184ed008e00e42358681017a1c44b6f85532a8e4cc452486970b8218fc3578aab1552172c178471188d6156c82e8703171e18fc5ba84a92bd604fc7cc46fd882e10e42a98a928dbf105c23586df0c7e5cd236fc22904ca002c31886db841628b234bc50b0ad61292336c0a50146142a287d54708cd1156051802a86f70edc39f870307f60dec3cf435f83de05041da835e8703533423342038406002c821433788da1c52101c66d04060cdc11f83e6866f002c20b83810d2d099ea608ff884070f9c34f84730c4651ac30c84890016105c8088267041618c410197350a1e1a043c18c2b2292115432283370c8a1a7c20b84890c3230ac8a4800b202228f4519833114610cde61e833688ab1cac01d971f02a2142c25e84548a1f186424483e50b162cec31f85e30a1d162e37e90108407002c1f382670c62082c20b820284cf11cca35803b0c32122402395a70dbe49fca7085ed04be5b2438f82670d022f7c2c5426788e65b2434f84892b4e097c12794e100164044a35841720ba143c13387108a1f11cc311861909121b6c98a8c2a84cf1a7ca3583e508e6156c182864104ce143c5478fe08e3f105c21c4711a1123ddc9168fda8dfb1e6cb3a8fa88dd3133c5d64337866e28f236dc4732c7a3c8437386d78bd61dba19bca2f066e28c2318c6311c311b463c5818b2416007c09246c7adbe142a336c66d044a002c20b838120861a5e132800b028a0ffc755466d8016410c00583e70d3e40441138ffe8c6352fc7ff4605844e41b22fed4bf1d450f9e0058eaa87030e048d28ef51fc6321437e83e68bc70b4c8f091fe8aff13b4a0e457b892639a208cc7f3264604e408c45779bda04e46ab454f845201ba28ec46f0c32484c24492b70c4514660f08c368a23050c7fc44f38452430a266c13f027a42fa25bc047095b387c04b447994d22c4a20dc23321dd10062379796878f130ca54439589824caca8c9592870f3784bc98dd0867b0e1c1c4839d064d0a7e468964c844318643408672842f0a7c11040618aee12dc200402988de1a043d5400b8052085c7578029042e0f1c10b80291d5e0cf4014821700163acc474887b18b2315423c83ef1ee6019c7538ea300720e540308eac878f1acc6ea42ab8c46140c280857a8017085c01486d70052085c1e38ead00163ad423786231d5e13b4244927f02e60aaa005c00b0052085c45a8eae878f00a410b8eaf072b0e5419e4215842a09e21cac21700521224249887910e62184318433d842e002c01484791d6a1684ab895731baa2204468806722e63a8a178c48928ba0b1451b8347060e0bfc30242ab9496481424a42a180ce379a10bc417042e002ca89802f199a55c41508a0b07ee1acc1129003190a) (ReplayFast.packedGroup 6 0x5aac818409f81a6027c7548061037a13bcb558ea30926127c4408223041652fc92284c71d4e11ac17f824f04e608941138ea525a20d9475b44c79a0a06f6757809f837a027c069903308f614ac7fe4221a44a4a8a0dec09f01a61224341825d2a0a1ddc81984ef098e05cc8c8409fad56132c242802f0c4a0aec30c8d1f0a6e11ec27784932aa248a424f887b110221e411293230f9e21cc9b792a3025e050c04f958b04c2097c1148ffb1f223ca423580fd03021b5c2a98381037a4b1c327409f844611ec0298221013e167ca63856f0a763fec1c68f288a7752fc2e945378a6e088c80180a7814e562a29bc02f27265d7c7fd409f8d02027c324956110423caa265c02f2f51131e23d978f0919127e23d8053090a16cc34e842f0eee1324ac243658aa641741b24221890a08842c0842e889313242a442ff890a0bfa1b2c70316b10bfe029809685731cfc2314191aaa20fda07fc4a92e650186069806700c203fc23985370a7622eca09815d02e640bc7cc903d1e624d24a74902081ff01840c8836506460ae407f82ff1e621e2c81f96370fce4a6494d83e787ce411a208c04700ce1224998841086cb0ae407f806105fe409c81e42ff80c2019c7ff42b980c23aaa07fc191031e03fc0308489204231441b2419180c206447cc80ff18a21bb20c8c0ff00c2019c7cc8fff1d5640f4b6f93491e6240fc1149021027200cc52f807e81ff0184069902e80c3011c033848901a6189415d806108e614dc01a88bb060a569c2ef815d0482093c12f87a504f63ff4797922d201d018631282bb01a6186424f85c101fe018419186ed03220ae422482ff1e691126019847b00ea106c38d960e85735d947ce41918c4a0aec3768c790a020c8c68f8047091239dc757847b1d1a124c0bc88790e9a21cc75292d902da132433d960b0be2130c925811a80c31704069849f01fe18940c882b900c10bfe93a96368573019c54f82b880c33ab473b84f500c23a343b7849480c313d46298c572b2a088c1f68d1f0576011c244927f28ba025c757817308f6124caf7887b10f2185430b929310ae21cc98780610a96153418382ff0992132c3bb975d0892582c21787d302761cd4ad188f3177a1d1a0c8c0672dbe06442638b050573412423d86fc83233ab424a887b10f221f4949887310ea3abc23d84ef008e1d2cb6f8e8d09624aac0c884c90cf60ae20c8c1912f2103fe31282bb01fe0c8c63c8bd11d4e3cb4812847b0dda3e5409887c909251bb61918d1f2b2a011c03386ec81ff03fc3da47d1a61a12523e4c07510f6000c3e3c7f325bd1ed6244927f269240940b98ea720463cb423d8229027201d4001964081ff122430c96df01fe3e54811927523b23a9a2e0c0d3093e3aa42e0901f2eca40ca2e0cce90c4a0aec24486192886574c11485c11e5e40c409c807d0f574c8c43d8c748b83122430c944309da00e42358ce90c4a0aecb6f832307020fdc81885c10829127e31282bb00ce3ff475187ab1e524d247fd849f20061ed4a6a8f908f6b019caca8cdb008e1bb6244959924fe51743768096893f019c7fd80331e52127c80047ab80ce122430c96df064603fc7c89001160a3fea3d2cd1f082310442dd47a3839600ac0598ada8bbf569c12f80670a761224a7080350a6e11cc02386190cfe2f7c2ef8c128f4341aca32907e8b7716ec04a46ed98f2140c09683270dd9127e27a813929ed0d9630c944317a20d9424f46ed98f2140423786192c1610bc2f893212b46191cabe86ed04860f3cc04479f9de61c0c77c478b9e6204c4755442797fe072a07fc04d08d603fc21394428edf21ec09a94e68e9b57f4ab34427a46610cc21394cc8e3700cc91497b1044a1c6a3a5c03708a91cb6a63842e8ccf29548e487bc86cb5654242804d08d65ca491984330b1247f402b8427093a0d9433385ac893f1214026861908d600e4b9492330866510c8fe8427093e53348f1914d09ae05c4164937a8e4f11ac1c092328e4b0ed47e9471f9ffa089c80747159d5208b4807450b8d2e142c250867a8dfb181c91546df828601d2361c12d085d1abe12186488bc704ec1b345ada396129603882090592135a22dc11910f51046023924b0592036c10493a087cf00a4909856f044a0a6a1b3c4f5096253dc36f851685e321ec94998048407191c39a980483f3040c98b84c102c20d9c1a480c6828f5c8c26a85010a81034e0a380d303e709940a283fe828f0f9c06986190d0607cc60b82f1047a051c00581f904061f9442c800b094a4e448104203a0423e64aee903c83f3034c0f986190d06305c1788265028a07e20f9c00b1d56116c17881f301a609940a286830c32080c235858d143609742448fe30c4611842f585ad0a0e1b0c37397328407116c00590110bc636940698fe300ce167cbd782030fc221843578411241a435a357c0d30016445472a847f008a4ff47f145e388b60bc42f180d288b707cc191c46f0d5d07ce0058f3103e61bf40b8800b20223edc069868304ba1224a82832308b51bf606981f305e2178e13281450d0618640fcc48903f1116e1888b0e8407587c81041f38016404437e91e908b6105c0698265028a11bc00586830c3209742448fe300ce188c1018bdf2a0a0c8c0f985250c8e178c8f082d9058e0c6222dc0d304ca051422d42038d060974244950508de)))) (q (q (ReplayFast.packedGroup 6 0x189415d809f075a00a4012809f01a61864819847b014e09043f6816f227a48dc016856f2f62407a053c0d303da00a6012809f0c4a0aec2398619090a51a428080a70cfe0d945ef85f90051029e012869f004a189415d809f014e18648338061019a38746f68e111c261fc4a358dfe819b009423994690c32027c83384f91a3e014c03086250576029c10585010a0609eca5f8299019a08548de803d299658ac0148559097e148c92483e526563c84b05812d0a3e460c1c5824f203a3cf49168fa4842b558c51840cd88f6186483386250576029c239946904f6014c276848507da00c424797b110f622042b79245005220f4066809728a22dc2066c2150572089c08c80cc8573462478a4215a03a3e4c1dd8214853340541a88a3084f73fe48018f2928d63e4408cc4932c2a5e4a053c47328d2121430c8683047e2d9c5ef9213264216e495b409f804a1a7c012806101a6029c70b82990c4a0aec1ff871f08e6188c27684890cfe40c480786192066027c79795470232407c018849a813f13b48078ce90c4a0aec55385090a0e09ec1fb9201203e05047908031013e53d214cc0d3014e07b603080251c2e403c31282bb07fe3ff4105871f297e0e8c81d86811475064e3988320819b0e8c7d240a7804a189415d801b00c2029c70980610c4a0aec01283ff1c22386c70e8c2908e651a4249887b25260334a358dff0fe205049f08ded09525334b1e40cd80c2189415d802507fe3844239946928d6064c6ff87f11bd9029e01286250576029c00dc47328d2014c00d821a814f009414c80cd246e04bc242803d03da11cca3486250576018430c80531a3e0ffca358381041613e4177872b0bd6155405383e505722d241558b450f36302480e40cd804a0184112823f019a404c80091b5071e51ac7cd438f876a49b2066c061004a08fc105822505324efc2aa80cd297e49b45ab86810c821e6c5ad8f930e7e3e92066c025047e189415d8ff920063e44249862d10f61a043f980cd2f263ca214cc02500c211cca3486250576064c14c4365890a186433f85b3256d0bc61788492834b08fc0d2430f827653da13dc625057611cc5538381061e09ea08cc4890c3219fc2c68bdf02310c3e0a0857d2c79029e30c86810f0649f200dc47328d2141c2848d1f090a1864920867f0b66480413095611e421a7419080a70da211cca3480a70d02186432287590035064e0a8819285570aac5a4429988e651ac01d829885df121428542b9a97e46d417782670572402a14cc053090a4cc447b85bb0ad618a210dc4850b661a74217872b150d069601d81512e3d064e68f8053090a064c28385090cda00eca2f8407298e17620c9cad906c10336242861917be11cca34803d0702105479086e702a2006e2428bdf06c216e42b6801b0109029e09088f6813f12a40c94025804a3aac03080d3205e027c2378cf10c4a069430c82990c46029c7aa9021088658d48ae821b1639029e012806106ca034c817809f053218c47558e191ffe32a4798802f202247cc09b82330fd20c3c922902107f60f9a04fc061013e0094069902f019a40849c982231ffe3aac0538e18819b009404f8fff207a018470c80cd1d55027e04f8025207a3aac0308e19005e034c817848519e218940d28619047a0e3c810846b27d22d9c1c087351e6204e427a965688330ebcabd438f813e08f4012903d1d563214ba68f98813f0094755903d2022050c1b2838f2042009475580611c3200bc7ff80790fd24914069902f27264044119863107f6411c340820b08d612146788625034a18643c182430c960e0404f8f30871f009481e8c231d550d9601280d32d5640ba195c7910aa50a662d9848500a60a641c743239482290c1958a44861f0184b55820b08de188c28085031a3e0c3c05e95cc861f5aac1218b4085572d6c3ca8b5c823311ac1878646813f0c4412191c51671024e2218a34804b189415d809f071e034c012806119d2027c23786250576024c155901e8127034c03080251c2e3aa4017809f0c320ff421e80931ffa082ca5f84892066124c23d8075169621ec915812f0a5a215c112981081273aa419187111e5e0fdc1449032804b027c31282bb071e027c01280611baa5aac2fe80931d4e31641b240939d4618640188eaf08f6123cbd888810ade49140498ea5227a0894a518272812700a43398eb6804b027c31282bb071e027c0308619004a5aac708811901263854614836588de189415d8418823311ec70e4093806648acbd88225046615bc89e8e12804b027cb55802508de189415d8d1f0c46140c28092b1044a04643b48b6d0125046631282bb2b9a2c22012c09f2d5611bc31282bb00a6347c311850102321a040128769256208940579266804b00bc242846f0c4a0aec30c8365044a127c23d84932f6256c443d80750ade12a4057812f264216e42b6960b229a009224fd003046640521b2c02f24de48a43f4847b248a400c177901507f6416208ccd1f090a11bc30c8b1d023215bc0ca885f253e587c112864d0a3a16e499042ff8c3219fc5ef846f08ce17bc8608028843719a40969182823311bc2a2409f80c2027c0698e172d5638446ea8e1b1c3a124c43d8817264611eca188005000e562c127822923b2046410d8dff1bda0c3436b409f813e3ab417f860725610bfe04f80d3037b) (q (ReplayFast.packedGroup 6 0x7e43c991ab17ed02e622485090f22006c05c877907fe147c5fd85efa88e0caa1ffc0b90ef20ffa206c50908d61e4400d9249233256a490f87091796586c263840d05920b1c35580170882135c2b3842e8bbf1e445fd91d123f6177a1ffc79100360ffc8fd8ac087ff006c3c883ff158209ee8e8827a87ff132c56041f98f2217ba05ccaad01720894284940707fe11ec00d832b1d6a124443d932324de07e471145ef865a177e2658be681731424a0383ff003602e45264581859e330a28fd56f23f6286a1ffc51f0a1211ac3c8801b047a1b2c1ff85590b010ffe1ff851f8036147c29545db84aa08a42e692968bb304f4b1c45c18c76507a089c22d0225160611e87691a5e11bc3c88539057230cc196456d9a3e35fa2b4d56f0f0e1cac233452d8bb6124a285ca6308cd142606c84498f22156455643ff8f220fe2161c48700a61de423d82c28717428471e82ef827a4dba161c87908925274439824f0b3e460cb00842e84eb17cc7ad41af8ab21d9a0c3c23d00e503660c3903f0a12235c0c3801b01b206bc13a9015076e142c161901484eb061c06c827528d63b0a13ac1870a120364aa28eae835f3f1c75740d9830e006c06c9015035e0edc119800b0afe00ccb0f87e9248a09d412796d105dd06be80a81af006615f47c58d41049e002c177d58b221506be80a8f6320e204dc0338e43062223bc53c852d2195036628481870036059c2b6857f0ad200cc00581670ed2147c3c8910b2862121c3f2885907fe39ac23b838b24fe0cbc17781af058e03648f897fc87ff1da41ff96688aff5a2c27990ec8adb142400d851f030e41c484d81670ad311f4019876907fe56c2284c187207e14240c390250ad22a9c00d8f0519ae15fc2bb45698036061c8128569202a15b46538ca48adb00cc39f81430dbe111cb2b4569830e142481285690ada58fc847456d830e2a7c8124569829a06043c883d114c914260c3903f030e006c2b485090ada51ac77d456d8a12142ca35901515d63a0c27a96b68a1751ac7824509a02a01dc5758509046601f4991887b0a1600ccb68856c8a175a2c2454509a02a142c284857d88fa3292284c077226e3e2c39f85091b09142e03b8aeb202a41c486f80670e7e142a2b4c18700363f1c2b48efb1d06335c76c8f0509ea15de1f695288adb23b489b45698ad211f40c386130ada409205fc0bf200515b679a9385209115a60c3801b20ad0de627783ed09060de22a6c43519310736691823d192d061e3c8801b039a1e348e891fb2e1211dc0c391830ca210ec5eb8bd90f322ea20e6d78d0399151e0298487012e1516127853b892a1126243805309061de44408879293a2344439859f178610bc22784488a6f184c12a85cd119106be3c888f71932461c0d78435058e487c5de452d863e23da23bc78d2e12061c78b41cd8a3a073400d84768a571e44025447788f640acbb0946b1d690d0e248887b26462da4b0f41cd803641140e68343003640ac804847b0036551475a801b197248aa1a1c01b205640241a1946b054200c477f8ed10e7e22421a1c06708f60d0c7328e3b1a7a52d21a1c00b091a48ac43d932326de342c67e822d216d073600d81cd0a3e40220e6c1cd0036148c1a18fc71d8e00cc607909486873f1c3c8801b047a0f4423b82972e1214ac2e3849310f6215c1a182a12a0e3bfa1a1c791032a15bc1a186488a5708f4111800b192e348c81c4523803640aa1ffc3ff09522a8a28fc7910ed2305c0b3823d07a234ccab794371779147600d90448a2300cc4a4450b8a16595c22380748a1700bc0198e31195a5adc7234509845a3c12266c55300c1064e0c9846689971e343c382c50d4e1c2a263c453214912de0178546893f347c9be449b88ba0d1a1f1c46507c5101e03b85768717019c25b42bda97e388a039c2bd00e50bb62668cd481a30bb406842cf859e0e2a1ffc46f163901ce0b6807287f718942b443e78f2242b21d6c60d18bd0086218802087470f745ed439185da0e421c5c2d90ffd035621980d486cb0d940a1813b1cf90e0680a93ed20210d967658f51027242c21a8c3f71f9d0d3675e851120f50d161a28ff904523b2a1a2c227045a3af20bdc05302f50ae65fb82b917f10d0e8ed8298867f0e9ca9d433385fa1ef2197cabd15821e4c55f432d97f62fe43ca8bb086471c3c3de42ff951229e41988abe85df2a2439b8abe85a30b441778345067229ba177ca43065e2912168ca1d14320cb450f42b98f262fea0bdc485012a492c0bd429995122af43cb8ac084f72afc55e87991511034e069832284372c445808b0706622c0a10acb5b2c222d620f9c033199d07b67be911d0f623be20d5c18b241505ee05e84852b164cc43348cd081a7034c199962681a7296c19f8a6e819b2a340bd83310686296a04fc09f2021029e1d783ab0cf1027ec1086c71ddd01865fd8bf70f2e2ec2016d25d248500a60148b7903562e7c1998ba080530ec45ce8b78804b2984524834d06662ac44698a72803700a4069902f004a11cc30c848528d2006c280802d0cfe16cc34e91ff00c20bfa045cd2d0115006e012869f004a00b423994690036014c10d401b88e651a4283801b00c30b44466402d804a1a7c014802d00c218c4105802508e651a404f8f31202213e41888a30813f009423996c8805b07cc0124029804a) (ReplayFast.packedGroup 6 0x33fc9ee818302fe2efa0dcc10906d607b40238037020605f49888161303217b421a85f509aa54dc6d48ba5037201242ff92ea83db0dac08481ed224a36346c7810302fa4c442fa8ba507b507b6810836b0212103488e84b1053607b2206c047006e040c0be93110bda10d42fa83db02e62e946c4855f1add0f6e02383cb812a4fc46ba84c686d70dac084801b208e06ee2a8875d0f76011c01b810302fa4c440b093550bda10e4a00953703760f2c1ed8487025a4db461d436b8212411c00d81d7808e00dc081817d262217b421c8d1f090e562c47b924b03ae06145df92512b225a34063864d17fe453c217429b830233fa137d19304dd06b63ae846f2b120dac14d4109881a04248034021835a1034084908b08f63b140108faf001642042a686fb1c5e00bc1448f4b094e554c0208487012a0554a1e46fba116002c84094c5094d09c696c96bf11310086084840d201606b42a6865121163b1423d86fb1c5e00bc91484a7004209c237dcec50df6531483a46fb88f648bcb3e84a92c3a3cda2a6c109081a422c0d6854d0ca23b1423d93491c5e00bc37d4651a116002c840454da116424c762847b2ed241d2084c109235a1942006c0070019150e90e92930e86150c28a4109881a1dbc3c181090a9a002c75e80df0f263aea2a6c1ad0f0610342a687628f27562c47b83ab2f5a1e2e0b695c28ec7124c43d93232fee38422a6c40d0f0604243c5854d04f5042620681091d450e0e3988382894b014c243942d08aa093c0e183fb29b504263b18793035a1e0c23d876f081a402c3cb80df021200862a88021094904260848e268f2f1e4c3c181ad081a11ec3cb8c771c591e5e249887b2646183434e9352821300bc08492288ec71e0c20687950f2606b43c1840d0ec51e4e20687930f051e560058ebc8ea30f548208181192a011c0af93310912091c104809705625a5c1bf87512e0d1e4e3c593c704f51e2e06f8ffa8f0710347ff477788a61174103476f881a3fe411792a88ec708c400584b71c511c2e2868c5b09824d5427b81031a290f860a184ef269241e41f0888b112a218494f8e45289919fe11884ef08510d360058ff920f60d343a18462881b19fc06f90290e1646b4206475987ee04f4850474d9a3e3532206c0df0cfe103411b8ea68e8f15441ea93548e6f002c81c471b80163aa2388c47f11351c2e33f865101be40a2328c67f01be1944811470983de1a74ba246fd8aaa2d5a363c54b09920c22328c1ad09de1b1c23d86508ddb1214ba146df887a2f32368c64d085d1b2e005901e89471284251812a8ca3124c328887a8d8f19fc06f90208d6b002c81b46af84162d5a33fc67f0d5a19fc9df97ac8d4f52fcb16469d800e57c2341d2dd2c790816bf286bf04091a06a078f2e8cff091c5598a4c8cf73bb42a88ee28ce711ecb3593168cdb50f4940466b845609245c6465192525392327c81b09e119368f194230195192e09c8b22894b0f54174876102ce0bf46694429828657d20efc433009a00e42b88453085249648f181df094a12742fe9688894b453425242e98aa21d841744635a1f218b62678ae117e6138c5ee46238bfe312a2fec6ab2669145627787430a29177e277964687ff5cb491d42eb899e40ba128c4db059228a20ffc2371d5501a60348ae709be13845f191c3180506b60ff81ad05d6088a02fc27300be094c12880f1270107fe0d685df03fe0ffc81245dfa07e06b401c8619009a10cc2b8845324b210a42bfd4c708490bae10582eb147515868aa964522ba15849dc42eb85d638722a6c433178e53142aa43ff983a2ad2179c43300720bcc24383ff22b913ce43884f322150e7e1cf90148a3b130c25d8634835b06b480141ff81be43aa0d6c1ad01be40920d6c1ad207e002c2bf81ad0a3a46f40ff402188d2585c10383d52ff200820ffd03f0a3a06b4974800b248e3b948868e4f005e2f040ff8198835b41542ef903f0a9a147406f90df0016432c47b818500a6121c4948aa71ec658648768aad0b665a340d6803b085e478c6db45df8a9a4efc28e454da0aa177c81f854d01be3b649578e428bbf177c81f854d12063abc2fe847d178200bc70e45fda55e39aa2efd03f0a9a002c77292af1c9d153682a85df2b2a15322efc5df207d147606f851d204917be01a84350cd5147681f851d0c3210ae243843100a610ac2d7803d11d51476801851d20a915fe92391088a3b40fc28e80df1f8a3b6411b800b219615fc721958b005e1ad491d457f8016432c76c95950afd147681f851d0bde17f4005852922163b9472782372da517f62fe8619801640ca2fec469086e00e4b33858711d517be48185df80163b9428fc2370819147681f800b0a3a147c294c4311931147e43883f722025dd4772451d92060fdc00591011dca112611b92d6881b091c52643ffad46109215ec0b9057a142400d87910a3e36fc28e42bd80360af4195c7790bbd0af605c851c83f311acb2d8b768173142455685ef00361e440fc91fb2f1a2ab4005801b0f2207e428480b906561d8c294870929d64da488740b9955a006c3c881f901720cac3b1870926d2082c84e82bd147507e628481f91436006c3c8851f0b1a02e431282bb155a156419785530df254bcb1e8aa302ce1aba13dc00b1ff907e600d81f90f220cac206827b065d07e63c88bf90bbe))) (q (ReplayFast.packedGroup 6 0x25c1278c95049207a4bbe90108493006c05e8103277e325412480bd2692122493f94bd2b325b7c8e293310036012c06c804700720824a30830705f200a41a092c50f5a1e8a14cc0b300550936005824c83f308c40fc424d869a41f20fec47b215d07e692a844f085106b626084f681c71d0c071417d835a56c205ec17d268a0934753824d03f205f49a2804b017a0dac24388f703fa536418f8243016e558c521424d83f205f4026804b017a037cac5836b090e23dc00d846f22c203641df85510eba10bc26b812d093a14e2108c0eb009507f6025874701b105f60fe946b03fa012c0be80eb0d29080e01581ff8d7a072a0bec04b2b4e19a49988489008e00d40ae817d192a03ac04182090872091415886d083fb012c05e81f92b160dac47b81ff003607f20ffc487008e11d434a86690cca10bc096936a83fb011c243924b2b16496c64a41f9809603acbfa41b7801640c20b1c7ad2d8103ae023803702065b5a06cc69b00361a62060c233262601f2056c5a10072220443e87cf10ea17442ea856f03d2105403584a901d613aa025c0ad0182519406c803900961e445e5801b008e11dc556832f05321da467381b728c201aa06cc52b0095030605680d9009502b6056934902c6030435a4163a0860306056829d0181038e1d49289089e5ad2060c0ad018253140fc40c181823a8c0b180c1009602b40fc843320021cec07195950cc640220fcc163018209ea0b1cfff0183147c06080ad26921c6a071c79104461c0c5eb970d17b1030608180ad01c610dc01c804b018210cc81e84c10f222f2cb1585fd09aa058c3818ae917ca137c5f941638c6a447a071c1ff09fd0306081804b03fe143406080ad0e76143401c879103f23aac0ff850d1e62038c0fe40c18f22404439e824d040502b60569029015a03040258211268a1e4435a97df209a12c4550822324924da2056c04b04224d143c88f7305520134243855324960a6c0b1969b20460a7c05642a99ee64d143c880470aa60a6c0b1969b2686114c925927f297a2fb414f8bf90e76432426790de853f1e44ba896832af6018214dc79107ce1dc45fc42118422129c1088ffb04223a8c06083fb25a50846382851f0ea9080e3b88b9081833ffc8219021009603049a280350406084439d903c8423040c3c881f9207a3cc425884f514564b2a101c0c100964d14808873d0f221dc408dc55317f1030682180c1046e012c3c881030406057c1548f731aa24c4452790d71ebe084429b90db09124cc4a2e9599048e49fc825811b079e0d8c5c64211a1aa154c3254203818208dc025879120221cf47b98a4f1ebe04dc124866b15f62e44297855283fb5a44aec41f982be028c18e855328be1dac5fc41f58036178439b41ed879e0f0c16f40e381c640f20ebc2d327ed06b625484f682ff12c40f9404b821251ac0254069892e3d1c45a8f488097042400d804b00e204240bf8069009606b428686250576002c7768c670cf61d740fc84d1178d06b60bf8069035a06e60058ee4835b04240258251020601a400d817f19ae189415d9465035a06d40058c671dc613bcab9887b110221e494987cf02fa4c440f482110372075c26284bd28a606ea0ebd7330ade175c26e84e115b906ee23584a90816080a0dcc9dd17e2561c32a8838836b002c77541ad9e163b9c2de8efc82ff01a40258109003605fc038c10300e105fe778801b1dee120c75f94651de63b84a31829f10d101a6084804b0036040c038806902fe3ff4005806882ff05fc005801b020601c4279417f88f6006c0818071092221ec2e6873680d304240258069262e040c26094c5185a05842c881f5018e0b2c37c8da905d24752068c06b05923032034c1090096519400d810300e20944068912321ee447c2d0817d262208440348bf081a30424025801b020601c4128946502fe4c4410880d1222e43d42d084cf17e10346a328103262208445278059205e133c5f68ae117e21bd42d385a11b223ddc09c8b21035206d4068407188d651942199729246601c402684bd0b12453c21684d705b216b20bfc10328ca006c02c8d9f2252368488d93492622293c87e82111ef6133c09c825117da2fc45708b21035206d42d180d1966a2ebc1c887ef01a1012e0dc804b0212006c312817f057606ec0d68edf18c618aa0d6c625057619c41f68625057605840eb849310f621e442b81ad06d6235c77685931d15075e63d8ac31e2506ee0258109003605fc31282bb037206ec76e8ed71db20dac2de8ed28377012c757804b021205fc00d8eb5059a3ab20dcc04b0212006c0dc81bb1d6d06e60eb8eb6835b1d742a8816109ee30c4a9b417f9d56012e084801b0c4a06e415d804b0b8e0dac45081ed201605fc68d907120ee1e841cc8a6d0c5641ba0bfc625057605fc2a88111025e059c03781ac82ff05fc84784b10f620a6c7a3417f8c4a0aec1b5817f20f612c43d8829b1e8105fe31282bb008e040c0be93110bea07f40bf83990796349c1bb43cb87da13bc6e0417fa12a34c4258817f0f623d321bbcba5079507b6084801b0c4a06e415d804b06d6002c0f690d10a5a432a1b5c047086a347cbdd404b8212006c025836b0376402a1b5c04b03da1bbc81641ed8372042400d81ed08fa50820f6c03328b206e2025c1090036075c02541838aa20dda0bfc103006e) (q (ReplayFast.packedGroup 6 0x39da066c03f1a460b1c164958b090e014c28680b1203236b45f08381005612a48f19733233610ba058c10519fa014c65b91c507ae0b1c164803f090e014c0c880b10056531cacb8be0816302c405980d3019a092c32297328323287416881c1143e092c2a9833108d6289c31d874f0d2e119a0a5c3612731020e04182b5277e020c0a2819102960fbc305847d2be20e7a0a5c083028a06440a582b50c1611f41f795f12bfe13b427a8e83030223d2041c1450322052c23e81b3234a11b4112823b01060fdc055873306b9020e0a2814b010606420d9c04301060fda0c8c14b03220ad49df8eaf0732291a0c8c14b1d52501c81b414b927211f40c8800b00ee11f40a587151889052e23e933d0016143479783d1030205340df8553029a0f44185818111ea5c74082845d08ae119418d8581036635ea041c47d1d5246940a58335044a020c79741b9844255ca0d3c00d034e06e415682cd1f4603d475a846d007a021447b812f10150a0e23d860d0d3a0a0a166c1a7059a4b3c01785791fd50b36166905f280e3ad214cd15d00a611b401e9645010a531c14c42cda59e3e8a156c1b90e6d076e01f97331842163422041b9ad560034156825d0912006c0d38145059a0ba40dc871b08da464499881db08825cd4b2291e12772187c33b867d08ce1a241d7849a83b71a1c0ed42eb81ea066c08ac805100e1fcc9109501022906e641a81b885d30fdc005814508f60be417582e9065e46940ed822504761a24399901c865f11ec0058e7d091a4a84a7941db84ba1184244919125ce013c0c68c6f075e029c14a86750c42187c0ed86e285f320d438d42eb825e04d48dd8e7c85d31cec23142cd801a069c16683f6855b5aac15642cd84ba00bcaa7813f05971f943f39221253203d478f962903350ab600d86b4834f069c156429b87de0a6a156c2ad277e3ad2159c68d03990ab639b8cfd04220aa6991887b0926415a14fc47b2f2108469518f3a834f0514124821100c64644b5584890036143415691a5066a46ec112812f0352069c12882a9053e038c80a429f89de038c14f42ad9d5e124c43c860d2e763aa2154d3310d1249a462687c4853f11b480e8d3f0e76224a108d191030205ccb55801b277e3ba474382111e05094623685eb15be471cb1e4249ad56002c00d98230f5649ba05cd01d017240520fad823245106b612886f6810713c4807400d9c2a07d40d6800d01063f4481440839d9e2a9c23e82490b3900360fa847d035a020c0068f151d9e3ecc5cd821b1f91003615a847d0a1a3b3c78d8b9b053e13d400690cf203223dc309831102e60c7c48b93e727190a7e7a787491ec9003623e800d2c31020e14f82b51f2a3b3c0d2847d219e4064029958b0282184c12790eb09de00ec0a88455010624240e18cde853f3b3c23e848d10f6487447f900c853718343884283891a554c627887a84a30c44a844249a01a086e11784f0842313d49ea42078c2620520d6cea71c2a07d410381ad03e9081e005901f08fa489c9518f9519fa3cb20fac00b20565aac80f41df845a5dca0d6c47d2aa1058e67e97072b15040e398846681d703641fc40bd808e1c4c311806a815b1e44342810880e308cc11a8ef480d3185c4bc404b842202f402581df003601c2025c0ad017a01a419a871b017a012c075869500e2040c02580eb0d2a02f403880ad009603ac0fa8694820709ec056c0ad017a4d2481740ad817a01a419a8eab0096036405e80ad2112421c075908d28c6218c08190850aa21c2a081c4ef297503ae02580d9017a01a419a801b0ea102b605e8069009603641ea80ad0d2a11ac3af80eb02ce1ddcb0e82070aa249fc25f8503038255a49ab40eba07e40f4056804b017a01a406c83d50072293c7988139045213bc20b88a10206057c820817301d601fc00090450c260cea075c1390fc21f9c8af918524bd034695f87e1269d02b603b801b009603643a88069817a00e4025804700d211a405684371656599a056c0bd00d2012c06c8551020605840b181ac80d3012c07580bd2692012c12486951142086c068934900d2425483d841d212101a608193bf192a293c6478ff9269200e41218283015a3c5c116831f0536426c034907c81a302f49a4804700960344450908521120acc83c908d210e13bc267946310ce22742a581731e2e4774552421b817a4efc10d424d89de1a0a068c03909b60374068421b843602f49a482491142012c34a824d0016403a126d349149e093412880ada692011c52780ad192a040c01c824305063c5c18f829e815b4c64056429f82e6124c277887910e60a6c52583648537124c43d929309de516cabc84a90e6a10541a480c7034e00a2128c00b1dc502b67828ee51e023a0cab980ad09ea21e4a2d88610b850936119800b21c2050c09b8f6c8437404405e934904922284527809f049a086c77b8ef3055a3b8210dd0110466086a126d0f5222e0ab488d421b817a4d2464a8251149e040c808824d0d4202f49a488a100961a5406c80470072090c1418f17012e0c7c22f821b27a22b92126d0f72246125c7ba421b82e6404412684a9082a2b6c31e83490f7206a410d4283a4b60b14141424da7c2222c43982eb0a95092605e934900364bf41248ff90ca2093405e90851d7e421c11783e08493006c05e92fd17924d240cc80470912) (ReplayFast.packedGroup 6 0x4bca184c3091d1a0cb60218eb48613348c1648eb511ee189424382cd0612234444084931d5d0b36096886e855b00bc312847d008629ec9144193828a0ab47568193209a329c246887b26464dbc166832f1b79064e6918cfd090e014c0c9904c855b0ab415cc02f19250ab677f80431d2e33f477d8e8109f623dc0b98efb08fa124c440887911a221cc363429fa7f25a4c3af838484c713041ac4083898219ba006c00d01063842122c053090e23dcac591872496062408e87648107020c006827a835b04d427a822f0359078601d918321720e940924083801a3fec006808303c2006c0f6c46d234a4dcc12241e183c2020c24380532b1623dc0b9850d0aaa125443c887303da132495641ed853e3eb49678ec283c34efc01f81e122ba15fcb1a41e18106006c24380531a3e14340a2803f2b16098412f80fd055a125443d81e102be0ae405091e3295607b4b058262857300fc015803f02be0314204856a855b2acc24a887b2646205c93784a51d89098e15880c7081212f4262952b29be17ac1c141e39d8e0b0c76140839e3a020a0f0cc8f1ff24c8c949936f1cf213f4762414d828204ec78a4127877e10ba041c50d0106121c2aa814d08da049c34a81090f2215a40f091ab2e1a0cb20f0c1090f22155426682b907ca5a0c1ba9236824f14340938083029a051401e846d090e014c0dcc1e106ba0494a2182d30372551caf941e1890e014c15691828373478c2b5802a829b020c2868555024e0b446478171144504968b0848700a6347c0f04023807a008c0a88124824f014c243924b2b16014c1c681dd04c5020e0a28083023700f41a440838106046c31286950a1a051401087910e76049c3c8848700a6347c01f815f2b165c242a98bf92e1a13341e183cf06de193421781e31985049e2868c8f0ee22fe4b468b2c8237020c0c0848700a650b431286950a1a00843c8873b02361dc40a69161024e568435491e682371e4408d408381060d94762909f03723d2a1b5c03f06910d96286848700a6025c243805322c20d74a2195472b42248c217435d807e186c313842f23c653c40154349890e014c68f958b11ee492c0c281e1a30e0efc163842f23c60782041c48700a6020ca164127890e014c21791e309ae141c09340838dae0e340ee9576801b020c006811e85d3375c6e8821b1bc909a69bb8df8844304e427a8348823f002c70b400d8106003408f91a508da00f4a038225047602141de812f01c638820c8c299086211b401e808511ee014c9738190823f5aac08f41a7a98e0884217411f801a020c0d381451c460ba4134850d059a0d342868deb195a047c7348dfb1c1605e414680030f9a57da1a6cde50086374a174c26905d237f471d8e0d023239aa174c50d1cf60ba41a080431c02374c1ae8e08868311f4656834c85d3143423592710661069e0a2800d010609a417481a71c760cbc1a041a784d2069c0218e011ba638240a1835dad0e001c55d41a784d211f41979019034e3792197c053071a121c68f8257036749c42438053036509a62868d2304d2562c0298cb719fa0cbc691426999fa121c029850d04d239ac6fe8e3b08f6086c0c98e6e84d311f416382c919fa32b424380530a1a064c1a682690615064e01f8dad03250d362868de5203237ec20383498c2608b4188844b26c5064e16382c908d609a40c943419bce39bc33f8e6a8677006c711433390f6487443c967f04fb4ddc6fd42518922001ca2041df847a1d7c34783330711069e0ef8e0a823f11f49cb800700e9032eab992db09f902c601f973314fe540c0654083801a14340d38083090e02c48d2846d007a0a64a03823b2b1623dc042843104fe09f408f82510675064608e819100550cee17f86f0866323dc2438053067502c600681a70106051419880b082071cbc08142cd807e121c029846b24e20ba447b82ad855a0634169856b0056478c166842e85d30ba447b4331828a020c198865305a10cee15685ba85a3121c029924b11ee00fc979802b05d216ec07282d085d3054c17442fb86fe0bec0e043319a4614343298cfd2b16014c65b832f858e0b2424380531a3e057c15880fd04d20be60639635085e102421882f8861711f418488d12a290be6ad086270a1d09a601f80cda3c6080c26b40b1819a010c23e86530a1a23dc0b980b1091a21ec9918269025e39ec174c189090e014c1c6822105a358d421784310b2d09a6286936f04d2118c74c40b18ca6143469180b10926220443c88d110e60c24264829e816333f480a8aeb01610b362df85672a8e510a156c2d901ca064e21785bf0ace143a069c3210e5e064a066c0cd01a6143473d81710aaa288a110c03f233e12f426b40d3807e0334329850d01a604bc0928dad20323eec0a08e9c824b028c029838d007e121c2cb96a3085e467c20484bd09ae0b540c4861d0249034e029838d01a6014c1c6847d019a028c246887b26464dbc329848708fa123443d929300a6347c0d98eb308d606ec25484c5097a145ca2985a4837700fcb9995492a06530c06441b385920b1c5f04191890e014cac588f704b206245f040d38862531c8ae40cd91ee05cc67e8d2307ae11f4329850d007e0414066812f15d60704277855301a640646d6868f091a1f8c43d8879252621cc50a89292bfe152c30484df03762a82069c1430276))))) (q (q (q (ReplayFast.packedGroup 6 0x87a053d46b209901765cd9102809f1a34baa402d804200340a2811301925aac0d683f725ce013c0208017003e46440b99331091209740b38687010e118411d805d03164cb48a5829507624f4c17b802c80bb1a1c005803107da063463780a7052a18240f4805d0fae57b481941adad56018c0b340c9801606f2016d6330059030e30681ac805b030c064812f095200b40cf41678c4a107a089c0211d9e003401082190226002c1fe814502ce15b4124873700a6121cac5825704b20a66029803b02a2028c136ca7f084e1152124c00b007640e410fc053090e23dc2dd80e50e5a18a20b3d57307361bc2089cecf0062329cb09800b0726051482781130c1655cc37890312092088c43d81672b1623dc161921d102e59bc12782590312414439a821f07921a4418682fe84330084767800d0042086455383ed057e405479a803109ea0c3a10ccaa702270fb4827860b2ae63cccc0e904880430084124800d00423ab4b55800b00363b9423d84ef092621ecaf48ee8816f4e6c0064021804200340a280b7043209b447e8113053204fc7d14299855256b2089c03102262284ad94113851a23f4089868d00620ff428493cb2b5a57741768feb1fee08465f497c68227002c81c8cfd056623dc1088d0b02e61fa43f093232302457c43d8493202a044c7c5426d84da0862146c3fd03ad09b601883ed11fa09b4aef8ff284db002c8888cfd05f644fc7c7845b09250946c0a92288433413482781b7043215bcab9887b2646587c1169013209203a42a39050843300c4bca412386e6325a05bc00d1d5a00c402accd72b65008600680210f8600c40058ee32fce3baa010c00d0f86008466b87c32e923bfa010c7c300620fb423e860b008655cc43c95b31d2e33f477d94b91d01003602a8e1100aa3fec02a8021016e003400d86ac816f008402a800d0016048c841800b1a3a02dc04590808247048c68f808b200d008602a800d0042006c10c8ec5156649bc9918a7721310866751823124de4c8c43d87e924724c5c2b795748043003402a802104f507f69a6933a8043347c24380530042051499d84c1262e401c2c8858928564cac2f8815502c250d426985ba8043002c7fe92470c4a1a5401090092ae60b0c8014123816e4022006c055001a400202ac0551c2a0154091811e83670ad470b4167845e05da091c123001a01548d68e1a82475aac0914163a302457c0894123828a01540068e1b02c6059c09181fd036639bc6fd82fb1cd2382c14684fb04a107f60d98de482cf058c98b933b02c2059c2438d1f2855059e0b08e6f1cd2348c24981050586320473841638c4a058c0fa93170ade491c0b3812f046202acbf890e083eb0d346f341638c4a4c5c9238053090e348c04b80950592466c166842e824705543364055801a01540b196ab00aa00340918163a35a06da091c055001a048c8d69022824746b414c8431032211b49df8330816f4c5caab856f044a02aa032c03b2739015602a80b700ca006c13692b080cb015412e80b7001600bc00d800d028a048c03283f703ea440c0b1813d026240645a78f7082c700bc0b141f584ba002c0fa8c7708f6023c88041f587ee002c01781f5088e11ec7b7813105d64dbc0b987e522ae4884ba741f587ee002c246887b26464dbc0988f2e82c70b2c9b74065828a003402a80b7005e048c12e801b230605cc0b1806508f644d47f481f5027a04c480c8b4f1f11019600d825d230600bc914848d044a21ec991936f00ca023c8264065825e01947ac8d1f00a600fc260878b28ea467c19f83a1014a582c3ab838483eb03d410c4163857202da091c00b00365aac03184410246442423d81f4824746440c096ab2676002c88081fd1ed902de02a96ab0e35023e26084690a0a05545a7948c80ab00340a281631d4e408c05b805500164344866957310f64c8c9b7812f10fa21d4017847d2452089421e874d065e433c237808f07ee1d641a4813101ea1da43478f5d21a635cc2548122811f4334868808f2196434c38187791536132c54e432f801624e48684055a056075c24384432c6a0cbc23783650ed23e541b7850502b60154408436f88fa123443d932326de04c479641d78886075a1a4c00b005e1234914887b044a4c8c039838a816f3a9c811834900161d341b790f10d1a5a2c0c380b686df00bcb45973e86933a9c811834900161d34346818706cb11f405bc02f016e48a21aed7d92c690d26753832fad9e09b493742ad853e1f020ebcd2322ba58d416482c7287d06ee2a883dd0d22014c6918cb70e0e4fea0c9c68d0aa22b0c1ee97f882c700340b181b70e361e2439b800b30465b4a0b1c00d028a064c15692470376058c0eb81b286170b64a6441d7890e347c1854163805e058c17d848d10f64c8c9b7812f02cf121c029803f09824c5c8cf8167085e466c8c14167807e13048cf947503ae10ba0b1c2fb090e014c691958b11ee0b241eb82cd085e48a431395a12b261adc0b1816685f711f46d74167844a60540b396250a420bea0ddc1451d660cbc0d9cd1f090e014c01f84c1262e3d542c885890be2029401581b303750cbe68f8487028a0c2e6918469007e130498b8161020a606432c94ca861311f403a42ad83260514184830b055a0cba185c625090e348c47b82c9059a0c2c197c231096e415a0ebd31703ae) (q (ReplayFast.packedGroup 6 0x374c7068e01001e3c52090c0c91bbe3784656847b02b103263e195ad11be39a205cc0b91c6a381c0998df6817305343518e00809f02e446b80b915ea00b4010800d009e048400d8e3b202a37bc1f6861329725d1a027c02d004200340648dd11bc213ec23d831107da048c6f2822f0c1a5394027887710c6093c40f958b2b6e5bdc6ed41239bc213ec23d83ed00362b5c6f340c98526047c7108e1d1bda006c23d84fb0192388a08fc1371bd902e60108e13023e02e40168021001a05145538e1b024637b40be8e2302ba0ff409d96ab00c610f460e83e9163505f623e8065044a0ccc24641238bc637ea08fc123023d059e277815999423792091cab7005904865bf8dd6823f0034010802d0172048408f8de108f60ba208fc00d004200b405c81210526048c73796ab023d048e010800d005a0a4c1a041219bbe0a4c73140b9805a3f44006802d00422adc05c411389f60326188822d0c260faa05cc0b91bbe375c2f18dd08173006c203920d1a8a399203acde70066283c732402d9c220086010800d01be01d48d6802c816f02dc3458a90816f00c468f8089152e503203ac02100365f24005802d001a01d475e907d016e0fdc249887b24564c8c11295ad015e04f43b48ff8816f006c00590832f9200c40b088d71e820c2405b922a80eb0084016800d00ea02e4ac5824f090e006cbe480312016032476381131f61032600d97c92ae614ecad8887b03c63eb425493232c6e17647a384011ff102e6ac58053090e347c00d802d004205143ae80a722c216ea053c46f0a0a05542858d7280eb008400d80a71d8e5f24016800d0062058446b8f4d245601d405bd5b11652089409b84a90ade2b147fc40a78042006cbe4802d001a00c41fe816111ae029c80585092ae656c459482c310f6078c254856f1e8e4c8cad6961f0c6e04dc11286c4814f15443ae817c811305ac3919556805b008405b9000804300848d6802c803311c4282815929ae006429f402d8042003401881450192006c237802d0016022445080a7091a21ec44088792646215c468889f10e6100c20284a90ade02e4ad69637025e04f4bbf93411ea102e6005801b11420ff47728eeb1dda1de428497cb0d1a39f477384011d960ee43ce85c915f9029e00d88a100160fb434781211dca3bac65184930c2615bc43c8801291639f2044c02d0036121c04480a701725084089c46f003648ac246822510f602bc99187692b5a58dc09e8274817302e42a385d9092a405443d823d1a1d02e601896cd2646215cad68403080a04bc09e84a90ade5dfc80e40a7824211f400d9420811300b40c783fd0112029c01680890d1e006c66b818f00620ff4221915d2c6a123443d8857080a15bca0688f70ace0394169948b0319022600d8cd707fa0fb4346850901123c1c789848d1946184c43c856f1002522c74540898036335c018875d091a21ec441885724ba100c20284a90ade12e4551812f088900b600d83fd01720fdc450802d00160224089843d2072006c4508089091e48ac43d8225264602bcad687690ea647ec46b8325153a29c419c95bb2029044e1fe868d0a1240ea016c01b017206d405c83f700360fb41fe88a1005a235c245887910c2044c0918745040e39f2091c6b31dcd044e64e8f00805b1a34284802d1d6d02e600d8031022602e414681231fd611ec9148b292b6201d4116856f095204bcbbf8fbc8247006c08980b902460a341fe8559088658d4237957311ee21ec09695fa8247006c1fe8167030502e600d83fd0d1a14240c981ad02461a347f6855906a659f411680b882471a340918d22835b11f423d91408327006c0dd8183824211f423d8fea82431d741a14113822604820b3c01b03ad048600d83fd03ae3a32089c3ed07fa1a3428481130d1a006c66b8ea11e0e3c4c67e8d23039a184cac58e8b192e02e41278225009d044e00d8cd700620fb40dd8e991d3e184c246887b10f2215c40a85c508050326006800b0192044c8848ee908f6608c91540c9828a003401080c90242059c82a8ca3092621f4910887504460ff4221963501ea4b8c26485cf09d1059e7599055092621ec99195ad027a4064097847b24560a2468f96ab02ce151c82f4167844a3ce42829281294a06248a590610d222382090d6ab00861f0c75a40c981921ad406483f702421f0c46b80311156101442a88611d5e11ec0b3818325ce0104a2695331dcd060eb988eea8243018c45087c311ae048475a816782ce1acc73e41678c160fb4bcf41218f863aba064c16701920ff409081931d39059e06481670306064e7f4847b14f648aa0c1c0312d56348c0b0810505f60f5c0e08251056248ac5b5822506c5059e7818e9d2d5606ecac58f0f0a8a3c42090d6ab03ad03263e1848707da0324b558a6719ae3ad4305848b10f23abca5c8e768227002c3e18ea88193032474e410d9f4203263e18e8c814f110c2ac8a9281131a3c0c1404f89f6572a016c1610325009600d8eb480430034018800b005a008400d96ab2206303c8844021805a0084006814517360094018804e80bb562c12c848700a6347c01d821f0532095a027c2fb2b650096005805d1d9e562c12c848700a6492c47b80a700160e4c1fe80c903124cb48268473047e02240908467004a159c0864025809e1a341ec82f70aae009405c40c98076) (ReplayFast.packedGroup 6 0x34132820b297e014c243801b205601740278f9480bb3f1c5539563012a0c7c518405580420aec016902900360084006902b204a125443d88810586205c922902d0d1601548118089201a084c97d8f2d154e3e5202ac01b2056184c49495f0809f11f42468881248a1b4a016c021001a125443d9323282e3a9a012c6a71f41008602a802d009e3b3c0058021005a0174012811280430094152802080ab0a94012c00b00aa009470b405580aa009419d405580aa46b40128e1b00aa1a7c02a803b00ea00941328123092a2204922887b00a6121c23986250576006c05b812103c2054422a80a303161794a6386c2824751ac02a41219bde4bec78a40b788fa0fb40cb407580aa1a7c02740558036009402a8de700ba08a400d802500aa4b4c6f34055804a37542f0805c804b048c05b8025004201d402a40b7804a03a438d407580160994018862507da11f4ab98b292b6221ec440856f0952491446881f700e90156012802100aa02dc34f83f7001600c400d8133220a048485b41338c4a55cc44088d1248a21ec23e80312b622ca4005826507da01d638f80748247009408fc00b0233006c81c40b7a8d60156005802501d23b8c00d88fd1dd5009602a869f004902260b782410ed216a43248b5f0c361bac08f859880ab00942438d1f0232015401080b708de099431282bb003651ac2f9816b01120f9423384f92036418c7d18f3b076e5ed205bc1190036508402a80250076189415d801b07fa02da08fc053090e347c2fc849d06b9009607480250233008423e8b290ade015401895b109520464312811f044a55b208fd57311022344922887b006211f4ad88123165104660108055023e09dc08c411f804203a408f82271d49048e1f6807480ab03a400d812300aa4e6c099405582461a7c47e802100aa0994303412382460154010801b044e406a091c02100aa23f4113901280ab03a400d811f00aa048c099c69f1dfd048e02a80e900365d2434f8cd680ab006c02a811f02463f9c85f80e91dfe008465380f5076a099431282bb00361234441925d0a2606847c2817303c1048e02a811f0062006cba4847b1fd64054090c141141d015608f80e9024200c402a412181d2006ca358efe80ab51ac00d8054823f008408cc0310c4a0fb423e9573165256c443d8881248a234403ac6d50c2601d424c883c80eb205c12a8ac722e609cc2e5807481d3008411492b080eb01d4307883d0cbe197438e855d27e901d637986f50cc10176027802d0042003402e8c6d00ea378400d8de7183e08f42a38de90d1e01ca03ac769047a006c057887b092655cc735405d80ba013c0168021001a01d407481671bbd03a60068021005a013c02e807502660574582800c80eb155403a8ddf0962378400d8de7047a151c17893ed1bd21cd409783d30d1e0ab203ac033003603a403a8e5f1cca151c08c4075806655ac09f847d00e9046672f82111ccd03a670397e71c190176027802d1d9e0172064c6872599017602e804f005a008400680c901d2006c11e8769193e123c005887b015e376a074c00b1bb60a4c72840c999120322065c23d053e1d7c347866701d103260058e4d2ed2376a02ec04f005a3b3c01696ab005a0084006805d18d902e60af810505623664063405d809e00b4006814507fa0acc0eb404f80ba46b4005802d00420034027801b0226013cb55802c809f002c0278021001a02e41fb8c9f1bb60adc71940b9809e00b40108dff019638ec090805d019202e2065c00d004200b4027805d017237fc06481f501961f0c73740cb827a56b4991887b008615ea064c46f294102e602e91ad0016013c0168021001a0fb405c801b019237cc6ed8e4f1c663224b3c8e508193006c064801b07da032c6e88dd3070e37846f284fb0fea183423d8450819709748c181730036032a089cddb0f863942065c11f2b5a1f0c3f487e102c637ea064d17d1bad02e60278021001a02e40648def1bae535480a40c98192379c6fe8e6b023e048a064c47d091a21ec0649323023e56b2064cdd10232378205ccdd31c1a380478a8e09023e11f4089405d8042386c027802d004200341f6800b00ba006c1de96ab07ee39443068c892806393a02ec0c90172013c0168021001a051400583bd034a017472987491ca101761fe805c819300b4010800d0192377c065801b02b1032e6ef8e350afa3992064c04f005a008400680cb019238046eb95dd11be4052064c01b029a03240b3cde108f6059a064c14100360322090c0432031032e0278021001a032c7008dd700660c5450740cb809e00b4010800d1bfe032c1508cd71bc213bc2bb40cb801a050490640b9805a008409080b9001639346fb8e3506222e6c47b958b1cc60c7c1178a7904fe290a05cc1210042013c016800d001602e41de8b9b01965aac1fb8e51018637ca065c0cb02fa37f43a48dfa82fb05f40618e6e82fb13d400583ed08fa4e5c728827d0622184c47b880311160fac0b98a75033d032e7058e0d01963c52090c021009e02e4016800d024238d47038df71bbe397c091c4212b59048605c8123003602e40904123824605f41f68def1bf237442888dfc82fb0fb40be8dd71bc20a8466b8e8482fb57743f0915f02fa38ecbc98e6a82fb11f4a6a8269202905766ef81598f86398a0a6c01b1ba604ce3e18e0a8247))) (q (ReplayFast.packedGroup 6 0x2da074cecf02ed02de0108f94815700847fd402d9d4e008601680b70046008405580770036125443d93230db102de010801b001a008c05b804b1f4102ae0058021016e0034011801b26920cdc774402d816e008400d800d005a002c05b80ab00410136242925900720134219857f23f9038e006804b1f2102de0069349016d035e0118ea2816f035c006802300960fdc0718449036e0034011804b07ee038c06b800b0c3211ec2498bc110f6000c3e380b681c7008c13d40d781ae1c6c006802300960fdc236800d004210fc24a40d7801a008c010801b066e008c3ca40b78d020032016d595005a4132055c01b206d024eac1954901ad01560e184548043015439b800b0041017e794885d2005008623e802100be015401191ad0126189415d8ce91ea9024e006804b07ee3ff4754841b201d017e01180210d5a01540109037262e15bc05582311d51015600694c5004100b62348570804300840db800b001a01540108067009600e401691a523765a5443880b6805b0084006802d00ce420c02583f70fa23baa02ac00b005a0084006806700960fdc841911108923bac8d291bb044a04bc0718583216d00b6005805508fa0084006806700960fdc02f802d0125017e006805f0042019c02a847d009600e48d291bb016f02f48dd812f001a012c2aa91a507ee5eb4542863f049a40541da907c8127003402583f71d7a0abc765405f80420034033805508fa012c1fb8093068a5dcc02f4093801a019c02a92fc80bf003402583f71d7a3b2c9778ee880ab002c010800d00aa019c23e804b07ee124443d932323b23ff202ac021001a00e402a96951d51015623e800d00ce017c8dd81571ffa40dc797849509ea015202fc47d001a019c75e8ee9092a21ec440921d102e234402f80931dcd017e1fe85c7016d00f60658552805b0d14bb9402380ce0032010d349001b0034010802d1c29003601e800d0046562c127849510f64c8c40b83ac801b003401ec00b005a385a006c02d007a375400680e9092900360118021001a0994312829d0042003424a887b243a008ca6885730042003490e8023259608ac40b860d042e00b470d8e1d1bfe309c2a1873900bd024eab9888111a221ec90e847d0456534412a91730b965df201ec6a50079017e2778817243a11ec0118021001a08aca6894e50ade004c1f983f1049a5374adb884b026a094c148403d805a008c312803d120615846f1403d805a375401e842b0fc5013e2958108805b00b4010800d009e008c312807480bb11a426b812d03c9013e027805d004200340f7802d04ca082c049404f809e008c3128021001a099498f804f02de46ea027c021001a09940118625053a044c02e8021001a00b402f804f00420034011849510f64a4c90e82051f25017e0168021001a013c194846d007a05a491b8225004200340f78023092a49b443d888110fa08349229221196632bc02f4113805a0084353800c81d321ec90e8023004247bc006405d805a088a027c223289e3e6a016c00b01d2013c02e802d12063aa202ec0e9009e002c7548021001a013c132852900590156ad2887a809f044c02e8021001a09940118625009e044c05680530dda015408d847100462dc49468165044a0614096881126d61cd4304927a8237156426480211f2a008424a80f510f221f44398875204a139423d84a925b2557c79640558042003413280230c4a013c08980ad0aa624142d985c700162aac55696b10bee17ec5548aaf146e1b2402a4113809e240c010800d04ca008c312829d02260084006800b004619cc819411380160d44005802320660a0c818404f809e10ac089404f8b8e013c010902a809f00840068255004608ac23e800b092a02acbbe981310f607ac027921d0d9e4b2a089c5c7004200340058023092a21ec440921d102e234481c847d016f534496586cf089a45cc0e2804e81134a4c90e820480ab07ac027c34f0b55008e005804f0046385a027c00b004640dc027805500420034011808900ba00f49d994bf0016099438f91bd07ee0e3c807408980aa008ca23805c80ab002c011801b20720084027800b004601548188021001a002c8198223092621e443e92210c261c243e5405d80421b2a02ac00b0d9640c42c6847d001640cc126812f2375013e011811f00420034011800b0bc23aa2012c62708cd008e01180251c41008e02a82bb009e347c045801b004200341328022809f00940274055804a0aec710804f00aa121c68f803f04c607f410f405580aa013c00d82d100360084006826506d50156010800d00ba022400d958b049e015202ec2650a9e375202ad7f300420034132805d00aa001473291b51ae10226938804e80bb01549148dde80ab00840068265091e5df443d826726465b646ea404f80423852012c055009e01740128021001a0994356402580aa0084006805d00a6013c132829d004a0154010800d04ca013c02e829d085652fc10586950df90096429802480bb0154029804f0042003402e885300eb09945598247297e1b6a02ec021001a562c0278055049e014c24382652496326492d84310d2a01d451d81ef00b901d6787974b22850176784802f20d1008e08d9449007a11ac0298487004606e202ac04f0576008400682650036014c243958b249600fc092404f8042015401690290042) (q (ReplayFast.packedGroup 6 0x307408c43838ee2285c05b43818d5631021bfc15f2b790dde5bd8acb09c22e121bac50508cd0dce31c846686e3141423383c706b10dbe25a889486d7135406e981886cf209c139436594ba0032035c037020e0c1c035435d8aaa284a1a9c22f0e7a46c2061c0c303690d3e06181ac869b04c40d64349827e0ed40604345826a04fc1444343a27a0f1cab6434184e2030c0ce433fa7be4f82195c65306550ceeb8b82748117022c14840698c2a01a205ec3710179077e1e981de815b006c05641118aa2044218ad19d06290ce6240964c810711a404142cf858e0b3a19bc5072ca904463458110866747ec3c3872b0a710cc632b8548865f1644262973280171de4005431f85060bec82e85532a490c5646a9249018d022e13b8293042501c6037808a800f001c038409f800e027a187c0070c090c3600386308613001c2c542ff800e1a8217dc0070f3d0bc600392f4804f001c01342ed800e5eba175c0071b490ba600392f085a3001c6d042cd800e366a165c00722590b0e0039128857f001c61c42bb800e367215cc00720210ade0038c688567001c77b42af800e3bd2156c0071fbd0aa60038da6854b001c6cb42a1800e33aa14ec00719890a660038cee852b001c6634291800e3772146c0071d290a260038e7e8507001c77c4281800e36a213fc0071b4509f60038d8e84f7001c8934277800e396213ac007208509c600390fa84d3001c8904267800e44ba131c0071fb9095e003908a84a7001c8364251800e4232126c007210909260039118848b001c88b4241800e447211fc0071de1087e00391248433001c7ec4217800e395a109c0071c7d084600390d8841b001c8634207800e4352102c00721ad07f600390dc83ef001c7e041f5800e353a0f4c0071aa1079600390da83c7001c89141e1800e396a0ebc007226107360039086838b001c7d441c1800e3dda0dec0071fc106ee0038fd68373001c7af41b7800e3de20dac0071ef506b60038f30834b001c7ba41a1800e3df20cfc0071be906760038f6a832f001c7a14193800e42220c1c007223d05f60038fda82ef001c6ca416f800e43f20b5c00721ed059e0038e4a82cb001c8174163800e43e20aec0071dc1056600390f4829b001c83c4133800e35ba091c00721fd04860038e5c823f001c702411b800e38aa08cc0072041038e003903e81af001c7ff40bf800e411a05bc007207902be00390448157001c676406f800e33c202fc0071da9013e0038ebe806b001c779402d800e31aa011c0071f3100860038eaa801b001c70c400b8ad22ff2003c03500be002c01995df000e006c011802d209d002e005802d001a013c003801b0042434421a915d0b5e00dc475405f801a019c0258035004600b4003801b00423f9c3c78fca806b00b405b402380be008cb1f803480bf00340278021000e006c01680350016434421a9635099245742db856d008e017c31282bb2d1643b446e964f1ece04c4138405f804600d40068265009600b4003801b004208a49698fca806b00b408d800b000e006c2b6800d008e013c31282bb006a10d42f7915d2c6a16dc26488dd2c9e3a2466b8dab1e0900d6016800b000e006c8d68eea804702ac01a802300dd00d601680070036003403380d6805b02fc0278007001a019c02580e3005a046401a8473060a22ec2f79695017a0fdc2aa805f2f5a2a1434586e080bf001c00680352d2a019c7fc804f0bde11cc45d812f2d92003402583f700be41ec1b38f4080df001c00d97c900dd013e057811f009e00340338007003658fc804411f815e02de00580b7001a019c025800700363ad401a84732d92087a08dc00d00ce012c003801b235a3a7a06bd1ad1d8d013e02780af81ae046c0199069015d046e07180af001a099402580070c4a0aec00d8021023200d423988bb0aaa2a4c21c8d1f048a087a08cc0e301ae0fb423e95730c2621ec41e8ead09de3aba071d1ad000e11bc05780e30016035c1f6847d0c4a0aec75495731a3e121c309887b110220f492284ed25f6119c75283c70ed2044e0b68aa281c702bc132800d00960fdc00386250576006c7468035090e044a06bc02d017f1784057402d817e02bc13280d7001a012c0038021005a00d4239830511761554b4a80bd150a0ed480640d7801a012c00386250576006c01083f719823a4c01a8473043e091404240bfa35a00b2057c47d01c6008c05580af017e00ccab59000817f008c05780ab000e035c23988bb025e003402c957310f64a4c800975d017d02be055802308fa46b406b806f800e48ac246822510f602bc3b4806e81c7008c0714113a586538409240b78232001a036c1cb0055013e0108523000f00347b98007004240a2003c06d015602dc02780ab046e0084006849510f64c8caf0965f00fa1c64003812f0146409423d9370816f003413280b6809f013c089800d1ee6002c010800d0bde407a089c00d1ee6013c010800d1db211ec0118ebb0926002c4408ed311a2565421a8edd2dca4572036cf730019013e0068f73015600b4006826500960674010800b022611ec08d849110f221cc023874d009e1a548118489282601b4ad384ef02e610e433496b90a95046e005800d006a0994025819d004211c43a6969d060a22ec208816f017a1a5408482811511044e01090248157008c05540b78096) (ReplayFast.packedGroup 6 0x1fcc21788991189004e033800d001e00bc04f82b9045a01fc3f08861002606d40f1810f2e6202f2009c2b9045a01fc94f87e105fe06c400981a502d6121c08740138c260ae4116807f0fce46143f491810906252411080130162528c10e400f84ca051400783d100fa01a40c0837d0636581460c82bb03d21f0c016406980ce022c034821103ca017c0dc860b005e04e427a934f0fc251b410688f7040a05cc1c9406980ce01a4045407d801e057c1e8807d007b060401e81be80fb003c0af83d100fa017c0dc813903ca08f4065829f0aa60814ae281fc80fb019c258806905221ec40cf4069aa0e2154034807d02720accab2823e80fb06d4ab281a480d3541c42d918509625d7411f95410359003e15c8ab7013e003c159839f03c9003e03381190962003ca83885b230a5d7402a81f3047d01561168020801f0a44007819e800f001c05b4041846659b2008d351002252e2003c0d7028602bc0208069000e01542c18023008e01f43a58555038609d4305822b018604fc11f8255090613bc123897b273d030e0a9824715f101f62c18329068a030c1158021006e01f43f487e10fce48e48c2947f0ade06b427a942928da12a40b284330825030e1a282cd054a0abc0db8229271e476427a82550fd21f843f395eb23024c0c8c284ab096645dc18b8d47038e5252034c041000e008c02a806902d2030c2aa800d019e02bc13a80e301ab1aec0b240cf807e014c22a94c722ba10c434a94bf0d5d030e06181350359030e91b8225015e003406780f504ea182c0d6816509ea030c12a83ef008a12043eb92ff273d033e07a827505420a640d684f5018609543eb8805104e2214b6d93272cba4aec0cd827304460ecc0ba81eb086220dcb2288932c6a238c254874109925c5427340c3a5264874a1486bf28fd01a602a803f000e0104011806902a615546648a23027e0abc1598291047e182c07a8255148e0d7452c815d2c5e0492034c069004502f6243816e80d300841a28069001a00bcaa787e50fce488494c9333033605cc47b816480d303d400640558676010606b80070d3e00840208007004601a4057946504520154b6e94eb0fd22344111833902c901a634f8021027e08a4b6e87e7230a0464bae80e28083001c34f8021000e008c0208055007e5ccc610858d0882014c24382a70736562a02ac2290952177c07140418d3e0154148805f01ea12c4018950710be46a43ef84c92f0a1b340ae8041090e049a02ac13f2e9a084c01780f52a9e1f943f3922125324ccc0cd97e90419001e06b80bd00d20ae402a800701be07b40f282b904220b9430592530409030606182ca800f0abc15980070c16494c11f405581be0edc15c828d055a098c0fb826b0e8611b402a93492d9206641a88f1507de5fba02ac2b901aa22f4430918f055a098c08f80c100a6033c22680551e2903061fa8350817b035c15c8023076a01a40608037004211cc18288bb0aaa02f454240c1815e008c03480c1001a0ae4b6280f5100a201c9499221264e03bc07b811b061d03de07a82b92d8a201c9109327100a205c94980f702370cbc1da814104461634b9984a9097a520c055806f0e7e514c1d480be81ef371c10640ef823249c411140c185720304148822708e6030430996c90282067c17884f52a1253ba060d6c51ada541a034c2b905d601a415c80c103f2095a060c229057201f43f487e10fce48e48c280d50692066406093a3059503061a483b52e2e09c44398269018213bcb9d84cf06610356156971704c501a615c82eb029201a408d81c504a203540a683ef045a01f43f087cb03990356ba6825324e20bca034c2b905d605fc119807d0fd223448c080d5040e011c16081710e96070c8bb816f05a208cc03e87e725320ed40d180f701de1fa442495af0fc2078c2ef973b095612cc03480c082e3081c15c82eb02fe08cc03e87e901aa234416083b502e10b0615681f706a2519419c817c82e301dc0b882b905d601f43f392990346155417f8b132c8e0b0426f84db163d081e06a82b905d608cc03e87e1029207840b383ef0f96085a06ac2b905d608cc03e87e7253205240bf84871a3e081c628834903ee0cd406a8726869308cc03e87e725321c940b99183049e0d2219ac2ad075a3c52103c11f11ee05cc392417f857208cc175817e829300bc03c87e50fce488494c8149038a4ccc07a88b10299052601780790fce4a64b628022828702dc0a1820702920cd21dec3bd277e08345238204877b0574523823e866b037c19a43b7807e00ec02f433582320cd4010439389064dd219dc0df0231081e0a181491f8e00820a4c0af01ae012c0a4414387260ae40a18207277e0082103c0df040e079402f825304222a9cb8b87430372230c27a813b2509050e15c8f37015e02dc025800d005e050cb4382568287050c017807f0fd248e419d43ad84aa20fc0018d40873f08b40bf4393815e0e4c1cf43a98b1a1a2cb9994fd14350e7ea3580208737492c0924399890e014cac588f72a8e04b4af94393809602dc06b8149801a0e4c07140b1833a5074051814909da4de40584393845200bc24184ef289650c400994088723058498b933b288e1104243942a84f308d413c438f843606b21a9c60d06a50e2e3ab916484831cf43a18240871302dc258950710b6461428a80e2870f)))) (q (q (ReplayFast.packedGroup 6 0x10dcb0d804f05a64784023806701b2002413080150ce9002601c8469081e10dc5e5806701b2009cb948047009e012c19985ff2496020c0309365037a048c0d0821f025e0022013c0670096156423480272e5200e420784372c36013c16991e11b6a019c3c8876100520eac1d78091000e1224089867c81230b5c7aa402988d2009c027879105ae00e420784371b6a019c023920b1eaa001a013c04f058a00e4234840f086e5ca4b0d8067008e0ae4050809509b602e4905800701220ec40138029074a3c5a013c46905ae36d4b0d85890b224cac1628039081e10dc3879435004d024601c8469081e10dcb0d80470172482c169972923c202442ff80bd02c9024604880948173025405082b908d200e420784372c360b1403383a107560ebc1d380b90052569c00340298f5a540c01440b982121d742c88322812b019c0258558809f00e4234840f086e019c025804f012a1e4406c855900ce012c3c883e506122ec2050c06700961e442ac409580ce012c04a940f031900a631f87b90051025604a84692e52059204ac4692e52136c04a804f00ce012c05080230572019c1da81cd10ba08e2058c0670096008a050c03908d2103c21b97292c36019c02580a10162006c62e8091017a4ae43db822301722fc42d0862d03c502f605e84cf175d02f60c181e30b422ee2048c7b90f66024205cc4cf01c502c621b8067008e524400340a180ce012c05092b919e60f7a050cbab175a137426f8bb32e0a2b5204ac04f08d25ca4033804b07ca0c2409184db0ab21ba410f404f807211a4207843700ce012c04a804f014203640588401021102c604a806700960632050c7612f020632027c46905ce00e420784372e52019c3c88bcb009e02840588703032502c601c8469081e10dcb0d856f2e5236d40588703058605dc0b180b91eaa09ea05cc173046e51fc45e887301da060a058c56f003602c4381827a8163019c025870302fa5344463929f2bc22d3c0e040a188d200e420784370f222f2c033879101b22af2027c0670f22036402582fb051a013c5fb8bbb17ca52f41518bf309be2ba204ac047014202540b693648143019c02585590ec2011c04a816d1d1d02465408a8b09ba2a0a027c04f07760a0a001c0b705fe0d1428b888b112a457c94f802103e2000c0d6949301c5022e0da82b5033901fe021816e80fb086402181e280d3006c0004065899e2f14a26403d818a031c0509802804f532c3c08642801708c412b40078d2a0422000c0b7000e002c000400f85960ad4138400b80162e6c0338ecf0572003c553883502a200b421d85552f99003e76782b9001e00b41a082b50181003e76782b900ca089400788a1071d003e16581b7092e09c2005c487059e23dc68f805304ca0514767803b0572002c0c880a3265a0544136400b80162e6c1a782748017562c12788f702e62e6c0338ecf0572002c131811f001e06441c481f6801f0ae41178f15004e193a005cecf0572562c12788f702e62e6c0338aa7277e0194112800b04ee067c09d864e8017002c09d81b7071206e2005c2ff00160d9432781b8801753e41084005851a0cb41574001800e000403e80af008609d2000c001000a016c01e802d027e4834017954f0fca4884999820d00ce076c254833f0025001624380050002019c007828d05660a442aa823f00fe13bc2418153063a184c47b956900d211ac93881df05060bec82e800a80d301a402f407f85720504033829101ea0acc2438053047e13bc24194f900be49c41c68597085e132447b81730cb5003e033800d00fa04fc007407d8002008a034c3ed2dda541a02dc2b3056a057201ec06703660782016c3970559003e257954e800b00040108067001a003c009802d06a200140ce402d856a49e415640138432078c02d816a801f0d5413281451a3e121c02988f7249616ec16781730592036c072963518762e6400982ad1e2a184c007937509060862009c0f506b9003e3f088551116553ca83954101fe07da002d54f23d653ca000c265028a019c009802d07a2000467e818106fa0c6cb028c1904fe0aec15f827d0d7604ca000c00f07fa004c0168265028a019c01e8001055e0acc148860b0779000603388a10002078416581e32a7a05ba000c2ff00d209dc6e2821702ce182c11884cf07de52ec0d880d110c6226440f80050002108c048854880d301a4305807d0272067452381a480fb01a401782ff00fa05ac1f780d080fb0354034c269111209c201ec15f00a6121c69188f72b160ac408280b905f100b655b809f057200b415782b3051208fc241821a805b0ae4033802d03c2067c10b8483044100b6017802d114201a401e82cb043606d2034c2690436069201ec6130442291c0ce402d85fe562c127803d005a35040da403d9a820692016c48304421ebc0db4013801e0cbc00983d102be00b401e8068805b004c0af83d1001e09940a2802d1efe0acc11e846b019608fc14f831e80d308f40af83d100ce032c14f80690aa604840f08dc52b8a085a034c23d02be0f44132814501960a7c2a9952d2b8e348c38680dd00d204e40da819d11120692034c479163e087c267812280272adc15c809f002608fc0078289062213d4159861300ce0a44241806902ba5cc443580550ff101a627a8053090e49c447b958b073205cca2181170c4e) (q (ReplayFast.packedGroup 6 0x514300870d06060a3cb4286bd0b82014635c86ab0eda48c4535401f804e0974343801f00a616cc8c186ed232e19d200fc0171e3201ac343825d004e005c282801f00a21ea4033800d258e1564030807e80d71a1c12e8489004e005c282801f00a219e431084590cea118400d8265028a1b742f4881d0eda02a40ad8a6b040248c41474051a3be10646a1401f84ba1a1c2448017004e01ac040801f0912005c01380510dca47c416294b701a63c62040c0170f52009c033800d00ff06f410f828324f2048a00fc25d0d0e11842448017004e09940a2801f00fe0dd431085b10cea16d4040839d06420f3405e40819e32005a03fc25d0d0e122400b802700d7116433c91df1e3101460138558803f1a1c013855917cd005e000801700a2009c2ab8265028a122400d825d0d0e118406183e3003e19d433c85b508b201ac16283cd05ee1dc415c80d31b9901ae0138265028a4cb416f83c1073a362c094401f84ca051412e868708c2006c01385b100fe0f3412e868708c2092c189401780a2009c1328145008e0004244825d0d0e118497380872662030c04c83e3003e005c11d968301e60ae403591df068e0204095406b8912155c33c8459010a01ac6e640c9856a048a062c265028a0b1412d849e80ff1ca4132814509124d6c3c285b50179010e021826680e700b40138123057a003a028c0270aae09940a280670002122412e868708c2030c03f80512b3a2b8a028c0270002006c12e868700fe0144033855704ca05142308489018650dc0628653001a03d4078829d052a06ec0de82630e762e5c5da87f7039e074c5ad85e917e9014624480730e420142062c00d05c203e40858ad505c62b4a03fc265028a0004343825d08c21224061801b004e155c033800d00fe06f407a8265028a1a1c12e84610912030c0338ae32c5e032203fcbe700c20e04abd872109ae58bc3b586e715b501463108678804f09940a2802700021a2412e84610912030c062855500ce4b9cb55919126620144a5e818b019602f2013c0c501aa023c08c802700fe02ee15c928102e602ec8d680048177019c00687c304c603d409e80ce80ff009c062808f02320354aea80d10009009e062868f0176061c062868f017611bc13280d5028a01fc013802c80ff031434780bb04ca051423782b9004e01fa06dc13d2fd2033a03fc0d500ce003407a8047018a023c08c803100264eac0ae813d2fba033a007c07f001d035604787a90042046400d80d18f8609d2067d497033501f603e82688197452c91a8307078903160c083dd232200040a78551037d0066aea801880a301440fd40c385920b540c48c36818306249ae40bda65a30da05dc033056a1bfc13f40b980660ad413f407b89de00bc03d40b5848e2acc57740b386d2506a04ec237013901d603b805900e9029609d8011845e0042050c3471779026e1da856f25a902560f793270fb209e2049c103064d01363ae804c812308a412a85cd06cd023601893da8107035c010822306da02ba036c6bd014a01b2039c6dd0ed501c63c880d9168101ae1ce835b01a501960d4928a809b51bc112961f2b121f94232885903a2191a025c0670095004618880108093006c0388000808f006c8d68000807311fc0324037a2c202342dd84ad023a07740154015842a1dcc155400ba8522234a7940038006003400a82b90016006c7b981190b060082005c001235a0082001c00d00ce002400a82b9031e000c01b84c10002006c114800a806f00dc023800902323dcc112806f0036000423784bb098617b41a18073007215643dc858506c6166405a8564807311bc26185ed06861da40b687670a7e140c9958565016a0cf2001c00d001212a4001800109822fbc08c4003801a00240c7801b1ee6046425e84c1091201dc02380370bda12a400a82b9009a1354001815301461d2c18e81ab2b7e00e4024932d039254aa024c2db227500e6023874b014600dc2f6809b0092146435894f080534cec08c4015801a00a400a40339a3e04ca014d1ad00ce035c1da80090052130408c40298042019c06b8f730036176c0574015816e019c06b80090952005401091d90fce4614000801b0c2209d200ac037008e002400a80b3017600ac98881d503962ffc033806903d9009e2438370802b46ec9a181e70231004630688ff09ea54c2004c02700120054000835900520024033804b00460464057834d2b5a1f840198613035a00440714029804246b400080278012006c00acf73023100260048001002a006c03396451566091c025855516f900560338009002a000400d87171566091c21984891b6a00e402393312496009c014806f05be041c027c04f159e2e2c2718b86809f013c56684e11711013e26f84dd15a100a637c806b05bd009e070820309b100560048001009e0b64164803900ce012c026855500522b6c00a91c926fe082200ac00900ce012c2aa803900020134014804f15b6009c21b8014809f122406d402985b2039c0ff84d4804f0b7416c82d5059236d401c80930825005617e877c80130024a3d80090592586ca81877c801300e4234840f086e5ca4b0d8db500ce013c16b84db004e00243c88015000e1d74b2d401588d25ca401c840f086e586c16991e105ae36d4023848904c2005433e84650ac614e43ad8394801311a4b948039081e) (ReplayFast.packedGroup 6 0x3aa036c005021101ae002830c80cf00148054065800a037a031c00522c10176002918680b7001412b4051800a0362027c0050499011e00281cc808700140e24031800a065a016c005048500a6002814c804f0014107401f800a082a00cc00501ad005e27a80188027091c002c01300360004013868d000a1d74014801300360004a238026800b001400b8013004e1a3400d800108de09940a2801f005a163426386490062304416b86f905020a1c05040318b1a131c50d846f2a5e2e4c29c8065082900b600f8013004e1a34014c509017d007e00b8013004e006c0008265028a00760b08110800b005c00980270d1a006c000846f04ca051422e84650a02001450d86470a1217e437c83a30501001600980270d1a006c0008465182e0ae40028503064a038c00e875d0a42149415e81a105d204dc58640178026009c346801b000211bc13281450172005c23290c1003e191a00bc01301c6006c000846f002e119c243802c802f005c00fc013004e1a34071801b000200143b4875d0572156415e8030802f004c304801b0172009c34680e3000211bc00e9447030e046415c82ed07da03ec00b804729720ab200bc067001a004c00d801d000a3c5400f8016804f00a468f8013003600042378265028a019c0138391004b110c01240278026006c00080291a3e014c243802704ca05140028119262e1304197803f0b124cac2f8943500da134c16382d304b20c62014c0270026006c0008067088200a2013c005035a019c1fe84430026006c000846f004a004c00d80e300022284013816102ca019c0068013003600740718001005e0114b9884cf27b6218c254932310ae06542b7977f05720bb4bd14025890e58d48ae958b11ee04b40124031834200c40de402d802e009e009801b00a200b200fc0f501b5004e071801302ca009c00f82748027009c27d8265028a007413a805b2d560a4c6918001009e0794009804303f9013e02d96ab0002121c1678053196e09940a28d231a3e09d400e8077007e491c082816109824c5c53f8231190200f48cc91e30496013a02dc02700a2008a021c5510085014600e813100ce003401784fb25c205e408a4047803a019c00680f523d9010e0b095c680630074033800d08420bba013c0050359007e27d80670536003200ec00f004209d48d68005035a02dc05280e880331d0c30683110ff2231c44a86330d7e146a00bc0050115004e3058053090e1de4293400f808e0082002c013003a005c002801b00b623dc00e80170026001400d805b0566003c15c802705060a341dc8019047e142457980510ef215645db400580ce00340098019003a017c0188005006a009c141800f05720abc2ba8352803b0064009800f0572009c033800d005e007400d853d0232043409e80790fce4a6400f81730f8639d4133401f801e0ae400e801b0a7a004c00c8119021a04f4033800d005e01e43f2922104ba5d3c8ab401d802609940a2801d030202e4000801f00ba010c2438060803f000400c801d0302046405c817300ce00340178013001e0ae41328145003e121c030810d027a1fac73a406188de0dc200fc00102aa006400e8181001e0ae40028067087a00b409e8a20803b4a040004019803206048c888d7000100660478069001e009c3b882b90032099c124873f29110066013855b004e003c1c182b8802720d4023800f057200140138019003a1dc4009401d800a00641c3804707d2003c013806710ca1ea424386930dbd00660238274802709041f483871571003e007801325ce055c11d96a68027004c010400f801e57540004017800a009c033800d154e060467e823f050600d40ae919117d60aca009c0130a7a004c00b8019000a009c03385570f4d0066009801b00ee001401380670032155c0a9801d0232110c08687c324222c6200ec265028a09742448d1f0186014c03381a707190066009801782b6009c2ac801b000a019c04783150232110c3e1827b2672099a009c077001f0014013800102b6003c0c080130d26010c03e855906560b0c381831517ed004e00781810002009c0d7400f8002141447a400584ca051400280630002235c002c017003e0074030868d005a009c033800d0ab2004c00c8005001d018600f801d00ba00b400b802700ce00342ac801300320af40398005a4f2001202ec0270192075a021c027037a010c0eb4051850a562a00ec053090e007c05c8017004e09940a28067001a156400c801d0d8258d421784310bba16bc2db85e7023203143c6805100ba029c00287c32c9e099c1318bbd01ea0c04509405d817209940a285350a621472028c0270ab202e41328145066e0e2ca4580ba803b005c01385590032007c00e868d11ee00140c484d727d61aac35c806b0eda056c02e80d1023100768f180270ab2121c00f80b9002e09940a2801d04b60184035807f09ae452c040834b0946014496382968103055400b407f8a0a062406080b30ee901868f1850527d60624060877502b614cc069401da3c6121c00f80b9002e09940a280c32306135c9f5818b229600742db849f00fe0184035407f86b2005a030c6b90d56009c3b680512c95007600f80b904ca051424380c32306062c8a586bd0d56005c282915d08620184035801d0b3501ae01385592d0901863558017004e156400f80b904ca))) (q (q (ReplayFast.packedGroup 5 0xb611180a700470034005801b004232440574017803e002c516800f0066004c7aa802c801746b4034801904ea02dc1118017001605a4053800d277e008c0359237044a11b400780330c1a0594055805300024b943eb87dd25264874922862f04e615bc127963d2ab2460c25484bd29be04b4a14960b06c206b200bc06501160462005c065023200ec15c802f054e00340078033277e11b400080172c7a556425484bd29be13b4005804302fa06ec131826b03de011441388b7037600040298487001e00cc1bd81bd04f209cc1d8824f230604b4217960b0b3e54ac2ea85eb0efe1c042aa87be808b022415c404380aa0ed4022874302820dbc28d400b801e00cc25e800129be13b425480530572010c027805b0e86050428d80f5111e21d427284c92c160d84018800b008d005e15c93bf0092010c027805b028208bc00b82f50c0600c2024c56f057200bc9df800d009205f40dd826303de5f9446088870ba6167c8ae840b275e029478a4049801a012402ac24906be09ea024c3b5001a0214022c245007303d404a402f801a0194007816300520564138820d03de08d43a193bf08da0d4404d9734801f003c017804900f100be0178020801f0464032800f005f00bc01c80230032011408c800300de02ac02a87d72646010491d82b91eaa09d202ac03900464c2c00140458006011474d9417000500be00080390046000c01780771a0e006c03f40398096003403e8161010204640719731099e21ac3ef803900aa12a414580c680ab105c032801b1142012c0068045011900e6040811900ca105c07184cf0096006c450800d008a00e4254808c8073020408c806500fa11bc00d804b001a0584022955b00aa1da42a084ed01c600e40578779017d015620b807d01020464032846f02c2015426d8825028d015615c841700fa020408c806502c2556ca1b804b087611bc8d688d7011e13b405f85410a125c44320810500aa0dda047c0650036023c07184cf035a04dc58b408f8096003411f82b317a60a0a040c08100fa4c5c2b7803f235a0584025800d082e006403780ab00424c9404e8223015e161c2c7848906d60e52040c07d009601bc055839104e901f604781190096003403e8065003651ac040407d8032038c054807d000102a604780a70036046405f80b706f202ba053c065023102860328210811f4efc010808f00d209d204cc1810295023e025800d00320ffc071408b80921c5a043c1d9004d021611a81410e865b1494a8804800b001405a4037800a00da041c0051d710206002808280e30014038407f800a2aca003c005000d01f600280ac80f300140f64073800a) (ReplayFast.packedGroup 4 0x404427877a802b003c019801f007e0a9c00580090002008c12f826101fa00440af803d097a008420484c529be2074244804b002e1b5c1b9932f0e5600941ea83cf00a2154c013806d00d60052012c0130709008eac5801e8023007c02980090002122404b82b90016005c03f804b001a002400c824f15da027c0119195009e016c00880308047012c006824504f6060c3a1807a804300fc00f800900024574b1a968100ae072c212401f801e059200cc00b0041005e0348009803200240018059002e48fc0048003001e005c0b181ef001605741068065003602440b740178012063c0018059002e11bc012801b2b1623dc243800f006600fc98b933b054e00dca154017802e002c004818f0006562c127848700a6492c47b80650232007c3c582b9076a008c01c82ae80470ed4114826f0081007e001803504f65b0c91d4017801252fc00140098162005c0358008802f002c007815d06a2012c46b816b001a067427d8441267608341f6806500362284a25816e8013002c00780330012005c02580231b7611a426083910106007cb0e805120ba2d8c17d823704e9008e0058009002e012c016803500be008c032402d8016002400b804b046e02840118222802f08a414640098012531401f82a7002d0026005802d0096002414697530231)) (q (ReplayFast.packedGroup 3 0x442004d46b00360004237800905520adc2a8804c801351ac00d800102c2235c1f6804b001a000c00780331586087c0eb82830342120c27d944a800f000c9388509003607d40fe801d0001001678e80038006014c243801700ca001408c803f001223dcac5924b00e64bcc3c8802b000e01b40ee817b0cd20b24066842e8007005c0028019001e00a41a880750005001600b80650232002c00480010912194c00b807f009600340078033007e007c153802100220ca40af802304c2097c07e803d098a1024205801501260604051809927ba0dfc04385b900d6004c17e835715922cec59f8005167a2d0c0388b3101f2) (ReplayFast.packedGroup 2 0x3e02ac00088f7000a046403280030036121c007803300c20c2c02e4003800a046403480648003000c000801b1206029a000c0010006491c05381610006014c24380070b2a00240c280632305002623793eb09ae18dc2508466800f05840019247000e14240048067028a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41232 : (runProg 6 (evenMask 217) (s41232,get4 s41232 0) p41232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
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
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h36 h38 h44 h48 h56 h71 h72 h74 h82 h85 h104 h108 h111
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s41232 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,(R (R Z7506 u18 18) u82 82),(R u1 Z3 1)⟩,⟨Z1033,(R Z4716 u56 56),Z1033,Z1033⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5857 u56 56),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2695,Z6782,Z2695,Z2695⟩⟩,⟨⟨Z293,Z3694,Z7657,Z293⟩,⟨Z1232,(R (R Z4850 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u37 Z1970 37),(R (R Z6237 u18 18) u82 82),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2887,Z6926,Z2887,Z2887⟩⟩,⟨⟨Z596,Z3888,(R Z7782 u111 111),Z596⟩,⟨(R u91 Z1426 91),Z5115,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2307 101),(R (R Z6387 u18 18) u82 82),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3052,(R Z7027 u111 111),Z3052,Z3052⟩⟩,⟨⟨(R u71 Z752 71),(R Z4356 u56 56),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1548,(R Z5468 u36 36),Z1548,Z1548⟩,⟨(R Z2565 u18 18),Z6598,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3241,Z7384,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3538,(R (R (R Z7523 u18 18) u82 82) u104 104),(R u65 Z26 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z1789 u36 36),Z5966,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u101 Z2740 101),(R (R Z6803 u18 18) u82 82),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3763,Z7688,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2102 121),(R Z6274 u111 111),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2925 57),Z6945,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z648,(R (R Z4020 u8 8) u72 72),(R (R Z7809 u104 104) u111 111),Z648⟩,⟨(R Z1495 u85 85),(R Z5168 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2358,(R Z6462 u104 104),Z2358,Z2358⟩,⟨(R u121 Z3132 121),Z7303,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),Z4472,(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R u91 Z1585 91),Z5661,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2600,(R Z6623 u104 104),Z2600,Z2600⟩,⟨Z3292,(R (R Z7408 u18 18) u82 82),Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R (R (R Z7542 u18 18) u82 82) u104 104),Z88⟩,⟨Z1141,(R (R Z4800 u8 8) u72 72),Z1141,Z1141⟩,⟨(R (R Z1869 u104 104) u108 108),Z6016,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2794,Z6842,Z2794,Z2794⟩⟩,⟨⟨(R u74 Z501 74),Z3813,(R Z7723 u111 111),(R u74 Z501 74)⟩,⟨(R u27 Z1377 27),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u74 Z2161 74),Z6312,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2944 121),Z6976,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z687,Z4116,(R Z7848 u111 111),Z687⟩,⟨Z1512,(R Z5323 u56 56),Z1512,Z1512⟩,⟨Z2380,Z6512,Z2380,Z2380⟩,⟨Z3175,Z7334,Z3175,Z3175⟩⟩,⟨⟨(R Z829 u72 72),(R Z4556 u36 36),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1634,(R (R Z5757 u36 36) u56 56),Z1634,Z1634⟩,⟨Z2644,(R Z6681 u111 111),Z2644,Z2644⟩,⟨Z3314,(R Z7445 u104 104),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3642,(R (R Z7565 u18 18) u82 82),(R (R Z167 u8 8) u36 36)⟩,⟨(R u71 Z1194 71),(R (R (R Z4831 u8 8) u48 48) u72 72),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u101 Z1898 101),Z6062,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2831 u56 56),Z6870,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3854,Z7755,(R u91 Z554 91)⟩,⟨Z1394,(R Z5032 u56 56),Z1394,Z1394⟩,⟨(R u44 Z2233 44),(R (R Z6359 u18 18) u82 82),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2975 121),(R Z7001 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z710 74),Z4280,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1532,(R Z5408 u56 56),Z1532,Z1532⟩,⟨(R u121 Z2516 121),Z6558,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3200,Z7356,Z3200,Z3200⟩⟩,⟨⟨(R u91 Z979 91),Z4640,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1654,(R Z5800 u48 48),Z1654,Z1654⟩,⟨Z2678,(R Z6726 u111 111),Z2678,Z2678⟩,⟨Z3372,(R Z7467 u104 104),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3472,(R (R Z7510 u18 18) u82 82),(R u1 Z9 1)⟩,⟨(R Z1037 u82 82),Z4732,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1749,(R Z5870 u56 56),Z1749,Z1749⟩,⟨Z2700,(R Z6788 u111 111),Z2700,Z2700⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3729,(R Z7663 u104 104),(R (R Z297 u69 69) u72 72)⟩,⟨Z1240,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1240,Z1240⟩,⟨(R u101 (R u71 Z2000 71) 101),Z6249,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2894,Z6930,Z2894,Z2894⟩⟩,⟨⟨Z608,(R (R Z3979 u8 8) u72 72),(R Z7788 u111 111),Z608⟩,⟨(R u91 Z1430 91),Z5127,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2322 101),(R (R Z6392 u18 18) u82 82),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3099 u108 108),Z7031,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u71 Z761 71),Z4376,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1552,Z5478,Z1552,Z1552⟩,⟨Z2573,(R Z6608 u104 104),Z2573,Z2573⟩,⟨Z3259,(R Z7389 u111 111),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3547,(R (R Z7528 u18 18) u82 82),(R u65 Z33 65)⟩,⟨(R u21 Z1098 21),(R (R Z4769 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1813,(R (R Z5976 u18 18) u82 82),Z1813,Z1813⟩,⟨Z2760,Z6820,Z2760,Z2760⟩⟩,⟨⟨(R u65 Z450 65),Z3783,Z7694,(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z4883 u8 8) u48 48) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2117,Z6286,Z2117,Z2117⟩,⟨(R u121 Z2932 121),(R (R Z6950 u18 18) u82 82),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z668 u69 69),(R (R (R Z4035 u8 8) u56 56) u72 72),(R Z7813 u104 104),(R Z668 u69 69)⟩,⟨Z1500,(R Z5183 u56 56),Z1500,Z1500⟩,⟨Z2367,(R Z6473 u111 111),Z2367,Z2367⟩,⟨(R u121 Z3142 121),(R (R Z7308 u18 18) u82 82),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z807,Z4504,Z807,Z807⟩,⟨(R u91 Z1592 91),(R (R Z5713 u36 36) u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2616,(R Z6628 u104 104),Z2616,Z2616⟩,⟨Z3302,(R Z7426 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3603,(R (R (R Z7552 u18 18) u82 82) u111 111),(R u65 Z116 65)⟩,⟨(R Z1145 u85 85),(R (R (R Z4806 u8 8) u48 48) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1880 37),Z6028,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2801,Z6847,Z2801,Z2801⟩⟩,⟨⟨(R u74 Z509 74),Z3820,Z7735,(R u74 Z509 74)⟩,⟨(R u91 Z1381 91),Z4937,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2170,Z6325,Z2170,Z2170⟩,⟨(R u57 Z2948 57),Z6982,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z698 74),(R Z4163 u48 48),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1516,(R Z5366 u48 48),Z1516,Z1516⟩,⟨(R Z2403 u48 48),Z6526,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3181,Z7339,Z3181,Z3181⟩⟩,⟨⟨(R u65 Z872 65),(R Z4572 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1641,(R (R Z5771 u36 36) u48 48),Z1641,Z1641⟩,⟨Z2649,Z6698,Z2649,Z2649⟩,⟨Z3319,Z7450,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z187,Z3649,(R Z7638 u111 111),Z187⟩,⟨Z1203,(R (R Z4835 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u101 Z1936 101),(R Z6070 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2839,(R Z6875 u111 111),Z2839,Z2839⟩⟩,⟨⟨Z560,Z3861,(R Z7759 u111 111),Z560⟩,⟨(R u27 Z1398 27),(R Z5051 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R Z6368 u18 18) u82 82),(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,⟨(R u121 Z2979 121),Z7006,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z714 74),(R Z4300 u56 56),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1536,Z5431,Z1536,Z1536⟩,⟨(R u121 Z2529 121),Z6568,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3204,Z7361,Z3204,Z3204⟩⟩,⟨⟨Z989,(R (R Z4660 u48 48) u56 56),Z989,Z989⟩,⟨Z1658,(R Z5813 u56 56),Z1658,Z1658⟩,⟨Z2682,Z6730,Z2682,Z2682⟩,⟨Z3378,(R Z7480 u111 111),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3512,(R (R (R Z7514 u18 18) u82 82) u104 104),(R u1 Z16 1)⟩,⟨(R Z1041 u82 82),(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1761,Z5894,Z1761,Z1761⟩,⟨(R u37 Z2714 37),(R (R Z6794 u18 18) u82 82),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u71 Z346 71),Z3746,Z7674,(R u71 Z346 71)⟩,⟨(R Z1250 u72 72),(R (R (R Z4860 u8 8) u36 36) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),Z6257,(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,⟨Z2903,Z6935,Z2903,Z2903⟩⟩,⟨⟨Z628,(R (R Z3992 u8 8) u72 72),Z7794,Z628⟩,⟨(R u21 Z1455 21),Z5136,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2339,(R (R Z6398 u18 18) u82 82),Z2339,Z2339⟩,⟨(R Z3103 u108 108),Z7035,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z778,Z4412,Z778,Z778⟩,⟨(R u27 Z1559 27),(R Z5504 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2584,(R Z6613 u104 104),Z2584,Z2584⟩,⟨Z3264,(R (R Z7399 u18 18) u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R (R Z7533 u18 18) u82 82),(R u1 Z39 1)⟩,⟨(R u21 Z1105 21),(R (R Z4787 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1847,Z5992,Z1847,Z1847⟩,⟨(R (R Z2777 u38 38) u56 56),Z6829,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z491 74),Z3789,Z7699,(R u74 Z491 74)⟩,⟨(R u74 Z1345 74),(R (R (R Z4887 u8 8) u48 48) u72 72),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2128 44),(R (R Z6294 u18 18) u82 82),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2936 121),(R (R Z6955 u18 18) u82 82),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z673,(R (R Z4048 u8 8) u72 72),(R Z7817 u104 104),Z673⟩,⟨Z1504,Z5193,Z1504,Z1504⟩,⟨Z2372,Z6488,Z2372,Z2372⟩,⟨(R u121 Z3150 121),(R (R (R Z7312 u18 18) u82 82) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z815,Z4524,Z815,Z815⟩,⟨Z1606,(R (R Z5734 u48 48) u56 56),Z1606,Z1606⟩,⟨Z2624,(R Z6656 u111 111),Z2624,Z2624⟩,⟨Z3306,Z7432,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3619,(R (R Z7556 u18 18) u82 82),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u21 Z1149 21),(R (R Z4813 u8 8) u72 72),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6044,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2805,Z6853,Z2805,Z2805⟩⟩,⟨⟨(R u27 Z518 27),Z3824,Z7739,(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),Z4963,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2181,Z6333,Z2181,Z2181⟩,⟨(R u57 Z2952 57),Z6990,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4216 u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1521,(R (R Z5378 u36 36) u56 56),Z1521,Z1521⟩,⟨Z2477,(R Z6540 u104 104),Z2477,Z2477⟩,⟨Z3188,Z7344,Z3188,Z3188⟩⟩,⟨⟨(R u27 Z945 27),(R Z4588 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1646,(R Z5778 u36 36),Z1646,Z1646⟩,⟨(R (R Z2668 u36 36) u56 56),Z6715,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3339,(R Z7456 u111 111),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z191,Z3665,(R Z7647 u111 111),Z191⟩,⟨(R Z1223 u56 56),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z1940 101),(R Z6082 u111 111),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2850,Z6882,Z2850,Z2850⟩⟩,⟨⟨(R u44 Z574 44),Z3868,Z7766,(R u44 Z574 44)⟩,⟨(R u27 Z1402 27),(R Z5084 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2281 37),(R (R (R Z6372 u18 18) u82 82) u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7011 u104 104) u111 111),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z721,Z4316,Z721,Z721⟩,⟨Z1540,Z5443,Z1540,Z1540⟩,⟨Z2547,Z6578,Z2547,Z2547⟩,⟨Z3208,Z7367,Z3208,Z3208⟩⟩,⟨⟨Z1009,(R Z4680 u56 56),Z1009,Z1009⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5828 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2687,Z6769,Z2687,Z2687⟩,⟨Z3441,Z7485,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,(R (R Z7519 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R u21 Z1051 21),(R (R Z4753 u8 8) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1782,Z5930,Z1782,Z1782⟩,⟨(R u101 Z2729 101),(R (R (R Z6798 u18 18) u82 82) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u72 72),Z3752,(R Z7679 u111 111),(R (R u71 (R Z350 u69 69) 71) u72 72)⟩,⟨Z1254,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),Z1254,Z1254⟩,⟨(R u57 Z2070 57),Z6270,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2910 u104 104),(R Z6941 u111 111),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4004 u8 8) u72 72),(R Z7805 u104 104),(R Z643 u5 5)⟩,⟨Z1470,(R (R Z5150 u36 36) u48 48),Z1470,Z1470⟩,⟨(R (R Z2353 u38 38) u48 48),Z6454,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨(R u57 Z3112 57),Z7296,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4444 u48 48),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1566 27),Z5587,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2591 u82 82),(R Z6618 u104 104),(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨Z3277,(R (R (R Z7403 u18 18) u82 82) u104 104),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R (R Z7537 u18 18) u82 82),(R u65 Z65 65)⟩,⟨Z1115,(R (R Z4793 u8 8) u72 72),Z1115,Z1115⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6000 u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2784,Z6836,Z2784,Z2784⟩⟩,⟨⟨(R u74 Z497 74),Z3795,(R Z7718 u111 111),(R u74 Z497 74)⟩,⟨(R u27 Z1364 27),(R (R Z4892 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2148,Z6305,Z2148,Z2148⟩,⟨(R u121 Z2940 121),Z6971,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z680,(R Z4095 u48 48),Z7840,Z680⟩,⟨Z1508,Z5315,Z1508,Z1508⟩,⟨Z2376,Z6497,Z2376,Z2376⟩,⟨Z3166,(R (R Z7317 u18 18) u82 82),Z3166,Z3166⟩⟩,⟨⟨(R Z824 u72 72),(R Z4540 u56 56),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1622,(R Z5743 u56 56),Z1622,Z1622⟩,⟨Z2632,Z6665,Z2632,Z2632⟩,⟨Z3310,Z7440,Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z141,Z3635,(R (R (R Z7560 u18 18) u82 82) u111 111),Z141⟩,⟨(R u71 Z1180 71),(R (R (R Z4819 u8 8) u48 48) u72 72),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u101 Z1892 101),(R (R Z6048 u18 18) u82 82),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2824,(R Z6860 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z544 91),Z3837,(R Z7745 u104 104),(R u91 Z544 91)⟩,⟨(R u91 Z1390 91),(R (R Z5014 u36 36) u48 48),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2220 u108 108),(R (R Z6354 u18 18) u82 82),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2956 57),(R Z6996 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z706,Z4264,Z706,Z706⟩,⟨Z1528,(R Z5400 u48 48),Z1528,Z1528⟩,⟨(R (R (R Z2486 u104 104) u108 108) u111 111),(R Z6550 u111 111),(R (R (R Z2486 u104 104) u108 108) u111 111),(R (R (R Z2486 u104 104) u108 108) u111 111)⟩,⟨Z3195,Z7350,Z3195,Z3195⟩⟩,⟨⟨(R u91 Z970 91),Z4616,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1650,(R (R Z5784 u36 36) u56 56),Z1650,Z1650⟩,⟨Z2674,Z6721,Z2674,Z2674⟩,⟨Z3353,(R (R Z7463 u104 104) u111 111),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3689,(R Z7652 u104 104),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R (R Z4845 u8 8) u56 56) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z1959 37),Z6094,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2856,Z6920,Z2856,Z2856⟩⟩,⟨⟨(R u44 Z585 44),Z3877,(R Z7772 u104 104),(R u44 Z585 44)⟩,⟨(R u91 Z1422 91),(R Z5095 u48 48),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2290 37),(R (R (R Z6382 u18 18) u82 82) u111 111),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7015 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z728,Z4340,Z728,Z728⟩,⟨Z1544,Z5462,Z1544,Z1544⟩,⟨Z2558,Z6590,Z2558,Z2558⟩,⟨Z3219,(R Z7374 u104 104),Z3219,Z3219⟩⟩,⟨⟨Z1021,Z4700,Z1021,Z1021⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5848 u48 48) u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2691,(R Z6774 u111 111),Z2691,Z2691⟩,⟨Z3449,(R (R Z7501 u18 18) u82 82),Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,(R (R (R Z7507 u18 18) u82 82) u111 111),(R u1 Z5 1)⟩,⟨Z1034,(R Z4720 u56 56),Z1034,Z1034⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5863 u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2696,Z6784,Z2696,Z2696⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3696,Z7658,(R (R Z294 u69 69) u72 72)⟩,⟨Z1234,(R (R Z4851 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u37 Z1972 37),(R (R Z6238 u18 18) u82 82),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2889,(R Z6927 u111 111),Z2889,Z2889⟩⟩,⟨⟨(R u74 Z602 74),Z3890,Z7784,(R u74 Z602 74)⟩,⟨(R u91 Z1427 91),Z5116,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2310 101),(R (R Z6388 u18 18) u82 82),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u44 Z3069 44),(R Z7028 u111 111),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z753,Z4360,Z753,Z753⟩,⟨Z1549,(R (R Z5469 u36 36) u56 56),Z1549,Z1549⟩,⟨(R Z2567 u18 18),Z6600,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3246,Z7385,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3539,(R (R Z7525 u18 18) u82 82),(R u65 Z27 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R (R Z4761 u8 8) u48 48) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1791,Z5969,Z1791,Z1791⟩,⟨(R Z2748 u85 85),(R (R Z6804 u18 18) u82 82),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3775,Z7691,(R u74 (R u65 Z437 65) 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z4876 u8 8) u48 48) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2106 121),(R Z6276 u111 111),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2929 57),(R (R Z6947 u18 18) u82 82),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z660,(R (R (R Z4024 u8 8) u48 48) u72 72),(R (R Z7810 u104 104) u111 111),Z660⟩,⟨Z1496,(R (R Z5174 u48 48) u56 56),Z1496,Z1496⟩,⟨Z2361,Z6469,Z2361,Z2361⟩,⟨(R u121 Z3136 121),Z7304,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R Z4476 u36 36),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R u91 Z1586 91),(R (R Z5668 u36 36) u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2604,(R Z6624 u104 104),Z2604,Z2604⟩,⟨Z3293,(R (R Z7409 u18 18) u82 82),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3593,(R (R (R Z7543 u18 18) u82 82) u104 104),(R u1 Z91 1)⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z4801 u8 8) u72 72),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6018,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2796,(R Z6843 u111 111),Z2796,Z2796⟩⟩,⟨⟨(R u74 Z506 74),Z3814,(R Z7724 u111 111),(R u74 Z506 74)⟩,⟨(R u91 Z1378 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u74 Z2162 74),Z6313,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2945 121),(R Z6977 u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z691,Z4128,Z7849,Z691⟩,⟨Z1513,Z5324,Z1513,Z1513⟩,⟨Z2381,(R Z6513 u111 111),Z2381,Z2381⟩,⟨Z3178,(R Z7335 u104 104),Z3178,Z3178⟩⟩,⟨⟨Z830,(R Z4560 u36 36),Z830,Z830⟩,⟨Z1635,(R (R Z5761 u36 36) u48 48),Z1635,Z1635⟩,⟨Z2645,(R Z6682 u111 111),Z2645,Z2645⟩,⟨Z3315,Z7447,Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z176,Z3644,(R (R Z7566 u18 18) u82 82),Z176⟩,⟨(R Z1196 u85 85),(R (R Z4832 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1899 101),Z6064,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2834,Z6871,Z2834,Z2834⟩⟩,⟨⟨(R u91 Z555 91),Z3858,Z7756,(R u91 Z555 91)⟩,⟨(R u27 Z1395 27),(R (R Z5038 u48 48) u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2239 44),(R (R Z6362 u18 18) u82 82),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2976 121),Z7003,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z711,(R Z4288 u48 48),Z711,Z711⟩,⟨Z1533,(R Z5412 u56 56),Z1533,Z1533⟩,⟨(R u121 Z2519 121),Z6562,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3201,(R Z7357 u111 111),Z3201,Z3201⟩⟩,⟨⟨(R u91 Z980 91),Z4644,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1655,(R Z5807 u56 56),Z1655,Z1655⟩,⟨Z2679,Z6727,Z2679,Z2679⟩,⟨Z3373,Z7475,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3475,(R (R Z7511 u18 18) u82 82),(R u1 Z10 1)⟩,⟨(R Z1038 u82 82),(R (R Z4738 u8 8) u72 72),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1752,(R Z5871 u56 56),Z1752,Z1752⟩,⟨(R u37 Z2703 37),Z6790,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z298 u69 69),Z3742,(R Z7664 u104 104),(R Z298 u69 69)⟩,⟨Z1242,(R (R Z4856 u8 8) u72 72),Z1242,Z1242⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),Z6252,(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,⟨Z2896,Z6931,Z2896,Z2896⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z3980 u8 8) u72 72),(R Z7789 u111 111),(R Z616 u108 108)⟩,⟨Z1446,(R Z5128 u36 36),Z1446,Z1446⟩,⟨(R Z2325 u111 111),(R (R Z6393 u18 18) u82 82),(R Z2325 u111 111),(R Z2325 u111 111)⟩,⟨Z3100,Z7032,Z3100,Z3100⟩⟩,⟨⟨(R u71 Z764 71),Z4380,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1553,Z5485,Z1553,Z1553⟩,⟨Z2578,(R (R Z6609 u104 104) u111 111),Z2578,Z2578⟩,⟨(R Z3260 u111 111),(R Z7390 u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3548,(R (R Z7529 u18 18) u82 82),(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 Z1099 21),(R (R (R Z4777 u8 8) u48 48) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1814,Z5982,Z1814,Z1814⟩,⟨Z2762,(R Z6821 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u74 Z486 74),Z3784,Z7695,(R u74 Z486 74)⟩,⟨(R (R Z1328 u10 10) u18 18),(R (R (R Z4884 u8 8) u48 48) u72 72),(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u44 Z2118 44),Z6288,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2933 121),(R (R (R Z6951 u18 18) u82 82) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z669 u69 69),(R (R (R Z4036 u8 8) u56 56) u72 72),(R Z7814 u104 104),(R Z669 u69 69)⟩,⟨Z1501,(R Z5187 u56 56),Z1501,Z1501⟩,⟨Z2368,(R Z6474 u111 111),Z2368,Z2368⟩,⟨(R u121 Z3143 121),(R (R Z7309 u18 18) u82 82),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z809,Z4508,Z809,Z809⟩,⟨(R u91 Z1596 91),(R Z5718 u48 48),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2618,(R Z6653 u111 111),Z2618,Z2618⟩,⟨Z3303,Z7428,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R (R Z7553 u18 18) u82 82),(R u65 Z117 65)⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z4807 u8 8) u72 72),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u37 Z1882 37),Z6038,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2802,(R Z6848 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u74 Z510 74),Z3821,(R Z7736 u111 111),(R u74 Z510 74)⟩,⟨(R u91 Z1382 91),(R Z4956 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2171 44),Z6326,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u57 Z2949 57),Z6983,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z699,Z4180,Z699,Z699⟩,⟨Z1517,(R (R Z5375 u36 36) u48 48),Z1517,Z1517⟩,⟨(R Z2404 u48 48),Z6534,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3183,Z7340,Z3183,Z3183⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R (R Z4576 u36 36) u56 56),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1642,(R Z5774 u36 36),Z1642,Z1642⟩,⟨Z2651,Z6700,Z2651,Z2651⟩,⟨Z3321,Z7451,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3651,Z7643,(R Z188 u72 72)⟩,⟨Z1206,(R (R Z4836 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u101 Z1937 101),(R Z6072 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2840,(R Z6876 u111 111),Z2840,Z2840⟩⟩,⟨⟨Z565,Z3862,(R Z7760 u111 111),Z565⟩,⟨(R u27 Z1399 27),(R Z5066 u48 48),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R (R Z6369 u18 18) u82 82) u104 104),(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,⟨(R u121 Z2980 121),Z7007,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4304,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1537,Z5432,Z1537,Z1537⟩,⟨(R u121 Z2532 121),(R Z6569 u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3205,(R Z7362 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z995,(R Z4664 u48 48),Z995,Z995⟩,⟨Z1659,(R Z5818 u48 48),Z1659,Z1659⟩,⟨Z2684,Z6764,Z2684,Z2684⟩,⟨Z3380,(R Z7481 u111 111),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3515,(R (R Z7516 u18 18) u82 82),(R u1 Z17 1)⟩,⟨(R u21 Z1044 21),(R (R (R Z4744 u8 8) u48 48) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1762,(R (R Z5898 u18 18) u82 82),Z1762,Z1762⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6795 u18 18) u82 82),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3747,Z7675,(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R Z1251 u72 72),(R (R (R (R Z4861 u8 8) u36 36) u48 48) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),Z6258,(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,⟨(R Z2906 u104 104),Z6936,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z3996 u8 8) u72 72),Z7795,(R Z639 u5 5)⟩,⟨(R u21 Z1461 21),(R Z5141 u48 48),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2348,(R (R Z6400 u18 18) u82 82),Z2348,Z2348⟩,⟨Z3105,Z7036,Z3105,Z3105⟩⟩,⟨⟨Z780,Z4416,Z780,Z780⟩,⟨(R u27 Z1560 27),(R Z5545 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2588,(R Z6614 u104 104),Z2588,Z2588⟩,⟨Z3265,(R (R Z7400 u18 18) u82 82),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3568,(R (R (R Z7534 u18 18) u82 82) u111 111),(R u1 Z42 1)⟩,⟨Z1109,(R (R Z4788 u8 8) u72 72),Z1109,Z1109⟩,⟨Z1848,Z5994,Z1848,Z1848⟩,⟨(R Z2778 u38 38),Z6830,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 Z492 74),Z3792,(R Z7700 u111 111),(R u74 Z492 74)⟩,⟨(R u74 Z1352 74),(R (R (R Z4888 u8 8) u48 48) u72 72),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2129 44),(R (R Z6295 u18 18) u82 82),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2937 121),(R (R Z6956 u18 18) u82 82),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z674,Z4072,(R Z7833 u111 111),Z674⟩,⟨Z1505,(R Z5281 u56 56),Z1505,Z1505⟩,⟨Z2373,Z6489,Z2373,Z2373⟩,⟨Z3155,(R (R Z7314 u18 18) u82 82),Z3155,Z3155⟩⟩,⟨⟨Z816,(R Z4528 u48 48),Z816,Z816⟩,⟨Z1614,(R Z5735 u48 48),Z1614,Z1614⟩,⟨Z2626,Z6660,Z2626,Z2626⟩,⟨Z3307,Z7434,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3620,(R (R (R Z7557 u18 18) u82 82) u111 111),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u21 Z1150 21),(R (R Z4814 u8 8) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1889 101),(R (R Z6045 u18 18) u82 82),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2806,Z6854,Z2806,Z2806⟩⟩,⟨⟨(R u27 Z522 27),Z3830,Z7740,(R u27 Z522 27)⟩,⟨(R u91 Z1387 91),(R Z4984 u48 48),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2211,Z6334,Z2211,Z2211⟩,⟨(R u57 Z2953 57),Z6992,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4244,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1522,(R Z5379 u36 36),Z1522,Z1522⟩,⟨(R (R (R Z2482 u104 104) u108 108) u111 111),Z6545,(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R (R Z2482 u104 104) u108 108) u111 111)⟩,⟨Z3192,Z7347,Z3192,Z3192⟩⟩,⟨⟨(R u27 Z954 27),(R Z4596 u48 48),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1647,(R (R Z5779 u36 36) u56 56),Z1647,Z1647⟩,⟨(R (R Z2670 u36 36) u56 56),Z6716,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3341,Z7459,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3666,Z7648,(R Z192 u72 72)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R (R Z4842 u8 8) u48 48) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1941 101),(R Z6084 u111 111),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2853,Z6883,Z2853,Z2853⟩⟩,⟨⟨Z582,Z3873,Z7768,Z582⟩,⟨(R u27 Z1403 27),Z5089,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2284 37),(R (R Z6377 u18 18) u82 82),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7012 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z724,Z4320,Z724,Z724⟩,⟨Z1541,(R Z5450 u56 56),Z1541,Z1541⟩,⟨Z2552,Z6580,Z2552,Z2552⟩,⟨Z3209,(R Z7371 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R Z1010 u18 18),Z4688,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5832 u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2688,Z6770,Z2688,Z2688⟩,⟨Z3443,Z7486,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,(R (R Z7520 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4755 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1786 u36 36),Z5946,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u101 Z2732 101),(R (R Z6800 u18 18) u82 82),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3753,(R Z7680 u111 111),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2076 57),Z6271,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2911 u104 104),Z6942,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4008 u8 8) u72 72),(R Z7806 u104 104),(R Z644 u5 5)⟩,⟨Z1476,(R Z5151 u36 36),Z1476,Z1476⟩,⟨(R Z2354 u38 38),Z6456,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z3116 57),Z7297,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R Z4456 u56 56),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R u27 Z1572 27),(R Z5594 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2592 u82 82),(R Z6619 u104 104),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨(R (R Z3285 u48 48) u56 56),(R (R Z7405 u18 18) u82 82),(R (R Z3285 u48 48) u56 56),(R (R Z3285 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3575,(R (R Z7538 u18 18) u82 82),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1135,(R (R (R Z4795 u8 8) u56 56) u72 72),Z1135,Z1135⟩,⟨(R (R Z1866 u104 104) u108 108),Z6006,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2788,Z6837,Z2788,Z2788⟩⟩,⟨⟨(R u74 Z498 74),Z3799,Z7719,(R u74 Z498 74)⟩,⟨(R u27 Z1367 27),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u74 Z2150 74),Z6306,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2941 121),Z6972,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z681,(R Z4096 u48 48),(R Z7844 u111 111),Z681⟩,⟨Z1509,Z5316,Z1509,Z1509⟩,⟨Z2377,Z6498,Z2377,Z2377⟩,⟨Z3172,(R (R Z7318 u18 18) u82 82),Z3172,Z3172⟩⟩,⟨⟨(R Z825 u72 72),Z4544,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1626,(R Z5747 u56 56),Z1626,Z1626⟩,⟨Z2639,Z6666,Z2639,Z2639⟩,⟨Z3311,Z7441,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3637,(R (R Z7561 u18 18) u82 82),(R (R Z163 u8 8) u36 36)⟩,⟨(R u71 Z1182 71),(R (R Z4826 u8 8) u72 72),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u101 Z1894 101),Z6054,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2827 u56 56),(R Z6861 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3839,(R Z7746 u104 104),(R u91 Z546 91)⟩,⟨(R u91 Z1391 91),(R Z5022 u48 48),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2221 u108 108) u111 111),(R (R Z6356 u18 18) u82 82),(R (R Z2221 u108 108) u111 111),(R (R Z2221 u108 108) u111 111)⟩,⟨Z2972,Z6998,Z2972,Z2972⟩⟩,⟨⟨Z707,Z4268,Z707,Z707⟩,⟨Z1529,(R Z5401 u48 48),Z1529,Z1529⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6552 u111 111),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3196,Z7351,Z3196,Z3196⟩⟩,⟨⟨(R u91 Z971 91),(R Z4624 u48 48),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1651,(R Z5789 u48 48),Z1651,Z1651⟩,⟨Z2675,Z6722,Z2675,Z2675⟩,⟨Z3355,(R Z7464 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3690,Z7654,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1228,(R (R Z4846 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u37 Z1960 37),Z6096,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2857,Z6921,Z2857,Z2857⟩⟩,⟨⟨(R Z586 u10 10),Z3879,(R Z7773 u104 104),(R Z586 u10 10)⟩,⟨(R u91 Z1423 91),(R Z5098 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2291 37),(R (R (R Z6384 u18 18) u82 82) u111 111),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7022 u111 111),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z737,(R Z4343 u48 48),Z737,Z737⟩,⟨Z1545,(R Z5465 u36 36),Z1545,Z1545⟩,⟨Z2562,Z6592,Z2562,Z2562⟩,⟨Z3233,(R Z7375 u104 104),Z3233,Z3233⟩⟩,⟨⟨Z1022,Z4704,Z1022,Z1022⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5849 u48 48) u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2692,Z6776,Z2692,Z2692⟩,⟨Z3451,(R (R Z7502 u18 18) u82 82),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3470,(R (R Z7508 u18 18) u82 82),(R u1 Z6 1)⟩,⟨Z1035,Z4724,Z1035,Z1035⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5864 u56 56),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2698,(R Z6785 u104 104),Z2698,Z2698⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3726,(R Z7661 u104 104),(R (R Z295 u69 69) u72 72)⟩,⟨Z1236,(R (R (R Z4852 u8 8) u48 48) u72 72),Z1236,Z1236⟩,⟨(R u101 Z1996 101),Z6245,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2890,Z6928,Z2890,Z2890⟩⟩,⟨⟨(R u74 Z603 74),Z3891,Z7785,(R u74 Z603 74)⟩,⟨(R u91 Z1428 91),(R Z5120 u48 48),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2311 101),(R (R Z6389 u18 18) u82 82),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3074,(R Z7029 u111 111),Z3074,Z3074⟩⟩,⟨⟨(R u71 Z755 71),Z4364,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1550,(R Z5470 u36 36),Z1550,Z1550⟩,⟨Z2568,(R Z6605 u104 104),Z2568,Z2568⟩,⟨Z3252,Z7386,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,(R (R (R Z7526 u18 18) u82 82) u111 111),(R u65 Z31 65)⟩,⟨Z1095,(R (R (R Z4764 u8 8) u56 56) u72 72),Z1095,Z1095⟩,⟨Z1811,(R (R Z5974 u18 18) u82 82),Z1811,Z1811⟩,⟨Z2753,(R (R Z6805 u18 18) u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3776,(R Z7692 u111 111),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4878 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2109 121),Z6282,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2930 121),(R (R Z6948 u18 18) u82 82),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4028 u8 8) u72 72),(R (R Z7811 u104 104) u111 111),(R Z665 u69 69)⟩,⟨(R Z1498 u85 85),(R Z5175 u48 48),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2365,Z6470,Z2365,Z2365⟩,⟨(R u121 Z3137 121),Z7305,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z804,(R Z4488 u48 48),Z804,Z804⟩,⟨(R u91 Z1590 91),(R Z5676 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2606,(R Z6625 u104 104),Z2606,Z2606⟩,⟨Z3298,(R (R Z7410 u18 18) u82 82),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R (R (R Z7544 u18 18) u82 82) u104 104),(R u1 Z92 1)⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z4802 u8 8) u72 72),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1878 37),Z6022,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2797,Z6844,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z507 74),Z3816,Z7727,(R u74 Z507 74)⟩,⟨(R u91 Z1379 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u74 Z2163 74),(R Z6317 u104 104),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2946,Z6979,Z2946,Z2946⟩⟩,⟨⟨(R Z694 u10 10),Z4136,Z7850,(R Z694 u10 10)⟩,⟨Z1514,(R Z5356 u48 48),Z1514,Z1514⟩,⟨Z2394,Z6517,Z2394,Z2394⟩,⟨Z3179,Z7337,Z3179,Z3179⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4564 u36 36) u48 48),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1636,(R Z5763 u36 36),Z1636,Z1636⟩,⟨Z2646,(R Z6686 u111 111),Z2646,Z2646⟩,⟨Z3316,(R Z7448 u111 111),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z182,Z3645,Z7633,Z182⟩,⟨Z1201,(R (R Z4833 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u101 Z1901 101),Z6066,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2836,Z6872,Z2836,Z2836⟩⟩,⟨⟨(R u91 Z557 91),Z3859,Z7757,(R u91 Z557 91)⟩,⟨(R u27 Z1396 27),(R Z5039 u48 48),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R Z6364 u18 18) u82 82),(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,⟨(R u121 Z2977 121),(R Z7004 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z712,Z4292,Z712,Z712⟩,⟨Z1534,(R Z5413 u56 56),Z1534,Z1534⟩,⟨(R u121 Z2523 121),Z6564,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3202,Z7359,Z3202,Z3202⟩⟩,⟨⟨(R u91 Z982 91),(R Z4652 u48 48),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1656,(R Z5811 u56 56),Z1656,Z1656⟩,⟨Z2680,Z6728,Z2680,Z2680⟩,⟨Z3375,Z7476,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3508,(R (R Z7512 u18 18) u82 82),(R u1 Z11 1)⟩,⟨(R Z1039 u82 82),(R (R Z4739 u8 8) u72 72),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1759,Z5879,Z1759,Z1759⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6791,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u71 Z343 71),Z3743,(R Z7665 u104 104),(R u71 Z343 71)⟩,⟨(R Z1248 u72 72),(R (R Z4857 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),Z6254,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,⟨Z2898,(R (R Z6932 u18 18) u82 82),Z2898,Z2898⟩⟩,⟨⟨Z618,(R (R Z3984 u8 8) u72 72),(R Z7790 u111 111),Z618⟩,⟨Z1447,(R Z5131 u48 48),Z1447,Z1447⟩,⟨Z2329,(R (R Z6394 u18 18) u82 82),Z2329,Z2329⟩,⟨(R Z3101 u108 108),Z7033,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z773 u111 111),(R Z4384 u36 36),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u27 Z1554 27),(R (R Z5490 u48 48) u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2579,(R (R Z6610 u104 104) u111 111),Z2579,Z2579⟩,⟨(R Z3262 u111 111),Z7392,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩,⟨⟨⟨Z35,Z3550,(R (R Z7530 u18 18) u82 82),Z35⟩,⟨(R u21 Z1103 21),(R (R Z4784 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1815,Z5986,Z1815,Z1815⟩,⟨(R (R Z2774 u38 38) u56 56),Z6823,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z488 74),Z3786,Z7696,(R u74 Z488 74)⟩,⟨(R Z1330 u10 10),(R (R (R (R Z4885 u8 8) u48 48) u56 56) u72 72),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2119 44),Z6289,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2934 121),(R (R Z6953 u18 18) u82 82),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4040 u8 8) u72 72),(R Z7815 u104 104),(R Z670 u69 69)⟩,⟨Z1502,(R Z5188 u56 56),Z1502,Z1502⟩,⟨Z2369,(R Z6476 u111 111),Z2369,Z2369⟩,⟨(R u121 Z3144 121),(R (R Z7310 u18 18) u82 82),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z810,Z4512,Z810,Z810⟩,⟨(R u91 Z1597 91),(R Z5725 u48 48),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2621,(R Z6654 u111 111),Z2621,Z2621⟩,⟨Z3304,(R Z7429 u111 111),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R (R Z7554 u18 18) u82 82),(R u65 Z118 65)⟩,⟨(R Z1147 u82 82),(R (R (R Z4809 u8 8) u56 56) u72 72),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1883 37),Z6040,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2803,Z6850,Z2803,Z2803⟩⟩,⟨⟨(R u74 Z511 74),Z3822,Z7737,(R u74 Z511 74)⟩,⟨(R u91 Z1383 91),Z4957,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2172 44),Z6328,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2950 57),Z6986,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z700,Z4184,Z700,Z700⟩,⟨Z1518,(R Z5376 u36 36),Z1518,Z1518⟩,⟨(R Z2406 u48 48),Z6536,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3184,Z7341,Z3184,Z3184⟩⟩,⟨⟨Z936,(R Z4580 u36 36),Z936,Z936⟩,⟨Z1643,(R (R Z5775 u36 36) u56 56),Z1643,Z1643⟩,⟨Z2656,Z6702,Z2656,Z2656⟩,⟨Z3322,Z7452,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3661,(R Z7644 u104 104),(R Z189 u72 72)⟩,⟨Z1212,(R (R Z4837 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u101 Z1938 101),Z6078,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2841,Z6880,Z2841,Z2841⟩⟩,⟨⟨Z570,Z3864,(R Z7761 u111 111),Z570⟩,⟨(R u27 Z1400 27),(R Z5069 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2276,(R (R (R Z6370 u18 18) u82 82) u104 104),Z2276,Z2276⟩,⟨(R u121 Z2981 121),Z7008,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4308,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1538,(R Z5439 u56 56),Z1538,Z1538⟩,⟨Z2537,(R Z6570 u104 104),Z2537,Z2537⟩,⟨Z3206,Z7364,Z3206,Z3206⟩⟩,⟨⟨Z999,(R Z4668 u48 48),Z999,Z999⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5819 u48 48) u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2685,(R (R Z6765 u18 18) u82 82),Z2685,Z2685⟩,⟨Z3401,(R Z7482 u111 111),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3517,(R (R (R Z7517 u18 18) u82 82) u111 111),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1046 21),(R (R (R Z4747 u8 8) u56 56) u72 72),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1763,Z5906,Z1763,Z1763⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6796 u18 18) u82 82),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u72 72),Z3749,Z7676,(R (R u71 (R Z348 u69 69) 71) u72 72)⟩,⟨(R Z1252 u72 72),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R Z6261 u104 104),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,⟨(R Z2908 u104 104),(R Z6938 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4000 u8 8) u72 72),(R (R Z7803 u104 104) u111 111),(R Z640 u5 5)⟩,⟨(R u21 Z1462 21),Z5146,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R (R Z2350 u38 38) u48 48),Z6449,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨(R u57 Z3106 57),(R (R Z7293 u18 18) u82 82),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z783,Z4420,Z783,Z783⟩,⟨(R u27 Z1564 27),(R (R Z5547 u36 36) u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2589 u82 82),(R Z6616 u104 104),(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3268,(R (R Z7401 u18 18) u82 82),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3570,(R (R Z7535 u18 18) u82 82),(R u65 Z62 65)⟩,⟨Z1110,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1110,Z1110⟩,⟨Z1854,(R Z5997 u104 104),Z1854,Z1854⟩,⟨(R (R Z2779 u38 38) u56 56),Z6833,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z495 74),Z3793,Z7702,(R u74 Z495 74)⟩,⟨(R Z1355 u82 82),(R (R (R Z4890 u8 8) u56 56) u72 72),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u44 Z2131 44),(R (R Z6296 u18 18) u82 82),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2938 121),(R (R Z6957 u18 18) u82 82),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z675,Z4080,(R Z7834 u111 111),Z675⟩,⟨Z1506,(R Z5288 u56 56),Z1506,Z1506⟩,⟨Z2374,Z6494,Z2374,Z2374⟩,⟨Z3158,(R (R (R Z7315 u18 18) u82 82) u111 111),Z3158,Z3158⟩⟩,⟨⟨Z819,Z4532,Z819,Z819⟩,⟨Z1620,(R Z5736 u48 48),Z1620,Z1620⟩,⟨Z2627,Z6662,Z2627,Z2627⟩,⟨Z3308,Z7435,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R (R (R Z7558 u18 18) u82 82) u111 111),(R u65 Z129 65)⟩,⟨(R u21 Z1152 21),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1890 101),(R (R Z6046 u18 18) u82 82),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2817,(R Z6857 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u27 Z531 27),Z3833,(R Z7742 u104 104),(R u27 Z531 27)⟩,⟨(R u91 Z1388 91),(R Z5005 u48 48),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2217 u108 108) u111 111),Z6341,(R (R Z2217 u108 108) u111 111),(R (R Z2217 u108 108) u111 111)⟩,⟨(R u57 Z2954 57),(R Z6993 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4248,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1525,(R Z5386 u56 56),Z1525,Z1525⟩,⟨(R (R (R Z2483 u104 104) u108 108) u111 111),Z6547,(R (R (R Z2483 u104 104) u108 108) u111 111),(R (R (R Z2483 u104 104) u108 108) u111 111)⟩,⟨Z3193,(R Z7348 u111 111),Z3193,Z3193⟩⟩,⟨⟨(R u91 Z964 91),(R Z4608 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1648,(R Z5780 u36 36),Z1648,Z1648⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z6717 u18 18) u82 82),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3351,Z7460,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3668,Z7649,(R Z193 u72 72)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4843 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z1957 u104 104),Z6086,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2854,Z6917,Z2854,Z2854⟩⟩,⟨⟨(R u44 Z583 44),Z3874,(R Z7770 u104 104),(R u44 Z583 44)⟩,⟨(R u27 Z1404 27),Z5090,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2285 37),(R (R Z6378 u18 18) u82 82),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7013 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z725,Z4324,Z725,Z725⟩,⟨Z1542,Z5452,Z1542,Z1542⟩,⟨Z2553,(R Z6582 u111 111),Z2553,Z2553⟩,⟨Z3210,(R (R Z7372 u104 104) u111 111),Z3210,Z3210⟩⟩,⟨⟨(R Z1011 u18 18),Z4692,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5845 u48 48),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2689,(R Z6771 u104 104),Z2689,Z2689⟩,⟨Z3446,Z7487,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R (R Z7521 u18 18) u82 82),(R u65 Z23 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4756 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z1787 u36 36),Z5954,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u101 Z2734 101),(R (R (R Z6801 u18 18) u82 82) u111 111),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z406,Z3754,Z7683,Z406⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2093 121),Z6272,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2916 57),Z6943,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z645,(R (R (R Z4012 u8 8) u36 36) u72 72),(R Z7807 u104 104),Z645⟩,⟨Z1483,(R (R Z5153 u36 36) u56 56),Z1483,Z1483⟩,⟨(R (R Z2355 u38 38) u48 48),Z6460,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R u57 Z3117 57),(R Z7299 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z800 u48 48),Z4460,(R Z800 u48 48),(R Z800 u48 48)⟩,⟨(R u91 Z1580 91),Z5596,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2593 u82 82),(R Z6620 u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R (R Z3289 u48 48) u56 56),(R (R (R Z7406 u18 18) u82 82) u111 111),(R (R Z3289 u48 48) u56 56),(R (R Z3289 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,(R (R (R Z7540 u18 18) u82 82) u104 104),(R u65 Z68 65)⟩,⟨Z1136,(R (R Z4797 u8 8) u72 72),Z1136,Z1136⟩,⟨(R Z1867 u104 104),(R Z6010 u111 111),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2790,Z6839,Z2790,Z2790⟩⟩,⟨⟨(R u74 Z499 74),Z3810,Z7720,(R u74 Z499 74)⟩,⟨(R u27 Z1368 27),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u74 Z2152 74),Z6308,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2942 121),Z6973,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z685,(R Z4108 u56 56),(R Z7845 u111 111),Z685⟩,⟨Z1510,Z5321,Z1510,Z1510⟩,⟨Z2378,Z6509,Z2378,Z2378⟩,⟨Z3173,(R (R Z7319 u18 18) u82 82),Z3173,Z3173⟩⟩,⟨⟨Z826,Z4548,Z826,Z826⟩,⟨Z1628,(R Z5748 u56 56),Z1628,Z1628⟩,⟨Z2641,Z6669,Z2641,Z2641⟩,⟨Z3312,Z7442,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3639,(R (R Z7562 u18 18) u82 82),(R (R Z164 u8 8) u36 36)⟩,⟨(R u71 Z1184 71),(R (R Z4827 u8 8) u72 72),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u101 Z1895 101),Z6058,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2829 u56 56),(R Z6862 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3841,(R Z7747 u104 104),(R u91 Z548 91)⟩,⟨(R u91 Z1392 91),(R Z5025 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2226 44),(R (R Z6357 u18 18) u82 82),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2973 121),Z6999,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z708 74),Z4272,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1530,(R Z5402 u48 48),Z1530,Z1530⟩,⟨(R u57 Z2490 57),Z6554,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3198,Z7353,Z3198,Z3198⟩⟩,⟨⟨(R u91 Z973 91),(R Z4635 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1652,(R Z5792 u56 56),Z1652,Z1652⟩,⟨Z2676,(R Z6723 u104 104),Z2676,Z2676⟩,⟨Z3357,(R Z7465 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3691,(R Z7655 u111 111),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1229,(R (R Z4847 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u37 Z1961 37),Z6098,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2858,Z6923,Z2858,Z2858⟩⟩,⟨⟨(R u74 Z592 74),Z3880,(R Z7774 u104 104),(R u74 Z592 74)⟩,⟨(R u91 Z1424 91),Z5100,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2294 37),(R (R Z6385 u18 18) u82 82),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7023,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z749 u7 7),(R Z4344 u48 48),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1546,(R (R Z5466 u36 36) u48 48),Z1546,Z1546⟩,⟨(R Z2563 u18 18),Z6593,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3234,(R Z7376 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z1025,Z4708,Z1025,Z1025⟩,⟨Z1712,(R Z5851 u48 48),Z1712,Z1712⟩,⟨Z2693,Z6777,Z2693,Z2693⟩,⟨Z3456,(R (R Z7503 u18 18) u82 82),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3471,(R (R Z7509 u18 18) u82 82),(R u1 Z7 1)⟩,⟨(R Z1036 u82 82),Z4728,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1737 u38 38),(R Z5869 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2699,Z6787,Z2699,Z2699⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3727,(R (R Z7662 u104 104) u111 111),(R (R Z296 u69 69) u72 72)⟩,⟨Z1238,(R (R Z4853 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6246,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2892,Z6929,Z2892,Z2892⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z3976 u8 8) u72 72),Z7786,(R u74 Z605 74)⟩,⟨(R u91 Z1429 91),Z5125,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2320 101),(R (R Z6390 u18 18) u82 82),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3096,(R Z7030 u111 111),Z3096,Z3096⟩⟩,⟨⟨(R u71 Z758 71),Z4368,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1551,Z5473,Z1551,Z1551⟩,⟨Z2570,(R Z6606 u104 104),Z2570,Z2570⟩,⟨(R Z3258 u111 111),(R Z7388 u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,(R (R Z7527 u18 18) u82 82),(R u65 Z32 65)⟩,⟨(R u21 Z1097 21),(R (R Z4766 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1812,(R (R Z5975 u18 18) u82 82),Z1812,Z1812⟩,⟨Z2758,Z6819,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z443 65),Z3780,Z7693,(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z4879 u8 8) u56 56) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2112,Z6285,Z2112,Z2112⟩,⟨(R u121 Z2931 121),(R (R Z6949 u18 18) u82 82),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4032 u8 8) u72 72),(R Z7812 u104 104),(R Z666 u69 69)⟩,⟨(R Z1499 u85 85),(R Z5177 u48 48),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2366,Z6472,Z2366,Z2366⟩,⟨(R u121 Z3138 121),Z7306,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z806,(R Z4500 u56 56),Z806,Z806⟩,⟨(R u91 Z1591 91),(R Z5703 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2613,(R Z6626 u104 104),Z2613,Z2613⟩,⟨Z3300,Z7424,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3602,(R (R (R Z7545 u18 18) u82 82) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R (R Z4803 u8 8) u36 36) u72 72),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 Z1879 37),Z6026,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2800,Z6846,Z2800,Z2800⟩⟩,⟨⟨(R u74 Z508 74),Z3817,(R Z7733 u104 104),(R u74 Z508 74)⟩,⟨(R u91 Z1380 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2164 u108 108),(R Z6319 u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2947 57),Z6980,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z697 u10 10),Z4148,Z7851,(R Z697 u10 10)⟩,⟨Z1515,(R Z5363 u36 36),Z1515,Z1515⟩,⟨Z2401,Z6525,Z2401,Z2401⟩,⟨Z3180,(R Z7338 u111 111),Z3180,Z3180⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4568 u36 36),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1640,(R (R (R Z5770 u36 36) u48 48) u56 56),Z1640,Z1640⟩,⟨Z2647,Z6697,Z2647,Z2647⟩,⟨Z3317,Z7449,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z183,Z3647,Z7637,Z183⟩,⟨Z1202,(R (R (R Z4834 u8 8) u56 56) u72 72),Z1202,Z1202⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6068,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2837,Z6873,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z558 91),Z3860,Z7758,(R u91 Z558 91)⟩,⟨(R u27 Z1397 27),(R Z5047 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R u44 Z2246 44) u48 48),(R (R Z6366 u18 18) u82 82),(R (R u44 Z2246 44) u48 48),(R (R u44 Z2246 44) u48 48)⟩,⟨(R u121 Z2978 121),Z7005,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z713,Z4296,Z713,Z713⟩,⟨Z1535,(R Z5427 u56 56),Z1535,Z1535⟩,⟨(R u121 Z2525 121),Z6566,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3203,Z7360,Z3203,Z3203⟩⟩,⟨⟨Z985,(R Z4656 u48 48),Z985,Z985⟩,⟨Z1657,(R Z5812 u56 56),Z1657,Z1657⟩,⟨Z2681,Z6729,Z2681,Z2681⟩,⟨Z3376,Z7477,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3509,(R (R Z7513 u18 18) u82 82),(R u1 Z15 1)⟩,⟨Z1040,(R (R Z4740 u8 8) u72 72),Z1040,Z1040⟩,⟨Z1760,Z5890,Z1760,Z1760⟩,⟨(R u37 Z2712 37),Z6792,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u71 Z345 71),Z3745,(R Z7673 u111 111),(R u71 Z345 71)⟩,⟨Z1249,(R (R Z4858 u8 8) u72 72),Z1249,Z1249⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6256,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2900,Z6934,Z2900,Z2900⟩⟩,⟨⟨Z621,(R (R Z3988 u8 8) u72 72),Z7792,Z621⟩,⟨(R u21 Z1449 21),(R Z5134 u56 56),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2335,(R (R Z6396 u18 18) u82 82),Z2335,Z2335⟩,⟨(R Z3102 u108 108),Z7034,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z777,(R Z4408 u56 56),Z777,Z777⟩,⟨(R u27 Z1558 27),(R Z5491 u48 48),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2581,(R (R Z6612 u104 104) u111 111),Z2581,Z2581⟩,⟨(R Z3263 u111 111),Z7395,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,(R (R (R Z7531 u18 18) u82 82) u104 104),(R u1 Z36 1)⟩,⟨(R u21 Z1104 21),(R (R Z4786 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1817,Z5990,Z1817,Z1817⟩,⟨(R (R Z2776 u38 38) u56 56),Z6826,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z489 74),Z3787,(R Z7697 u104 104),(R u74 Z489 74)⟩,⟨(R (R Z1331 u10 10) u18 18),(R (R (R Z4886 u8 8) u48 48) u72 72),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2122,(R (R Z6293 u18 18) u82 82),Z2122,Z2122⟩,⟨(R u121 Z2935 121),(R (R (R Z6954 u18 18) u82 82) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z671,(R (R Z4044 u8 8) u72 72),(R Z7816 u104 104),Z671⟩,⟨Z1503,(R Z5189 u56 56),Z1503,Z1503⟩,⟨Z2371,Z6485,Z2371,Z2371⟩,⟨(R u121 Z3149 121),(R (R Z7311 u18 18) u82 82),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z813,(R Z4516 u36 36),Z813,Z813⟩,⟨(R u91 Z1598 91),(R Z5728 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2623,(R Z6655 u111 111),Z2623,Z2623⟩,⟨Z3305,Z7431,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3616,(R (R Z7555 u18 18) u82 82),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1148,(R (R Z4812 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u37 Z1885 37),Z6042,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2804,(R Z6851 u111 111),Z2804,Z2804⟩⟩,⟨⟨Z512,Z3823,Z7738,Z512⟩,⟨(R u91 Z1384 91),Z4958,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2175 44),(R Z6329 u111 111),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2951 57),Z6988,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z701,Z4212,Z701,Z701⟩,⟨Z1519,(R Z5377 u36 36),Z1519,Z1519⟩,⟨(R Z2407 u48 48),(R Z6538 u104 104),(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨Z3186,Z7343,Z3186,Z3186⟩⟩,⟨⟨(R u27 Z941 27),(R Z4584 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1644,(R Z5776 u36 36),Z1644,Z1644⟩,⟨Z2662,Z6712,Z2662,Z2662⟩,⟨Z3326,(R Z7453 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3663,Z7646,(R Z190 u72 72)⟩,⟨(R Z1222 u8 8),(R (R Z4838 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1939 101),Z6080,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2845,Z6881,Z2845,Z2845⟩⟩,⟨⟨(R u44 Z572 44),Z3866,(R Z7762 u111 111),(R u44 Z572 44)⟩,⟨(R u27 Z1401 27),Z5073,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2278 37),(R (R (R Z6371 u18 18) u82 82) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2982 121),(R Z7010 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z717,Z4312,Z717,Z717⟩,⟨Z1539,Z5441,Z1539,Z1539⟩,⟨Z2541,(R Z6572 u104 104),Z2541,Z2541⟩,⟨Z3207,(R Z7365 u111 111),Z3207,Z3207⟩⟩,⟨⟨Z1008,(R Z4672 u48 48),Z1008,Z1008⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5820 u48 48),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2686,Z6768,Z2686,Z2686⟩,⟨Z3432,Z7483,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R (R Z7518 u18 18) u82 82),(R u65 Z19 65)⟩,⟨(R u21 Z1049 21),(R (R Z4749 u8 8) u72 72),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨Z1765,Z5910,Z1765,Z1765⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z6797 u18 18) u82 82),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u72 72),Z3750,(R Z7678 u111 111),(R (R u71 (R Z349 u69 69) 71) u72 72)⟩,⟨(R Z1253 u72 72),(R (R (R Z4863 u8 8) u36 36) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u57 Z2067 57),Z6269,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2909 u104 104),Z6940,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4003 u8 8) u72 72),(R Z7804 u104 104),(R Z642 u5 5)⟩,⟨(R u21 Z1467 21),(R Z5149 u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R (R Z2351 u38 38) u48 48),Z6450,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨(R u57 Z3111 57),Z7295,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z789,(R Z4432 u36 36),Z789,Z789⟩,⟨(R u27 Z1565 27),(R Z5570 u48 48),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2590 u82 82),(R Z6617 u104 104),(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨Z3271,(R (R Z7402 u18 18) u82 82),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3572,(R (R Z7536 u18 18) u82 82),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1111,(R (R (R Z4792 u8 8) u48 48) u72 72),Z1111,Z1111⟩,⟨Z1860,(R Z5998 u104 104),Z1860,Z1860⟩,⟨Z2781,(R Z6834 u111 111),Z2781,Z2781⟩⟩,⟨⟨(R u74 Z496 74),Z3794,Z7703,(R u74 Z496 74)⟩,⟨(R u27 Z1362 27),(R (R Z4891 u8 8) u72 72),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2134,Z6301,Z2134,Z2134⟩,⟨(R u121 Z2939 121),(R (R Z6958 u18 18) u82 82),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z679,(R Z4084 u36 36),(R Z7835 u111 111),Z679⟩,⟨Z1507,(R Z5308 u56 56),Z1507,Z1507⟩,⟨Z2375,Z6496,Z2375,Z2375⟩,⟨Z3160,(R (R Z7316 u18 18) u82 82),Z3160,Z3160⟩⟩,⟨⟨Z822,Z4536,Z822,Z822⟩,⟨Z1621,(R Z5737 u48 48),Z1621,Z1621⟩,⟨Z2630,Z6664,Z2630,Z2630⟩,⟨Z3309,Z7438,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R (R (R Z7559 u18 18) u82 82) u111 111),(R u65 Z130 65)⟩,⟨(R Z1173 u7 7),(R (R Z4818 u8 8) u72 72),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u101 Z1891 101),(R (R Z6047 u18 18) u82 82),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2821,(R (R Z6858 u104 104) u111 111),Z2821,Z2821⟩⟩,⟨⟨(R u91 Z541 91),Z3835,(R (R Z7743 u104 104) u111 111),(R u91 Z541 91)⟩,⟨(R u91 Z1389 91),(R Z5008 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2219 u108 108) u111 111),(R (R Z6353 u18 18) u82 82),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨(R u57 Z2955 57),Z6995,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z705,Z4256,Z705,Z705⟩,⟨Z1527,(R (R Z5399 u48 48) u56 56),Z1527,Z1527⟩,⟨(R (R Z2485 u104 104) u111 111),Z6548,(R (R Z2485 u104 104) u111 111),(R (R Z2485 u104 104) u111 111)⟩,⟨Z3194,Z7349,Z3194,Z3194⟩⟩,⟨⟨(R u91 Z967 91),Z4612,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1649,(R (R Z5783 u36 36) u56 56),Z1649,Z1649⟩,⟨(R (R Z2673 u36 36) u56 56),Z6720,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3352,(R Z7462 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z247,Z3670,Z7650,Z247⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4844 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z1958,Z6090,Z1958,Z1958⟩,⟨Z2855,(R (R Z6918 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u44 Z584 44),Z3875,(R (R Z7771 u104 104) u111 111),(R u44 Z584 44)⟩,⟨(R u91 Z1421 91),Z5091,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2287 37),(R (R Z6380 u18 18) u82 82),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7014 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z727,Z4328,Z727,Z727⟩,⟨Z1543,(R Z5460 u56 56),Z1543,Z1543⟩,⟨Z2555,(R Z6584 u111 111),Z2555,Z2555⟩,⟨Z3211,(R Z7373 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z1013 u18 18),(R Z4696 u56 56),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5847 u48 48) u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2690,Z6773,Z2690,Z2690⟩,⟨Z3447,Z7488,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,(R (R Z7522 u18 18) u82 82),(R u65 Z25 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4757 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z1788 u36 36),Z5956,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 Z2738 101),(R (R Z6802 u18 18) u82 82),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z429 u10 10),Z3756,Z7685,(R Z429 u10 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z4869 u8 8) u48 48) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2096 121),(R Z6273 u111 111),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2918 57),Z6944,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z647,(R (R Z4016 u8 8) u72 72),(R (R Z7808 u104 104) u111 111),Z647⟩,⟨(R Z1494 u85 85),(R Z5165 u48 48),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2356,(R Z6461 u104 104),Z2356,Z2356⟩,⟨(R u57 Z3118 57),Z7301,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z4464,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R u91 Z1584 91),Z5606,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2594,(R Z6621 u104 104),Z2594,Z2594⟩,⟨(R (R Z3290 u48 48) u56 56),(R (R Z7407 u18 18) u82 82),(R (R Z3290 u48 48) u56 56),(R (R Z3290 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3579,(R (R (R (R Z7541 u18 18) u82 82) u104 104) u111 111),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1137,(R (R Z4799 u8 8) u72 72),Z1137,Z1137⟩,⟨(R Z1868 u108 108),Z6014,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2792,(R Z6840 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R u74 Z500 74),Z3811,Z7721,(R u74 Z500 74)⟩,⟨(R u27 Z1369 27),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2160,Z6310,Z2160,Z2160⟩,⟨(R u121 Z2943 121),(R Z6974 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z686,Z4112,(R Z7846 u111 111),Z686⟩,⟨Z1511,Z5322,Z1511,Z1511⟩,⟨Z2379,Z6510,Z2379,Z2379⟩,⟨Z3174,Z7333,Z3174,Z3174⟩⟩,⟨⟨(R Z827 u72 72),Z4552,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1629,(R Z5749 u56 56),Z1629,Z1629⟩,⟨Z2642,(R Z6673 u111 111),Z2642,Z2642⟩,⟨Z3313,Z7444,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3641,(R (R Z7564 u18 18) u82 82),(R (R Z166 u8 8) u36 36)⟩,⟨(R u71 Z1193 71),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u101 Z1896 101),Z6060,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2830 u56 56),(R Z6869 u111 111),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3843,(R Z7754 u111 111),(R u91 Z550 91)⟩,⟨(R u91 Z1393 91),(R Z5029 u48 48),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2227 44),(R (R Z6358 u18 18) u82 82),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2974 121),Z7000,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4276 u36 36),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1531,(R Z5404 u56 56),Z1531,Z1531⟩,⟨(R u57 Z2493 57),Z6556,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3199,(R Z7354 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u91 Z977 91),(R Z4636 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1653,(R Z5799 u48 48),Z1653,Z1653⟩,⟨Z2677,Z6725,Z2677,Z2677⟩,⟨Z3359,(R Z7466 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3692,Z7656,(R (R Z272 u5 5) u38 38)⟩,⟨Z1231,(R (R Z4848 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u37 Z1969 37),Z6233,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2886,(R Z6924 u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u74 Z593 74),Z3881,(R Z7775 u104 104),(R u74 Z593 74)⟩,⟨(R u91 Z1425 91),(R Z5111 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2296 37),(R (R Z6386 u18 18) u82 82),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7025,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z751,Z4348,Z751,Z751⟩,⟨Z1547,(R Z5467 u36 36),Z1547,Z1547⟩,⟨(R Z2564 u18 18),Z6596,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3239,(R Z7383 u111 111),Z3239,Z3239⟩⟩,⟨⟨Z1032,(R Z4712 u56 56),Z1032,Z1032⟩,⟨Z1732,(R Z5853 u56 56),Z1732,Z1732⟩,⟨Z2694,(R (R Z6779 u18 18) u82 82),Z2694,Z2694⟩,⟨Z3458,(R (R (R Z7504 u18 18) u82 82) u104 104),Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41232 ok41232)
