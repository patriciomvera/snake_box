import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s40582 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 7305658328797149446158) (lf 90117)) (node (lf 12013838499) (lf 918834388467810358) (lf 1153029269497610302) (lf 12013838499)) (node (lf 1441185969645944864) (lf 1135006070466052148) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 107598382910851810972958756) (lf 138001326563388) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1384581) (lf 3309873) (lf 8560172037099036901396) (lf 1384581)) (node (lf 11879669925) (lf 1135019265344110668) (lf 11879669925) (lf 11879669925)) (node (lf 15638012101) (lf 9298167919530025418806) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 1022408385615937568) (lf 614443) (lf 614443))) (node (node (lf 10805715085) (lf 3490139) (lf 7231979448788838760480) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 1135026961791287386) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192781) (lf 1008918473160163404) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731837160) (lf 855787289937690684) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1269787) (lf 119855827861509) (lf 828759093828583472) (lf 1269787)) (node (lf 1531963) (lf 1144016568389681198) (lf 1531963) (lf 1531963)) (node (lf 137453652033738) (lf 1035947767908483156) (lf 137453652033738) (lf 137453652033738)) (node (lf 17249001705) (lf 675616915288408076) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1597573) (lf 3195149) (lf 8560172033800502018062) (lf 1597573)) (node (lf 8412526037914533249156) (lf 918836583665713157) (lf 1153049061109858372) (lf 8412526037914533249156)) (node (lf 97926090784102505085681668) (lf 9298194940028278063156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 124803965763596) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9597722763) (lf 3440955) (lf 846759198686937110) (lf 9597722763)) (node (lf 846773498378748044) (lf 1135020364117164037) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1679437) (lf 8486421110491804434490) (lf 1679437) (lf 1679437)) (node (lf 9224444023323630321834) (lf 1022418281489170468) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161240211) (lf 3424615) (lf 7010510435711887654948) (lf 14161240211)) (node (lf 134702322458773) (lf 1035953267547095140) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698569923) (lf 9371927886321861476428) (lf 14698569923) (lf 14698569923)) (node (lf 111830139851395718072385586) (lf 140754334220348) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14698111115) (lf 8926167086) (lf 1153029268558086192) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 125351037141038) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1567320846489043020) (lf 1144046255204073556) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 1153056760913527000) (lf 8560027917512914272268) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 565253) (lf 3326229) (lf 6493974571253223391252) (lf 565253)) (node (lf 8486322021408760414342) (lf 1026922978682372154) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 56630151012419) (lf 8412634131997808754742) (lf 56630151012419) (lf 56630151012419)) (node (lf 57731273498697) (lf 1022420479438716948) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13758472331) (lf 3293509) (lf 1153022670011826202) (lf 13758472331)) (node (lf 91277957943850287122137102) (lf 125351037140999) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062962225558880396) (lf 8043744288718243676218) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2072813) (lf 1022421580158320678) (lf 2072813) (lf 2072813))) (node (node (lf 10256777027746147745798) (lf 3441009) (lf 7305793448880598712356) (lf 10256777027746147745798)) (node (lf 101717107957911) (lf 1144046255673950320) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 1080977167783460942) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056518695862450) (lf 1044959921408114758) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 103364428988556) (lf 819754097288069172) (lf 855785089639366712) (lf 103364428988556)) (node (lf 16980091061) (lf 1144037459110920238) (lf 16980091061) (lf 16980091061)) (node (lf 6510338129) (lf 8486511200076538052698) (lf 6510338129) (lf 6510338129)) (node (lf 8389566573) (lf 1153025967607234572) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 204805) (lf 3178789) (lf 792714903646765076) (lf 204805)) (node (lf 15637749927) (lf 963882476215304199) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489704943750) (lf 1144014369366638646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257833) (lf 1022420479572934678) (lf 15638257833) (lf 15638257833))) (node (node (lf 13892706443) (lf 3342673) (lf 7010555469509138186272) (lf 13892706443)) (node (lf 12550840499) (lf 1026938371845161046) (lf 12550840499) (lf 12550840499)) (node (lf 113813078204559) (lf 9298185936127558189114) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718439) (lf 96763667677232) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797333) (lf 3391869) (lf 8560118003799113007142) (lf 2214797333)) (node (lf 1515577) (lf 1144013269854748718) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 9371954909019137376334) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800663) (lf 140753059471464) (lf 8523800663) (lf 8523800663))) (node (node (lf 104464343285902) (lf 1008905281637974068) (lf 7969876248729490063420) (lf 104464343285902)) (node (lf 17114325179) (lf 9297996781644673400884) (lf 17114325179) (lf 17114325179)) (node (lf 140752589619360) (lf 9371972933313251541088) (lf 140752589619360) (lf 140752589619360)) (node (lf 1153061709118619886) (lf 8559955861018387841038) (lf 1153061709118619886) (lf 1153061709118619886))))) (node (node (node (node (lf 155655) (lf 3449251) (lf 6936768483318561112078) (lf 155655)) (node (lf 55528894275619) (lf 963870384875814966) (lf 140750239694910) (lf 55528894275619)) (node (lf 4765294659) (lf 9298122882434240004148) (lf 4765294659) (lf 4765294659)) (node (lf 134705812644037) (lf 1022399588180606988) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1646737) (lf 3522869) (lf 1153049057888632852) (lf 1646737)) (node (lf 11476967565) (lf 1144026464598868044) (lf 11476967565) (lf 11476967565)) (node (lf 5302231115) (lf 9298185933928534933558) (lf 5302231115) (lf 5302231115)) (node (lf 2056429) (lf 1022420480244023328) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 3244383) (lf 882793493264105504) (lf 1204243)) (node (lf 103916265447603) (lf 1144034160575987719) (lf 103916265447603) (lf 103916265447603)) (node (lf 62128917192721) (lf 1135019264605585484) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731804336) (lf 882808889312575548) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1270064576834265098) (lf 98964972404782) (lf 7010609521500759752752) (lf 1270064576834265098)) (node (lf 34638576050203) (lf 981896874993221678) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126020317460381850) (lf 1026943867054456916) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16577798329) (lf 6493974566855176880140) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1597575) (lf 3326221) (lf 140747018469390) (lf 1597575)) (node (lf 56628003266595) (lf 927843786880041018) (lf 972886377472131142) (lf 56628003266595)) (node (lf 112713432342723) (lf 9372080995515052818484) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805324288199) (lf 1022405085873045518) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11476787339) (lf 3309885) (lf 1153025968278323222) (lf 11476787339)) (node (lf 1062952877562298508) (lf 1144027563976278094) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 5167996997) (lf 927843783457488954) (lf 5167996997) (lf 5167996997)) (node (lf 7584194637) (lf 1022424878559035428) (lf 7584194637) (lf 7584194637))) (node (node (lf 46732801155093) (lf 3211625) (lf 6936768495413189017636) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 1135032459483644004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385285) (lf 9298167931624653324364) (lf 5973385285) (lf 5973385285)) (node (lf 2007251) (lf 140752723623998) (lf 2007251) (lf 2007251))) (node (node (lf 12684894363) (lf 119855827861550) (lf 96763332132912) (lf 12684894363)) (node (lf 1548349) (lf 981902372551442478) (lf 1548349) (lf 1548349)) (node (lf 53332690001999) (lf 9298140915524447191126) (lf 53332690001999) (lf 53332690001999)) (node (lf 1153056760108089528) (lf 792710505600253964) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 1613957) (lf 3277079) (lf 7969714097152671875092) (lf 1613957)) (node (lf 2751782949) (lf 1135009369000722437) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 9371864823832450269238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227529) (lf 81370504888340) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13758505101) (lf 3260743) (lf 84668704227354) (lf 13758505101)) (node (lf 7583703087) (lf 131948912214021) (lf 7583703087) (lf 7583703087)) (node (lf 1695823) (lf 9371909862027747311674) (lf 1695823) (lf 1695823)) (node (lf 8523751535) (lf 91266109538342) (lf 8523751535) (lf 8523751535))) (node (node (lf 12282175639) (lf 3359091) (lf 140748494864420) (lf 12282175639)) (node (lf 135802102669479) (lf 1144052852273938439) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 8265105228598277226574) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566517) (lf 124809065988176) (lf 8389566517) (lf 8389566517))) (node (node (lf 12819112091) (lf 918833288956182580) (lf 891813886658396216) (lf 12819112091)) (node (lf 4228341815) (lf 1135039055815114798) (lf 4228341815) (lf 4228341815)) (node (lf 53332689952801) (lf 8486529214475047567450) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445872513900345131196) (lf 1153029266142167052) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 598033) (lf 3309861) (lf 828743700665794580) (lf 598033)) (node (lf 12416589993) (lf 981896878013235276) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 8486466144289054965814) (lf 5973286983) (lf 5973286983)) (node (lf 15638241449) (lf 1022435872735952918) (lf 15638241449) (lf 15638241449))) (node (node (lf 2214731791) (lf 3359063) (lf 1153018272367902752) (lf 2214731791)) (node (lf 12282388643) (lf 1135024762902249558) (lf 12282388643) (lf 12282388643)) (node (lf 1071970524325265550) (lf 9372026955618059157562) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1974385) (lf 140752723509296) (lf 1974385) (lf 1974385))) (node (node (lf 5972959257) (lf 3506557) (lf 1153024869840420902) (lf 5972959257)) (node (lf 3825655833) (lf 981884780365135918) (lf 3825655833) (lf 3825655833)) (node (lf 12691792317210304249880) (lf 9298194954321929224270) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 7986667575) (lf 7305550241306580729868) (lf 7986667575) (lf 7986667575))) (node (node (lf 6509830161) (lf 1035926879268028468) (lf 891816086621175868) (lf 6509830161)) (node (lf 4228358193) (lf 7896125296833490157620) (lf 4228358193) (lf 4228358193)) (node (lf 811043) (lf 9298240000213807661152) (lf 811043) (lf 811043)) (node (lf 1148555360443678910) (lf 1153003977508569102) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 548875) (lf 3383707) (lf 1153022669206519822) (lf 548875)) (node (lf 88255274414891845003001860) (lf 1035927978779656246) (lf 1153049060707205182) (lf 88255274414891845003001860)) (node (lf 13624729795) (lf 8855419039062914973748) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229124) (lf 1022408384273760268) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7379454317793767374980) (lf 3522871) (lf 1153009475603660822) (lf 7379454317793767374980)) (node (lf 15906250917) (lf 963883579015348302) (lf 15906250917) (lf 15906250917)) (node (lf 13758980291) (lf 9372026953419035902006) (lf 13758980291) (lf 13758980291)) (node (lf 2056431) (lf 124805307826208) (lf 2056431) (lf 2056431))) (node (node (lf 10134659219) (lf 3490145) (lf 87967239110688) (lf 10134659219)) (node (lf 103915996995733) (lf 1035951068658057312) (lf 103915996995733) (lf 103915996995733)) (node (lf 101553901350691461164236816) (lf 8486466156383682871372) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958547) (lf 972880880249536572) (lf 958547) (lf 958547))) (node (node (lf 1532059) (lf 102263641554990) (lf 7969840213335401267248) (lf 1532059)) (node (lf 94905178124558541550665754) (lf 113255335444526) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6107603021) (lf 1144037459110920276) (lf 6107603021) (lf 6107603021)) (node (lf 17248985273) (lf 1153009474932572172) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1335443) (lf 3260687) (lf 140747018584078) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 963872583764852794) (lf 118753564754000) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 8412553067204515938358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805189808295) (lf 124804099866638) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7453250302387237781643) (lf 3440961) (lf 1153030366324899862) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 119852807913477) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388872717) (lf 9298086856935755857978) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177957) (lf 90168208523300) (lf 16175177957) (lf 16175177957))) (node (node (lf 10182981059645083369476) (lf 3359083) (lf 7231952429390097743908) (lf 10182981059645083369476)) (node (lf 34638441930775) (lf 1135033558861054054) (lf 34638441930775) (lf 34638441930775)) (node (lf 5704818709) (lf 9298185946023162839116) (lf 5704818709) (lf 5704818709)) (node (lf 2023635) (lf 1022435875822960708) (lf 2023635) (lf 2023635))) (node (node (lf 10805747853) (lf 126452763508782) (lf 1153040263674527792) (lf 10805747853)) (node (lf 8389107765) (lf 1008926169741606958) (lf 8389107765) (lf 8389107765)) (node (lf 69825364451415) (lf 9371954913417183887446) (lf 69825364451415) (lf 69825364451415)) (node (lf 1040507) (lf 8560117989505461846028) (lf 1040507) (lf 1040507)))) (node (node (node (lf 319495) (lf 3244315) (lf 6936714443421567451156) (lf 319495)) (node (lf 3825541157) (lf 1144016568860000314) (lf 3825541157) (lf 3825541157)) (node (lf 118211393151171) (lf 8855364996966898057270) (lf 118211393151171) (lf 118211393151171)) (node (lf 13282160193960214593576) (lf 1044916485665652756) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 43433863536651) (lf 3457357) (lf 1153049058291286042) (lf 43433863536651)) (node (lf 16174686377) (lf 138547391594580) (lf 16174686377) (lf 16174686377)) (node (lf 44535523106831) (lf 8855419042361449857082) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 140754334040102) (lf 7449927759) (lf 7449927759))) (node (node (lf 118209782145171) (lf 3506547) (lf 6936768496512700645414) (lf 118209782145171)) (node (lf 135802505322647) (lf 918833285130780718) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 8265123242996786741326) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072821) (lf 17181728848) (lf 2072821) (lf 2072821))) (node (node (lf 10403111055) (lf 98961684070405) (lf 140749837156408) (lf 10403111055)) (node (lf 8523341879) (lf 8412535051706494795828) (lf 8523341879) (lf 8523341879)) (node (lf 53332287299617) (lf 8855473103149164445786) (lf 53332287299617) (lf 53332287299617)) (node (lf 2089087) (lf 1044912086343876620) (lf 2089087) (lf 2089087)))) (node (node (node (lf 79791760605869320014184452) (lf 3260711) (lf 7969840197942238478356) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 1026932874152804428) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 8265123229802647207990) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 140754333909014) (lf 909421) (lf 909421))) (node (node (lf 3288473613) (lf 3178841) (lf 828750297735561248) (lf 3288473613)) (node (lf 6863008549520194945170) (lf 1008926172224684122) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523156041) (lf 8265069198701746569292) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577312605488510795824) (lf 1022421581366280248) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416393367) (lf 3408255) (lf 891803991993270310) (lf 12416393367)) (node (lf 101717107974313) (lf 1135007169977434158) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101272265) (lf 1008923970718318676) (lf 15101272265) (lf 15101272265)) (node (lf 2023639) (lf 6051198665889813790732) (lf 2023639) (lf 2023639))) (node (node (lf 1843361) (lf 1135006071070359604) (lf 140750105477180) (lf 1843361)) (node (lf 4228259873) (lf 9298077846437966217268) (lf 4228259873) (lf 4228259873)) (node (lf 1859747) (lf 9298194966416557129828) (lf 1859747) (lf 1859747)) (node (lf 17249067249) (lf 7231844330904412749838) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260681) (lf 1153025967741452302) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 1135007170581987382) (lf 107758448410692) (lf 125906229436579)) (node (lf 1613893) (lf 9298167918430513791028) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 882782501033508876) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5033271307) (lf 3309881) (lf 1153018271696814102) (lf 5033271307)) (node (lf 12684927117) (lf 1026933973798649934) (lf 12684927117) (lf 12684927117)) (node (lf 14698537163) (lf 7896125300132025040954) (lf 14698537163) (lf 14698537163)) (node (lf 1859755) (lf 140752723378208) (lf 1859755) (lf 1859755))) (node (node (lf 10403111059) (lf 3424613) (lf 1044923081460269088) (lf 10403111059)) (node (lf 101716973625493) (lf 1135030259721961479) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 8265123241897275113548) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 1044959920737026108) (lf 974931) (lf 974931))) (node (node (lf 14698373275) (lf 113258623778862) (lf 1153025970023153712) (lf 14698373275)) (node (lf 105016045559963) (lf 1080977167783411758) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389402709) (lf 1080990361923141716) (lf 8389402709) (lf 8389402709)) (node (lf 17248887001) (lf 7010501415318493364236) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1089541) (lf 3195157) (lf 675621313334919188) (lf 1089541)) (node (lf 127005875314855) (lf 981886982408585274) (lf 140753058463824) (lf 127005875314855)) (node (lf 1630279) (lf 918834385179476022) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 1022407285298987028) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1207006482449645572) (lf 3178821) (lf 140747555454998) (lf 1207006482449645572)) (node (lf 34637770743823) (lf 123154228576340) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827885064449117683724) (lf 1035930175722389562) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484325) (lf 140754334023716) (lf 16980484325) (lf 16980484325))) (node (node (lf 810731505810817156) (lf 3539307) (lf 7231979450987862016036) (lf 810731505810817156)) (node (lf 93696104730989123407855654) (lf 1135039055815114757) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775720983) (lf 9372026965513663807564) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056371) (lf 140754334285892) (lf 2056371) (lf 2056371))) (node (node (lf 846764701211852940) (lf 138547525812270) (lf 846777890384609336) (lf 846764701211852940)) (node (lf 1548475) (lf 1144034160575987758) (lf 1548475) (lf 1548475)) (node (lf 12913288357932669026382) (lf 9371981935014948159574) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 2089211) (lf 846753701128798220) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1368199) (lf 3244321) (lf 8560027921910960783380) (lf 1368199)) (node (lf 7046897705) (lf 112155823800325) (lf 7046897705) (lf 7046897705)) (node (lf 7896134315035445444742) (lf 1026920777310175286) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175145191) (lf 1022407285433204758) (lf 16175145191) (lf 16175145191))) (node (node (lf 9961593105863934074886) (lf 3178833) (lf 747685504442744864) (lf 9961593105863934074886)) (node (lf 3691421747) (lf 139646903238740) (lf 3691421747) (lf 3691421747)) (node (lf 52232104501263) (lf 8855446063959214129210) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449731119) (lf 846773495223779376) (lf 7449731119) (lf 7449731119))) (node (node (lf 1677910037) (lf 3449251) (lf 7010591501604692099110) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 981883680853491758) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 9371927887421373104206) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549813) (lf 140752723837016) (lf 16980549813) (lf 16980549813))) (node (node (lf 855771900466610318) (lf 963869285364187188) (lf 855787288662622268) (lf 855771900466610318)) (node (lf 69823216705583) (lf 837768492375031860) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101264032) (lf 9372081016405773746266) (lf 15101264032) (lf 15101264032)) (node (lf 14093884496544365527102) (lf 1153049057351761932) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1384583) (lf 3408175) (lf 8560145015501272629268) (lf 1384583)) (node (lf 1532075) (lf 1080976069681348684) (lf 1532075) (lf 1532075)) (node (lf 13490512069) (lf 9298140897932261146678) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 846761398985261082) (lf 909411) (lf 909411))) (node (node (lf 5436219409) (lf 3293529) (lf 7010609512704666730528) (lf 5436219409)) (node (lf 33538930286613) (lf 1035947767908483077) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843434569) (lf 9298086866831360507980) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192074417) (lf 124806918553656) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14563877013) (lf 3539327) (lf 972868785286086694) (lf 14563877013)) (node (lf 12416639129) (lf 963872580610506798) (lf 12416639129) (lf 12416639129)) (node (lf 6376087579) (lf 1135024762163740756) (lf 6376087579) (lf 6376087579)) (node (lf 17114783927) (lf 8559955859918876213260) (lf 17114783927) (lf 17114783927))) (node (node (lf 1335331) (lf 1144013270459334708) (lf 1153049060572987452) (lf 1335331)) (node (lf 3825606689) (lf 9298086853637220974644) (lf 3825606689) (lf 3825606689)) (node (lf 59930162274341) (lf 9372081021903331885156) (lf 59930162274341) (lf 59930162274341)) (node (lf 17249050849) (lf 7231862345302922264590) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 155653) (lf 3195139) (lf 747675608838094862) (lf 155653)) (node (lf 12013854883) (lf 927841587856785462) (lf 1153030369009254462) (lf 12013854883)) (node (lf 1441185969377509408) (lf 1144013269855010868) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 107598678058756990325784612) (lf 124807724097604) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1646725) (lf 3375413) (lf 1153029266679037972) (lf 1646725)) (node (lf 12685025451) (lf 1144026463994478597) (lf 12685025451) (lf 12685025451)) (node (lf 15638143177) (lf 9371954895824997842998) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133264657432618) (lf 1022413883174158368) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879456909) (lf 3539291) (lf 855771895499833376) (lf 11879456909)) (node (lf 93091568007182266614972436) (lf 1135026961925505114) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53331750395921) (lf 1026932871938080844) (lf 53331750395921) (lf 53331750395921)) (node (lf 9445818464107210014896) (lf 1022421581634715708) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1270046982567772170) (lf 131950455947269) (lf 828759094768107568) (lf 1270046982567772170)) (node (lf 34638710399003) (lf 927853678659469358) (lf 34638710399003) (lf 34638710399003)) (node (lf 137453652033690) (lf 1080983764853276756) (lf 137453652033690) (lf 137453652033690)) (node (lf 17249001689) (lf 1153003977374351372) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 1138823) (lf 3244301) (lf 1153029266276384782) (lf 1138823)) (node (lf 1368103) (lf 918836587491065914) (lf 108857960038470) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 9371981916323250487348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 1044959917515800588) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403029131) (lf 3473723) (lf 7969840199041750106134) (lf 10403029131)) (node (lf 1062952877965000868) (lf 1135020364721520718) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 44535388921925) (lf 8855355991966666555450) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 846766896543399972) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 3457383) (lf 7231871364596804927524) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 1035953267681312868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569875) (lf 8412724216084984234060) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 1022424880303865918) (lf 2023669) (lf 2023669))) (node (node (lf 14698373275) (lf 9060384814) (lf 891809488611885104) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 131948912214062) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690034775) (lf 1144052852273938516) (lf 53332690034775) (lf 53332690034775)) (node (lf 1153056760913526968) (lf 1153011673955860492) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1155205) (lf 3162391) (lf 6789122476433113088020) (lf 1155205)) (node (lf 1035927981128999046) (lf 1035930177802911802) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 56630687948871) (lf 8486421108292781178934) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498665) (lf 1022424877485293588) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13758472331) (lf 3342661) (lf 7010609509406131847194) (lf 13758472331)) (node (lf 91277957943849737030778894) (lf 126450682986501) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 129756131049612) (lf 8265105217603160948794) (lf 129756131049612) (lf 129756131049612)) (node (lf 1941709) (lf 1130507971215212582) (lf 1941709) (lf 1941709))) (node (node (lf 84023517546404981246148614) (lf 3457393) (lf 882795692287361060) (lf 84023517546404981246148614)) (node (lf 105015777091751) (lf 1144046255808168048) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038389123694614) (lf 1135020364117213262) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007157) (lf 140752723689542) (lf 2007157) (lf 2007157))) (node (node (lf 103364831641740) (lf 837768490630152197) (lf 1153025970560024632) (lf 103364831641740)) (node (lf 16980091061) (lf 1135032458745249838) (lf 16980091061) (lf 16980091061)) (node (lf 6510338081) (lf 8855446081551400173658) (lf 6510338081) (lf 6510338081)) (node (lf 14020088513050675347516) (lf 7305793435686459179020) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 335877) (lf 3195173) (lf 7969786154746709934100) (lf 335877)) (node (lf 11879653541) (lf 963882479503720524) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 8043744286519220420662) (lf 1646665) (lf 1646665)) (node (lf 16175145189) (lf 1022424877619511318) (lf 16175145189) (lf 16175145189))) (node (node (lf 927820697673220230) (lf 3375445) (lf 792721500716531744) (lf 927820697673220230)) (node (lf 12148170915) (lf 1080981567373705302) (lf 12148170915) (lf 12148170915)) (node (lf 131405532684431) (lf 9371972912422530613306) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 124806381568048) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825410069) (lf 3416479) (lf 1153022670817132582) (lf 3825410069)) (node (lf 3825655861) (lf 837769590141796398) (lf 3825655861) (lf 3825655861)) (node (lf 103971162662587912732344344) (lf 8486529207877977800782) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800631) (lf 5903597691702104670220) (lf 8523800631) (lf 8523800631))) (node (node (lf 104463940632718) (lf 1026919680013271092) (lf 1153029269363392572) (lf 104463940632718)) (node (lf 17114325175) (lf 9371783757939645825076) (lf 17114325175) (lf 17114325175)) (node (lf 827491) (lf 8855473106447699329120) (lf 827491) (lf 827491)) (node (lf 9445881521099734106302) (lf 1153002877996924942) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 548871) (lf 3482023) (lf 792711605111881742) (lf 548871)) (node (lf 55528894308389) (lf 981884783385329718) (lf 972881979425620030) (lf 55528894308389)) (node (lf 13356277955) (lf 9371909858729212428340) (lf 13356277955) (lf 13356277955)) (node (lf 134705812644005) (lf 1022401787203895308) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1384601) (lf 3408183) (lf 693636811356061718) (lf 1384601)) (node (lf 12684976269) (lf 113255335444485) (lf 12684976269) (lf 12684976269)) (node (lf 6107537483) (lf 9371972910223507357750) (lf 6107537483) (lf 6107537483)) (node (lf 1941707) (lf 1022424878290599968) (lf 1941707) (lf 1941707))) (node (node (lf 1543675923) (lf 3277151) (lf 1153029267484344352) (lf 1543675923)) (node (lf 101716973740197) (lf 1144034161180262490) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553310987325458780586000) (lf 1144026463994544204) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153054011597586608) (lf 891816086956720188) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10404369013426299748362) (lf 100064484048942) (lf 7231970450385677025328) (lf 10404369013426299748362)) (node (lf 32439015923739) (lf 1008918473160097838) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510305365) (lf 1035951066443415636) (lf 6510305365) (lf 6510305365)) (node (lf 16577667257) (lf 7231844329804901122060) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1204363) (lf 3162383) (lf 972855591146553358) (lf 1204363)) (node (lf 56628540203047) (lf 102260219002885) (lf 1044943972181196870) (lf 56628540203047)) (node (lf 125907840311491) (lf 7527109351664846848054) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288167) (lf 846754801915494414) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13624270987) (lf 3350935) (lf 882787995705966614) (lf 13624270987)) (node (lf 1062952877964951692) (lf 1144027564110495822) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 42336231399437) (lf 8043708259921224646714) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501029) (lf 1022425978070679588) (lf 8389501029) (lf 8389501029))) (node (node (lf 10182836929063844724740) (lf 3228009) (lf 7231916400593078714404) (lf 10182836929063844724740)) (node (lf 9002857884217955877012) (lf 1144039658604183652) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7852466261) (lf 9371954907919625748556) (lf 7852466261) (lf 7852466261)) (node (lf 2007219) (lf 140754334236734) (lf 2007219) (lf 2007219))) (node (node (lf 10403094669) (lf 123154228576302) (lf 1044931877553176624) (lf 10403094669)) (node (lf 4094124085) (lf 1080981565829988398) (lf 4094124085) (lf 4094124085)) (node (lf 69825498701911) (lf 9371927891819419615318) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153055660596461752) (lf 1153018271025725452) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 1105927) (lf 3326231) (lf 8560009907512451268628) (lf 1105927)) (node (lf 3288670247) (lf 1135009369605242938) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821735768226848774) (lf 8043708257722201391158) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454227497) (lf 124804502519828) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1679501) (lf 3293511) (lf 140747823775770) (lf 1679501)) (node (lf 7583703081) (lf 131950321729620) (lf 7583703081) (lf 7583703081)) (node (lf 52232238784587) (lf 8265123232001670463546) (lf 52232238784587) (lf 52232238784587)) (node (lf 7584211023) (lf 124805710479398) (lf 7584211023) (lf 7584211023))) (node (node (lf 14429659287) (lf 3391859) (lf 972867685774458916) (lf 14429659287)) (node (lf 135802102669463) (lf 1144052852877934716) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 8855401038958056620110) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564565) (lf 6644547664) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805764239) (lf 918833289090400308) (lf 101161378644024) (lf 10805764239)) (node (lf 4228341807) (lf 1144046255204073518) (lf 4228341807) (lf 4228341807)) (node (lf 6510288977) (lf 8855464095949909688410) (lf 6510288977) (lf 6510288977)) (node (lf 1153060609606975676) (lf 891789697402585100) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 335897) (lf 3162407) (lf 7010609506107596963860) (lf 335897)) (node (lf 15637815465) (lf 1008918475643289676) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 8855401025763917086774) (lf 7047028807) (lf 7047028807)) (node (lf 16175145161) (lf 124804636852246) (lf 16175145161) (lf 16175145161))) (node (node (lf 3288473615) (lf 3424599) (lf 6936804522011184791584) (lf 3288473615)) (node (lf 12282388627) (lf 1144031962022789206) (lf 12282388627) (lf 12282388627)) (node (lf 130855776895118) (lf 9372080998813587701818) (lf 130855776895118) (lf 130855776895118)) (node (lf 62129454063665) (lf 140754334122032) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5973155865) (lf 3539325) (lf 7231979452087373643814) (lf 5973155865)) (node (lf 3825639465) (lf 1008906378532012078) (lf 3825639465) (lf 3825639465)) (node (lf 15101272279) (lf 9298239990318203011150) (lf 15101272279) (lf 15101272279)) (node (lf 13798732086115580952630) (lf 639588118269378572) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1297089471455625232) (lf 1035926879402246196) (lf 1153030368875036732) (lf 1297089471455625232)) (node (lf 4228358177) (lf 8043699249423435006004) (lf 4228358177) (lf 4228358177)) (node (lf 1876195) (lf 9372026976508780085344) (lf 1876195) (lf 1876195)) (node (lf 17249067261) (lf 1153006176531857422) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 286739) (lf 3178761) (lf 7010609502809062080526) (lf 286739)) (node (lf 11342749859) (lf 1035927978913873974) (lf 891820483728162884) (lf 11342749859)) (node (lf 14161600707) (lf 9298140896832749518900) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 846753702403866636) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1138699) (lf 3178809) (lf 7305658333195195957270) (lf 1138699)) (node (lf 12685025421) (lf 981897977524863054) (lf 12685025421) (lf 12685025421)) (node (lf 14698520779) (lf 9372080996614564446262) (lf 14698520779) (lf 14698520779)) (node (lf 1958091) (lf 1022435873407041568) (lf 1958091) (lf 1958091))) (node (node (lf 10403094675) (lf 3514795) (lf 1044923081460154400) (lf 10403094675)) (node (lf 99517816152213) (lf 1080987064931844192) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 8855401037858544992332) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 1022435875286089788) (lf 958515) (lf 958515))) (node (node (lf 1794203) (lf 112159112134702) (lf 846773493277622320) (lf 1794203)) (node (lf 94905178124558541550600218) (lf 963883575726948398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389353557) (lf 1080989262411497556) (lf 8389353557) (lf 8389353557)) (node (lf 16443580633) (lf 6125057699778824273932) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1597587) (lf 3293455) (lf 1153049057485979662) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 963872583899070522) (lf 140751984590928) (lf 88859811120685952352403462)) (node (lf 1026930679425286276) (lf 9297996782744185028662) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394310) (lf 140752723230734) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1155085) (lf 3473729) (lf 82469680971798) (lf 1155085)) (node (lf 26941189316623) (lf 119855693643860) (lf 26941189316623) (lf 26941189316623)) (node (lf 7315529805) (lf 981886979388637242) (lf 7315529805) (lf 7315529805)) (node (lf 16980517101) (lf 1022435873675477028) (lf 16980517101) (lf 16980517101))) (node (node (lf 10182981059645284720644) (lf 3391851) (lf 8560118002699601379364) (lf 10182981059645284720644)) (node (lf 31339772698647) (lf 1135033558995271782) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974708232082422267924) (lf 9371972922318135263308) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023603) (lf 124807723860036) (lf 2023603) (lf 2023603))) (node (node (lf 12684894357) (lf 131950321729582) (lf 140749300285488) (lf 12684894357)) (node (lf 1423205656064114740) (lf 1035947767908483118) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 69825364451407) (lf 8855464093750886432854) (lf 69825364451407) (lf 69825364451407)) (node (lf 1007707) (lf 1153022669072302092) (lf 1007707) (lf 1007707)))) (node (node (node (lf 581639) (lf 3277083) (lf 7010501419716539875348) (lf 581639)) (node (lf 7046766629) (lf 1144016568994218042) (lf 7046766629) (lf 7046766629)) (node (lf 127007486173379) (lf 9298086854736732602422) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789404901) (lf 140752723279892) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9961448974183116652550) (lf 3440975) (lf 7010501426313609642016) (lf 9961448974183116652550)) (node (lf 16174686353) (lf 138546787287047) (lf 16174686353) (lf 16174686353)) (node (lf 61029271347279) (lf 9298140900131284402234) (lf 61029271347279) (lf 61029271347279)) (node (lf 7449927727) (lf 1022418282294476848) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429905047) (lf 3539315) (lf 792724800190939174) (lf 14429905047)) (node (lf 135801968320663) (lf 927840484519739438) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108004270019068102) (lf 8486484171881704013902) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2007269) (lf 17181925456) (lf 2007269) (lf 2007269))) (node (node (lf 12819062935) (lf 98964972666932) (lf 1153049060304551992) (lf 12819062935)) (node (lf 8523341871) (lf 9297978767246163886132) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738332016672) (lf 9298194960918998990938) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 14093884496544902529118) (lf 140746884251660) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1106053) (lf 3309863) (lf 8560136008302017871892) (lf 1106053)) (node (lf 3959808043) (lf 1035940071326973957) (lf 3959808043) (lf 3959808043)) (node (lf 5973352521) (lf 8412697182392592056374) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 1022405086678351898) (lf 893027) (lf 893027))) (node (node (lf 5435957261) (lf 3211609) (lf 828750298675085344) (lf 5435957261)) (node (lf 1482805) (lf 1008926169741606919) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 8412643151291691417676) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488242360368) (lf 1022424879901212728) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14563877015) (lf 3441023) (lf 1153030367398641702) (lf 14563877015)) (node (lf 101717107974297) (lf 1144014369366392878) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272217) (lf 1026938369496236116) (lf 15101272217) (lf 15101272217)) (node (lf 2023607) (lf 6493920523659648335884) (lf 2023607) (lf 2023607))) (node (node (lf 15100813465) (lf 1135006070465789959) (lf 972880879913992252) (lf 15100813465)) (node (lf 4094107697) (lf 9371864822732938641460) (lf 4094107697) (lf 4094107697)) (node (lf 1876069) (lf 9371981942711529554020) (lf 1876069) (lf 1876069)) (node (lf 17249067233) (lf 720654011073822734) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 7305793436785970806798) (lf 1138821)) (node (lf 12148088997) (lf 1135007170716205110) (lf 1044942872669454404) (lf 12148088997)) (node (lf 55531042021443) (lf 9371954894725486215220) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 1022425976460066828) (lf 1892455) (lf 1892455))) (node (node (lf 1812062219) (lf 3326265) (lf 828744800177422358) (lf 1812062219)) (node (lf 15906349221) (lf 1035941173053407310) (lf 15906349221) (lf 15906349221)) (node (lf 13893197963) (lf 8043699252721969889338) (lf 13893197963) (lf 13893197963)) (node (lf 2056395) (lf 140754333990944) (lf 2056395) (lf 2056395))) (node (node (lf 12013723795) (lf 3457381) (lf 140748226543648) (lf 12013723795)) (node (lf 134702591025317) (lf 1135030260460388448) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698602707) (lf 8412697194487219961932) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 140750105632828) (lf 974899) (lf 974899))) (node (node (lf 12550627475) (lf 113254932529159) (lf 7305793455477668479024) (lf 12550627475)) (node (lf 103916399648923) (lf 1135020364117164078) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389402701) (lf 1135033558256894036) (lf 8389402701) (lf 8389402701)) (node (lf 17248886969) (lf 7231862344203410636812) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 106501) (lf 3227925) (lf 7969669061156398088212) (lf 106501)) (node (lf 127005875298467) (lf 1008908580038639674) (lf 1044953867785846872) (lf 127005875298467)) (node (lf 47834058006599) (lf 7896125297933001785398) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870067985174806694) (lf 1022413882368851988) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1207006482650996740) (lf 3195205) (lf 6936768489915630878746) (lf 1207006482650996740)) (node (lf 34637770711055) (lf 123154362794068) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713566560397) (lf 1080966172667183162) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 1022418281623388198) (lf 15906676941) (lf 15906676941))) (node (node (lf 1237015) (lf 3285391) (lf 855774094523088932) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 1135039056419192944) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 9372081008709192351820) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 124807857963078) (lf 1859795) (lf 1859795))) (node (node (lf 87971266199692) (lf 139646903238702) (lf 846777891324133432) (lf 87971266199692)) (node (lf 16980091067) (lf 1035951066443415598) (lf 16980091067) (lf 16980091067)) (node (lf 12913288357932668993614) (lf 9298239994716249522262) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 2056411) (lf 1153024868095590412) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1630343) (lf 3277089) (lf 1153011674492731412) (lf 1630343)) (node (lf 11342766245) (lf 112159112200268) (lf 11342766245) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 1035927976699134006) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404873) (lf 1022408384944848918) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961593105863866925062) (lf 3211601) (lf 1153012774809681952) (lf 9961593105863866925062)) (node (lf 3959857203) (lf 139647037456468) (lf 3959857203) (lf 3959857203)) (node (lf 100949364644900102929465414) (lf 9298167921729048674362) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194343) (lf 1130506872374657072) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214797335) (lf 3187075) (lf 7231952430489609371686) (lf 2214797335)) (node (lf 9076626847213796245654) (lf 1026919677798285358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108004270018969750) (lf 8412724217184495861838) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16443547829) (lf 140754334449752) (lf 16443547829) (lf 16443547829))) (node (node (lf 87971266216078) (lf 981883680853491717) (lf 7969849227131725791292) (lf 87971266216078)) (node (lf 69823216672815) (lf 8043618184630142189620) (lf 69823216672815) (lf 69823216672815)) (node (lf 140752589619360) (lf 8486529217773582450784) (lf 140752589619360) (lf 140752589619360)) (node (lf 115457101795695841518534718) (lf 6051198666989325418510) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1646727) (lf 3440943) (lf 1153025968144105492) (lf 1646727)) (node (lf 1400971) (lf 1135019264605519877) (lf 1400971) (lf 1400971)) (node (lf 14564270279) (lf 9371927874227233570870) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 1022424877887946778) (lf 909387) (lf 909387))) (node (node (lf 9731956877) (lf 3342681) (lf 7969840204539308245024) (lf 9731956877)) (node (lf 31339638464533) (lf 1080983766262743130) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192783) (lf 9371873843126332932172) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419363505) (lf 1044959920468590648) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12416458905) (lf 98965106622469) (lf 140748629196838) (lf 12416458905)) (node (lf 12416622761) (lf 981886979388424238) (lf 12416622761) (lf 12416622761)) (node (lf 6107586587) (lf 1144031961552699476) (lf 6107586587) (lf 6107586587)) (node (lf 16577781975) (lf 1153002877862707212) (lf 16577781975) (lf 16577781975))) (node (node (lf 2617548835) (lf 837769595174993974) (lf 882809985938522174) (lf 2617548835)) (node (lf 11806195463340117327904) (lf 981883680853753908) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 64328208785445) (lf 9298240003512342544486) (lf 64328208785445) (lf 64328208785445)) (node (lf 17248952545) (lf 738668409583337486) (lf 17248952545) (lf 17248952545)))))) (node (node (node (node (node (lf 548869) (lf 3227907) (lf 747675609777618958) (lf 548869)) (node (lf 8338730055520019054755) (lf 100061195714565) (lf 972881979022901310) (lf 8338730055520019054755)) (node (lf 1441184869865881632) (lf 8043744285419708792884) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 107598678076771388835266596) (lf 1022395190134030348) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1253521) (lf 3424565) (lf 140747421122580) (lf 1253521)) (node (lf 11879669901) (lf 1144026464464650316) (lf 11879669901) (lf 11879669901)) (node (lf 1044953874296258756) (lf 8486529194683838267446) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1958125) (lf 1022418281220735008) (lf 1958125) (lf 1958125))) (node (node (lf 11879587985) (lf 3342685) (lf 855771896439357472) (lf 11879587985)) (node (lf 93091568025196665124454420) (lf 1144034160575987717) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62127843418129) (lf 1035940071327039564) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367919587504) (lf 882808887701962812) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1270064574753816586) (lf 138547525812229) (lf 8560118009296671146032) (lf 1270064574753816586)) (node (lf 33539064487963) (lf 112155823800366) (lf 33539064487963) (lf 33539064487963)) (node (lf 137453651968154) (lf 1135026961187029076) (lf 137453651968154) (lf 137453651968154)) (node (lf 17249001657) (lf 693631313797922828) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1204359) (lf 3260685) (lf 1153030365788028942) (lf 1204359)) (node (lf 56628003282983) (lf 918836587625283642) (lf 1044943972181082182) (lf 56628003282983)) (node (lf 97926681115941660810297348) (lf 9298239976024551850036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563297027211302) (lf 140752723214348) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624254603) (lf 3506491) (lf 846759199626461206) (lf 13624254603)) (node (lf 1062946280492531852) (lf 1135020364117164039) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 5436448843) (lf 9298077849736501100602) (lf 5436448843) (lf 5436448843)) (node (lf 7584194661) (lf 1022420480512458788) (lf 7584194661) (lf 7584194661))) (node (node (lf 1220629) (lf 3539303) (lf 747687703466000420) (lf 1220629)) (node (lf 9002857885867424759972) (lf 1135032458745249797) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 981902380672499858) (lf 8486511192379956658252) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056437) (lf 104460249071678) (lf 2056437) (lf 2056437))) (node (node (lf 10805797013) (lf 117656670355502) (lf 1153030368069730352) (lf 10805797013)) (node (lf 9224218816401005428890) (lf 138546787287086) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034767) (lf 8265123247394833252438) (lf 53332690034767) (lf 53332690034767)) (node (lf 1153056760913395896) (lf 6936768482219049484300) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 1220741) (lf 3211543) (lf 7231844334202947633172) (lf 1220741)) (node (lf 1035927981061849222) (lf 1080966174076698682) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98530627489893313900199942) (lf 8855355989767643299894) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 882786899080019988) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1187981) (lf 3162439) (lf 1153024869035114522) (lf 1187981)) (node (lf 1450033) (lf 126452763508820) (lf 1450033) (lf 1450033)) (node (lf 1062962225558880396) (lf 8855401027962940342330) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 1022424878693253158) (lf 1957999) (lf 1957999))) (node (node (lf 10256777044238889312262) (lf 3482023) (lf 8560172045895129923620) (lf 10256777044238889312262)) (node (lf 105015777091735) (lf 1144052852273938437) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748167) (lf 1144027563506171982) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566565) (lf 140754334302278) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805797015) (lf 837768495663366196) (lf 882806687403638840) (lf 10805797015)) (node (lf 2072765) (lf 1144039658134208558) (lf 2072765) (lf 2072765)) (node (lf 53332690018385) (lf 9298167939321234718810) (lf 53332690018385) (lf 53332690018385)) (node (lf 141304224719037) (lf 882782498147827724) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 204817) (lf 3227941) (lf 792714904586289172) (lf 204817)) (node (lf 12416524453) (lf 981896874993221637) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 8265105215404137693238) (lf 4899528773) (lf 4899528773)) (node (lf 132506789388489) (lf 1022425977131155478) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1187857) (lf 3424597) (lf 792721501656055840) (lf 1187857)) (node (lf 12148170899) (lf 1135024762163740677) (lf 12148170899) (lf 12148170899)) (node (lf 130855776895174) (lf 9298194943326812946490) (lf 130855776895174) (lf 130855776895174)) (node (lf 17114718415) (lf 1022435874480783408) (lf 17114718415) (lf 17114718415))) (node (node (lf 5972893717) (lf 3441021) (lf 7010609516003201613862) (lf 5972893717)) (node (lf 31339772813353) (lf 918834384642424878) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691760790363645214744) (lf 8855464089352839921742) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7986798679) (lf 6051171644292049518604) (lf 7986798679) (lf 7986798679))) (node (node (lf 1318945) (lf 1026919677798285319) (lf 891816085681651772) (lf 1318945)) (node (lf 139650796044470) (lf 7600977391653600460852) (lf 139650796044470) (lf 139650796044470)) (node (lf 843875) (lf 9298194964217533874272) (lf 843875) (lf 843875)) (node (lf 1153061709118619838) (lf 6936651389728249266190) (lf 1153061709118619838) (lf 1153061709118619838))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 1153018271159943182) (lf 155659)) (node (lf 10773132748219717271556) (lf 1008906381149601846) (lf 1153040264614051902) (lf 10773132748219717271556)) (node (lf 13624713411) (lf 8265123228703135580212) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 1022405085738827788) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1646745) (lf 3424567) (lf 6789122477532624715798) (lf 1646745)) (node (lf 12685025445) (lf 113258623828046) (lf 12685025445) (lf 12685025445)) (node (lf 6107553867) (lf 9371981917422762115126) (lf 6107553867) (lf 6107553867)) (node (lf 1941675) (lf 882793496149786656) (lf 1941675) (lf 1941675))) (node (node (lf 1812111379) (lf 3318163) (lf 891800692518862880) (lf 1812111379)) (node (lf 101716973740181) (lf 1026943869269082208) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901283135817486237712) (lf 8265105227498765598796) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974965) (lf 103360737443900) (lf 974965) (lf 974965))) (node (node (lf 1269907) (lf 100064618266670) (lf 7305757426680649449520) (lf 1269907)) (node (lf 94902964506261946789871642) (lf 1135019264605519918) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510305357) (lf 1080987063388209236) (lf 6510305357) (lf 6510305357)) (node (lf 17248985321) (lf 720652911562194956) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1335435) (lf 3211535) (lf 1153040261392826382) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 102263507550266) (lf 140750776680518) (lf 88858040197222780681601030)) (node (lf 125907840344261) (lf 7896044233139708969014) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 1022424877082640398) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476885643) (lf 3375425) (lf 891795194960723990) (lf 11476885643)) (node (lf 26941189349415) (lf 117653516222469) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436448837) (lf 8265069188806141919290) (lf 5436448837) (lf 5436448837)) (node (lf 7315693645) (lf 90166597910564) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182981044251920580612) (lf 3309929) (lf 792723699739787300) (lf 10182981044251920580612)) (node (lf 9002857885867424645268) (lf 1144039658738401380) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385237) (lf 8486529206778466173004) (lf 5973385237) (lf 5973385237)) (node (lf 2056439) (lf 1022425980218163268) (lf 2056439) (lf 2056439))) (node (node (lf 12684845205) (lf 123154362794030) (lf 140749300170800) (lf 12684845205)) (node (lf 8389107771) (lf 1135024762163740718) (lf 8389107771) (lf 8389107771)) (node (lf 69825498701903) (lf 8855446079352376918102) (lf 69825498701903) (lf 69825498701903)) (node (lf 2056315) (lf 7231952416195958210572) (lf 2056315) (lf 2056315)))) (node (node (node (lf 122887) (lf 3162395) (lf 1153009475469443092) (lf 122887)) (node (lf 3825541159) (lf 1135009369000722439) (lf 3825541159) (lf 3825541159)) (node (lf 127007486189767) (lf 8265069186607118663734) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282128667113555558440) (lf 1022435872601735188) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1171471) (lf 3342663) (lf 972862188216320026) (lf 1171471)) (node (lf 7583703057) (lf 131950455947348) (lf 7583703057) (lf 7583703057)) (node (lf 44535523139599) (lf 8412697184591615311930) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584210991) (lf 1044959919260631078) (lf 7584210991) (lf 7584210991))) (node (node (lf 12282159251) (lf 3424627) (lf 8560262117887677497380) (lf 12282159251)) (node (lf 100617327796375) (lf 819754091852234798) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 9298122896727891165262) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852564533) (lf 15234482256) (lf 7852564533) (lf 7852564533))) (node (node (lf 12819112087) (lf 927840488210939956) (lf 1044936275599687736) (lf 12819112087)) (node (lf 8523341883) (lf 1144052852273938478) (lf 8523341883) (lf 8523341883)) (node (lf 6510288929) (lf 9298185953719744233562) (lf 6510288929) (lf 6510288929)) (node (lf 1153060609606910140) (lf 1153030365653811212) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 598041) (lf 3211559) (lf 7231970434992514236436) (lf 598041)) (node (lf 15637881001) (lf 1008918475777507404) (lf 15637881001) (lf 15637881001)) (node (lf 5436416069) (lf 9298122883533751631926) (lf 5436416069) (lf 5436416069)) (node (lf 16175145129) (lf 1044959918186889238) (lf 16175145129) (lf 16175145129))) (node (node (lf 5435957263) (lf 3473751) (lf 7010591498306157215776) (lf 5435957263)) (node (lf 12550824099) (lf 1144031962157006934) (lf 12550824099) (lf 12550824099)) (node (lf 130855776862350) (lf 927853679062138956) (lf 130855776862350) (lf 130855776862350)) (node (lf 13577312605488510992464) (lf 846777891659677752) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268893333) (lf 3359103) (lf 1153025969352065062) (lf 10268893333)) (node (lf 3825639449) (lf 1026920777309929518) (lf 3825639449) (lf 3825639449)) (node (lf 14564384969) (lf 9372081009808703979598) (lf 14564384969) (lf 14564384969)) (node (lf 2089207) (lf 639588119208902668) (lf 2089207) (lf 2089207))) (node (node (lf 1319065) (lf 1080962875541815348) (lf 972880879511273532) (lf 1319065)) (node (lf 4228325425) (lf 8265060178308352278580) (lf 4228325425) (lf 4228325425)) (node (lf 1892579) (lf 9372081019704308629600) (lf 1892579) (lf 1892579)) (node (lf 141304359002353) (lf 6051252710184853962766) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 548883) (lf 3211529) (lf 846754800640425998) (lf 548883)) (node (lf 12148056227) (lf 1080963975053443126) (lf 891820484667686980) (lf 12148056227)) (node (lf 14161633475) (lf 9371927873127721943092) (lf 14161633475) (lf 14161633475)) (node (lf 8707908163813707907236) (lf 1022421578413490188) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1006739467) (lf 3211577) (lf 6936768487716607623190) (lf 1006739467)) (node (lf 15906349233) (lf 1008919575154917454) (lf 15906349233) (lf 15906349233)) (node (lf 13758980235) (lf 7600977394952135344186) (lf 13758980235) (lf 13758980235)) (node (lf 1958059) (lf 124805307940896) (lf 1958059) (lf 1958059))) (node (node (lf 12013707411) (lf 3375461) (lf 140748226428960) (lf 12013707411)) (node (lf 103916265447589) (lf 1135030259721961477) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 9298122895628379537484) (lf 5839167571) (lf 5839167571)) (node (lf 1007735) (lf 103360737558588) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 112159246352430) (lf 8560136023695180660784) (lf 12550627475)) (node (lf 94905178124557991190806554) (lf 981897974504865838) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389353549) (lf 1135032458745249876) (lf 8389353549) (lf 8389353549)) (node (lf 16443580601) (lf 6493992581253686394892) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1597603) (lf 3326223) (lf 5903633724897170210836) (lf 1597603)) (node (lf 100616656707747) (lf 981886979388424197) (lf 127550328914000) (lf 100616656707747)) (node (lf 1026932878448541828) (lf 9371783759039157452854) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266394278) (lf 140754333843470) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1206973497100812292) (lf 3522881) (lf 140747555340310) (lf 1206973497100812292)) (node (lf 61026184060967) (lf 119855827861588) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436448781) (lf 1008908577555513402) (lf 5436448781) (lf 5436448781)) (node (lf 16175177933) (lf 1044959919126413348) (lf 16175177933) (lf 16175177933))) (node (node (lf 12147925139) (lf 3457387) (lf 1153022670682914852) (lf 12147925139)) (node (lf 65424767508519) (lf 1144040758115811430) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 9298194953222417596492) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 1044959921273897028) (lf 2056419) (lf 2056419))) (node (node (lf 12684894349) (lf 138546786975749) (lf 1153049059767681072) (lf 12684894349)) (node (lf 12685107381) (lf 1080983764853276718) (lf 12685107381) (lf 12685107381)) (node (lf 69825364418639) (lf 8855473100950141190230) (lf 69825364418639) (lf 69825364418639)) (node (lf 1007675) (lf 7010609501709550452748) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1171591) (lf 3178785) (lf 7231862348601457147924) (lf 1171591)) (node (lf 3825606697) (lf 927853682350473292) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 981884780365381686) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638257893) (lf 140754333892628) (lf 15638257893) (lf 15638257893))) (node (node (lf 9961593089371192508422) (lf 3457359) (lf 7231862355198526914592) (lf 9961593089371192508422)) (node (lf 131953274978448) (lf 138547525812308) (lf 131953274978448) (lf 131953274978448)) (node (lf 52232238784527) (lf 9371927876426256826426) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735119) (lf 846773493613166640) (lf 8523735119) (lf 8523735119))) (node (node (lf 7896026202252887867526) (lf 3252619) (lf 8560081975002093977638) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 98961684070446) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 972895731106496662) (lf 8855419053356566134862) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2007221) (lf 124809066037336) (lf 2007221) (lf 2007221))) (node (node (lf 12819062927) (lf 98961684070407) (lf 7231979464182001549372) (lf 12819062927)) (node (lf 34638576148527) (lf 9371765743541136310324) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345441441) (lf 9298239996915272777818) (lf 141302345441441) (lf 141302345441441)) (node (lf 14093884496544902529086) (lf 8560262104693537964044) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1187975) (lf 3326247) (lf 1153024868632461332) (lf 1187975)) (node (lf 3154468875) (lf 1035940073541779532) (lf 3154468875) (lf 3154468875)) (node (lf 7047094345) (lf 8486484158687564480566) (lf 7047094345) (lf 7047094345)) (node (lf 1007725) (lf 1022413882771505178) (lf 1007725) (lf 1007725))) (node (node (lf 3288604689) (lf 3227993) (lf 8560118000500578123808) (lf 3288604689)) (node (lf 29140480991253) (lf 1008926172358901850) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843434573) (lf 8486430127586663841868) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312604388730732592) (lf 101161714188344) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805780629) (lf 3473791) (lf 91265773994022) (lf 10805780629)) (node (lf 12416639157) (lf 918836583665713198) (lf 12416639157) (lf 12416639157)) (node (lf 1008925627905540248) (lf 1035945568885194836) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783975) (lf 7231790286609372577804) (lf 17114783975) (lf 17114783975))) (node (node (lf 15100813465) (lf 1135006071204577332) (lf 1153040264479834172) (lf 15100813465)) (node (lf 4094107681) (lf 8043708256622689763380) (lf 4094107681) (lf 4094107681)) (node (lf 59930430971941) (lf 9298240002412830916708) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304358904033) (lf 8560009904213916385294) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 882783597659455502) (lf 1204357)) (node (lf 15369314469) (lf 1144014369836744758) (lf 140750642348100) (lf 15369314469)) (node (lf 55531042054213) (lf 9298185932829023305780) (lf 55531042054213) (lf 55531042054213)) (node (lf 65427989127207) (lf 124803965648908) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 2885804043) (lf 3359035) (lf 7010609507207108591638) (lf 2885804043)) (node (lf 15906152589) (lf 1080977169192976462) (lf 15906152589) (lf 15906152589)) (node (lf 14698504387) (lf 8265060181606887161914) (lf 14698504387) (lf 14698504387)) (node (lf 2056363) (lf 1022408385884373028) (lf 2056363) (lf 2056363))) (node (node (lf 14161207443) (lf 3359079) (lf 1153049058693939232) (lf 14161207443)) (node (lf 134702591025301) (lf 1144037459580928096) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134467) (lf 8855419052257054507084) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 140752723607612) (lf 811059) (lf 811059))) (node (node (lf 14698111123) (lf 113258757996590) (lf 882802289357127728) (lf 14698111123)) (node (lf 105015911276699) (lf 119852807913518) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389304397) (lf 1144040757645852756) (lf 8389304397) (lf 8389304397)) (node (lf 17248755897) (lf 7305649320498383061004) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 172037) (lf 3277077) (lf 1153003977911222292) (lf 172037)) (node (lf 819747502366670982) (lf 1008908580172857402) (lf 140751984640088) (lf 819747502366670982)) (node (lf 56630151028807) (lf 8043699250522946633782) (lf 56630151028807) (lf 56630151028807)) (node (lf 1908841) (lf 1022418280415428628) (lf 1908841) (lf 1908841))) (node (node (lf 9731940491) (lf 3227973) (lf 792718202181648410) (lf 9731940491)) (node (lf 91277957943850287122169894) (lf 125351037140997) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 129756131049668) (lf 1135009369000935482) (lf 129756131049668) (lf 129756131049668)) (node (lf 1941733) (lf 846767996055027750) (lf 1941733) (lf 1941733))) (node (node (lf 47832447000599) (lf 3375473) (lf 7969849213937586257956) (lf 47832447000599)) (node (lf 105015777091763) (lf 1135039055815114759) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232641372183) (lf 981897974504915022) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 1022435875957178438) (lf 1859763) (lf 1859763))) (node (node (lf 103364831690900) (lf 139647037456430) (lf 1153024871048380472) (lf 103364831690900)) (node (lf 16980091067) (lf 1080987063388209198) (lf 16980091067) (lf 16980091067)) (node (lf 1843297) (lf 9372081014206750490710) (lf 1843297) (lf 1843297)) (node (lf 2056379) (lf 7231979437793722482700) (lf 2056379) (lf 2056379)))) (node (node (node (lf 204807) (lf 3293473) (lf 6936768486617095995412) (lf 204807)) (node (lf 11879653543) (lf 112159246417996) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 1080963973643927606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404841) (lf 1022418280549646358) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731956875) (lf 3244369) (lf 6789194540624220913696) (lf 9731956875)) (node (lf 3959873587) (lf 981902375571374166) (lf 3959873587) (lf 3959873587)) (node (lf 100949364581849158054887438) (lf 9371954898024021098554) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114734831) (lf 1022424879364341808) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825410071) (lf 3219847) (lf 828753596270444582) (lf 3825410071)) (node (lf 9076653869361651826838) (lf 1035926877187244078) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108003719927611542) (lf 8855446074954330406990) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023543) (lf 127558583386206) (lf 2023543) (lf 2023543))) (node (node (lf 104464343318678) (lf 981883683739484212) (lf 8560145037491505184828) (lf 104464343318678)) (node (lf 12819325111) (lf 8264979113515059462196) (lf 12819325111) (lf 12819325111)) (node (lf 17181712544) (lf 8855464099248444571744) (lf 17181712544) (lf 17181712544)) (node (lf 141304358953151) (lf 6493920524759159963662) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1187973) (lf 3457327) (lf 882786896194338836) (lf 1187973)) (node (lf 12550758563) (lf 1135019265209892940) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 8412724203990356328502) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 124804905173018) (lf 909355) (lf 909355))) (node (node (lf 10805715087) (lf 3391835) (lf 846764697184600096) (lf 10805715087)) (node (lf 33538661720085) (lf 1080983766396960858) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843434513) (lf 963882476215369804) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419347121) (lf 140752723574840) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14563942553) (lf 112159246352389) (lf 6936804530807277813808) (lf 14563942553)) (node (lf 12416622745) (lf 1008908577555300398) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825607806998102042) (lf 1008926169741606996) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577781943) (lf 6051207673089068548108) (lf 16577781943) (lf 16577781943))) (node (node (lf 11208532131) (lf 837769595309211702) (lf 7969876249829001691198) (lf 11208532131)) (node (lf 1441185969646010416) (lf 1008905279020630068) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 107598678076773038304280644) (lf 9372081023002843512934) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 1157564759124345056) (lf 1153011674090078222) (lf 1157564759124345056) (lf 1157564759124345056)))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 1153012773601722382) (lf 90119)) (node (lf 1351717) (lf 100064484294710) (lf 104459913527358) (lf 1351717)) (node (lf 1597507) (lf 8265105214304626065460) (lf 1597507) (lf 1597507)) (node (lf 130307766132901) (lf 1022398488668962828) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1384593) (lf 3473717) (lf 140747421237268) (lf 1384593)) (node (lf 12684976293) (lf 1144026463994478599) (lf 12684976293) (lf 12684976293)) (node (lf 1663051) (lf 8855464076158700388406) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 846764697520144416) (lf 1941731) (lf 1941731))) (node (node (lf 792721505079378060) (lf 3162463) (lf 1153025968949411872) (lf 792721505079378060)) (node (lf 93091568025198314593222676) (lf 1144034161046044762) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192777) (lf 1080976068271833164) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153054011731837104) (lf 1022424880169648188) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1270064576834265106) (lf 138547391594503) (lf 1153022671488221232) (lf 1270064576834265106)) (node (lf 33539064422427) (lf 963882476215304238) (lf 33539064422427) (lf 33539064422427)) (node (lf 1126020317460381850) (lf 1144034160575987796) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16577798361) (lf 6051252709085342334988) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1335431) (lf 3293453) (lf 78071634460686) (lf 1335431)) (node (lf 56628540153895) (lf 927843786745823290) (lf 140750776565830) (lf 56628540153895)) (node (lf 97926681115943860034904068) (lf 9372026952319524274228) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407277777063) (lf 140754333827084) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403045515) (lf 3522875) (lf 1153024868766679062) (lf 10403045515)) (node (lf 1062952877965000844) (lf 1135020364855738446) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 44535388921869) (lf 9371864826031473524794) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389533805) (lf 1022421580024102948) (lf 8389533805) (lf 8389533805))) (node (node (lf 46732801122323) (lf 3178857) (lf 1153012775078117412) (lf 46732801122323)) (node (lf 9002857885867424759956) (lf 1135032459349426276) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 46734814781461) (lf 8855446073854818779212) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007267) (lf 124807321092158) (lf 2007267) (lf 2007267))) (node (node (lf 10805797005) (lf 119855693643822) (lf 972874282441506864) (lf 10805797005)) (node (lf 9224227823600260169882) (lf 139646433132590) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701915) (lf 8855419057754612645974) (lf 69825498701915) (lf 69825498701915)) (node (lf 1108019664322756792) (lf 7231916387398939181068) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1351813) (lf 3227927) (lf 720657309608706068) (lf 1351813)) (node (lf 1384489) (lf 1080966174210916410) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 9298077847537477845046) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243881) (lf 1022425976996937748) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13758505101) (lf 3227975) (lf 1153025968546758682) (lf 13758505101)) (node (lf 3288719377) (lf 126452897726548) (lf 3288719377) (lf 3288719377)) (node (lf 129756131000460) (lf 9298122885732774887482) (lf 129756131000460) (lf 129756131000460)) (node (lf 7584211047) (lf 1022425978204897318) (lf 7584211047) (lf 7584211047))) (node (node (lf 100615582834835) (lf 3539313) (lf 1153029267752779812) (lf 100615582834835)) (node (lf 101717107859607) (lf 1144052852743716988) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 8043744299713359953998) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566549) (lf 118753900298320) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805797007) (lf 918833285130780677) (lf 1153029269094957112) (lf 10805797007)) (node (lf 1564735) (lf 1135033558256893998) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 9371954915616207143002) (lf 53332690018337) (lf 53332690018337)) (node (lf 1153060609606975724) (lf 882782499087351820) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 335889) (lf 3260709) (lf 1153018271562596372) (lf 335889)) (node (lf 15637749925) (lf 981896877879017548) (lf 15637749925) (lf 15637749925)) (node (lf 5436416071) (lf 8412679167994082541622) (lf 5436416071) (lf 5436416071)) (node (lf 15638241481) (lf 124804636737558) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140973581) (lf 3473749) (lf 8560081971703559094304) (lf 1140973581)) (node (lf 12550856883) (lf 1135024762768031830) (lf 12550856883) (lf 12550856883)) (node (lf 113813011087502) (lf 9298239979323086733370) (lf 113813011087502) (lf 113813011087502)) (node (lf 1144046262788341966) (lf 1044959919931719728) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 3825475609) (lf 3473789) (lf 8560136018197622521894) (lf 3825475609)) (node (lf 3825655849) (lf 100061195714606) (lf 3825655849) (lf 3825655849)) (node (lf 12691792317210438467608) (lf 9298185947122674466894) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986798647) (lf 7231763265011608305676) (lf 7986798647) (lf 7986798647))) (node (node (lf 6509830169) (lf 1026919680147488820) (lf 7969885255928744820796) (lf 6509830169)) (node (lf 4228358201) (lf 918833285667848244) (lf 4228358201) (lf 4228358201)) (node (lf 811075) (lf 9371981940512506298464) (lf 811075) (lf 811075)) (node (lf 1153061709118554302) (lf 675618015739559950) (lf 1153061709118554302) (lf 1153061709118554302))))) (node (node (node (node (lf 286731) (lf 3547567) (lf 828740402130911246) (lf 286731)) (node (lf 10773348921001831055364) (lf 1026920779524898870) (lf 140750239809598) (lf 10773348921001831055364)) (node (lf 14161584323) (lf 8412697181293080428596) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 738667312957390860) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1646761) (lf 3473719) (lf 7969714098252183502870) (lf 1646761)) (node (lf 11879620749) (lf 113258758045774) (lf 11879620749) (lf 11879620749)) (node (lf 13893214411) (lf 9298239977124063477814) (lf 13893214411) (lf 13893214411)) (node (lf 1958115) (lf 1022425977802244128) (lf 1958115) (lf 1958115))) (node (node (lf 1812127763) (lf 3342687) (lf 1153030366995988512) (lf 1812127763)) (node (lf 103915996995749) (lf 1026943869403299936) (lf 103915996995749) (lf 103915996995749)) (node (lf 101553901350691461298454544) (lf 8412679180088710447180) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958563) (lf 124807186874428) (lf 958563) (lf 958563))) (node (node (lf 1269899) (lf 102263507337262) (lf 846773492338098224) (lf 1269899)) (node (lf 94905178124558541550665770) (lf 1144026463994478638) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389402715) (lf 1135030259721961556) (lf 8389402715) (lf 8389402715)) (node (lf 17248985305) (lf 8560009903114404757516) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1597579) (lf 3244303) (lf 1044913185855619086) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 102263641767994) (lf 1153049061244076102) (lf 88859811084653856798556166)) (node (lf 918844288368394372) (lf 8043618185729653817398) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143297191) (lf 78071970005006) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624369291) (lf 3408193) (lf 891795195900248086) (lf 13624369291)) (node (lf 26941189349391) (lf 117656804573268) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928820162629) (lf 8855364999165921312826) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389501005) (lf 124805576261668) (lf 8389501005) (lf 8389501005))) (node (node (lf 83418980840614172431630340) (lf 3342697) (lf 1153018272636338212) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 1135033558256893957) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 8855464088253328293964) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 124807723745348) (lf 2023651) (lf 2023651))) (node (node (lf 12684845197) (lf 125353251864622) (lf 972874282844225584) (lf 12684845197)) (node (lf 68723570860085) (lf 1144031961552699438) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909938767) (lf 9298167937122211463254) (lf 52232909938767) (lf 52232909938767)) (node (lf 1024123) (lf 828739302619283468) (lf 1024123) (lf 1024123)))) (node (node (node (lf 188423) (lf 3195163) (lf 6125057704176870785044) (lf 188423)) (node (lf 7046766631) (lf 1135009369739460666) (lf 7046766631) (lf 7046766631)) (node (lf 127008023060679) (lf 8412643139197063512118) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960348811304) (lf 1044959918052671508) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 43433863553039) (lf 3440973) (lf 140747823890458) (lf 43433863553039)) (node (lf 11216124826914795094032) (lf 138546787287045) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232238784583) (lf 8486484160886587736122) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735143) (lf 140752723427366) (lf 8523735143) (lf 8523735143))) (node (node (lf 14429642899) (lf 3473779) (lf 6789194543922755797030) (lf 14429642899)) (node (lf 105015642742935) (lf 837768490630152238) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 9371909873022863589454) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852433461) (lf 127558583386192) (lf 7852433461) (lf 7852433461))) (node (node (lf 12819112079) (lf 927840488345157684) (lf 140749837041720) (lf 12819112079)) (node (lf 4228309039) (lf 7527091336166825705524) (lf 4228309039) (lf 4228309039)) (node (lf 6510223393) (lf 9371972930014716657754) (lf 6510223393) (lf 6510223393)) (node (lf 1139548161054703804) (lf 76972122832908) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 598057) (lf 3227943) (lf 846758099175309332) (lf 598057)) (node (lf 8560118009301034123428) (lf 1026932871938015237) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5973286981) (lf 9371909859828724056118) (lf 5973286981) (lf 5973286981)) (node (lf 8855486620552901755048) (lf 140752723296278) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2214731789) (lf 3490135) (lf 7231952427191074488352) (lf 2214731789)) (node (lf 12550824083) (lf 1008926169741606917) (lf 12550824083) (lf 12550824083)) (node (lf 1071970524325265550) (lf 8043708269816829296716) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488510992432) (lf 1022420481854636088) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805780631) (lf 3383707) (lf 1153029267886997542) (lf 10805780631)) (node (lf 11511025036863824265240) (lf 1080963973643681838) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384921) (lf 981902372551442516) (lf 14564384921) (lf 14564384921)) (node (lf 2023655) (lf 1152999579327774732) (lf 2023655) (lf 2023655))) (node (node (lf 1319057) (lf 1135006070465789957) (lf 103360401899580) (lf 1319057)) (node (lf 4228325409) (lf 8855355988668131672116) (lf 4228325409) (lf 4228325409)) (node (lf 1859779) (lf 8855473108646722584676) (lf 1859779) (lf 1859779)) (node (lf 141304359002337) (lf 6493974567954688507918) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 548899) (lf 3227913) (lf 1153024868229808142) (lf 548899)) (node (lf 15369281699) (lf 1135007169977434117) (lf 8560181070686570725444) (lf 15369281699)) (node (lf 8338874188302428700867) (lf 8855446060660679245876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003056068993060733092) (lf 1022424876948422668) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1812045835) (lf 3277113) (lf 792716003158392854) (lf 1812045835)) (node (lf 15906250893) (lf 1008919575289135182) (lf 15906250893) (lf 15906250893)) (node (lf 13893198019) (lf 918836584202731578) (lf 13893198019) (lf 13893198019)) (node (lf 1859787) (lf 1044959918857977888) (lf 1859787) (lf 1859787))) (node (node (lf 14161191059) (lf 3391845) (lf 1153040262600785952) (lf 14161191059)) (node (lf 103916265447573) (lf 1135030260326170720) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107603027) (lf 9371909871923351961676) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 1044938474623098940) (lf 974947) (lf 974947))) (node (node (lf 12550627467) (lf 113254932529157) (lf 1153024870511509552) (lf 12550627467)) (node (lf 105016045559987) (lf 1008919572671741998) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510256205) (lf 1144039658134208596) (lf 6510256205) (lf 6510256205)) (node (lf 16443449529) (lf 6936714439023520940044) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 6789077440436839301140) (lf 7158066364012550996100)) (node (lf 127004935774371) (lf 981886982274367546) (lf 17180639312) (lf 127004935774371)) (node (lf 1026932878649892996) (lf 7600977392753112088630) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8781695141208057757862) (lf 1022405086275698708) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9887797105876965343236) (lf 3547567) (lf 972859989193064470) (lf 9887797105876965343236)) (node (lf 34637904994319) (lf 123151745449989) (lf 34637904994319) (lf 34637904994319)) (node (lf 5167947789) (lf 1026922976333430842) (lf 5167947789) (lf 5167947789)) (node (lf 1974509) (lf 140752723410980) (lf 1974509) (lf 1974509))) (node (node (lf 12147957909) (lf 3506539) (lf 1153024869706203172) (lf 12147957909)) (node (lf 34638307581975) (lf 1144040758250029158) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 9298239989218691383372) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056403) (lf 140752723673156) (lf 2056403) (lf 2056403))) (node (node (lf 12684796045) (lf 138547391594542) (lf 7010609525898806263864) (lf 12684796045)) (node (lf 12685107381) (lf 1135026961187029038) (lf 12685107381) (lf 12685107381)) (node (lf 12913153249393756520526) (lf 9298194958719975735382) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 2072827) (lf 7231970430594467725324) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1237127) (lf 3211553) (lf 7305649324896429572116) (lf 1237127)) (node (lf 7046832169) (lf 927853682484691020) (lf 7046832169) (lf 7046832169)) (node (lf 127008023109831) (lf 1008906378532257846) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608659625) (lf 1022405086409916438) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 81605370723237347941498886) (lf 3490127) (lf 1153011675298037792) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 139646433132549) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 8486511182484352008250) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523735087) (lf 1022420481317765168) (lf 8523735087) (lf 8523735087))) (node (node (lf 1253401) (lf 3309943) (lf 1153018272770555942) (lf 1253401)) (node (lf 9076653869361651925158) (lf 963869282075574318) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004270019068054) (lf 9298140911126400680014) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980549861) (lf 1044959922616074328) (lf 16980549861) (lf 16980549861))) (node (node (lf 12819030159) (lf 98965106884660) (lf 7305766440476973973564) (lf 12819030159)) (node (lf 69823216705591) (lf 7527109350565335220276) (lf 69823216705591) (lf 69823216705591)) (node (lf 17181712600) (lf 9372026973210245202010) (lf 17181712600) (lf 17181712600)) (node (lf 14093884496544902398014) (lf 140746884366348) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1253511) (lf 3359023) (lf 7231979442191768993812) (lf 1253511)) (node (lf 1400995) (lf 1080976068271767557) (lf 1400995) (lf 1400995)) (node (lf 7047159881) (lf 8855419040162426601526) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 1022418280818081818) (lf 892971) (lf 892971))) (node (node (lf 5436088337) (lf 3277145) (lf 1153022670414479392) (lf 5436088337)) (node (lf 33538930286629) (lf 1026940568519524357) (lf 33538930286629) (lf 33538930286629)) (node (lf 44535523155985) (lf 8855365009061525962828) (lf 44535523155985) (lf 44535523155985)) (node (lf 141303419363561) (lf 124806918438968) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12416393365) (lf 3506559) (lf 140748629082150) (lf 12416393365)) (node (lf 12416639145) (lf 102260219002926) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 1080981565829988436) (lf 1794139) (lf 1794139)) (node (lf 17114783959) (lf 666609716033650700) (lf 17114783959) (lf 17114783959))) (node (node (lf 15100813457) (lf 1144013270325116980) (lf 140750105591868) (lf 15100813457)) (node (lf 4094042145) (lf 8265069185507607035956) (lf 4094042145) (lf 4094042145)) (node (lf 57731139018789) (lf 9372026978707803340900) (lf 57731139018789) (lf 57731139018789)) (node (lf 17249050865) (lf 1153009475066789902) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 882783598598979598) (lf 1335429)) (node (lf 15369412773) (lf 1144014369970962486) (lf 972885277960503364) (lf 15369412773)) (node (lf 55531042086981) (lf 9371972909123995729972) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 1022435872064864268) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5033385995) (lf 3391803) (lf 7305757412386998288406) (lf 5033385995)) (node (lf 15906349197) (lf 1080977169327194190) (lf 15906349197) (lf 15906349197)) (node (lf 14698504331) (lf 8412634134196832010298) (lf 14698504331) (lf 14698504331)) (node (lf 1663147) (lf 1022413883442593828) (lf 1663147) (lf 1663147))) (node (node (lf 12013756563) (lf 3408231) (lf 6789149506826970382372) (lf 12013756563)) (node (lf 103915996881045) (lf 1144037459110920199) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 9298140910026889052236) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 140750105829436) (lf 679987) (lf 679987))) (node (node (lf 12550627467) (lf 5637521413) (lf 7969876242132420296752) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 123151745450030) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1567320846489043028) (lf 1135039055815114836) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 15638143161) (lf 738667310071709708) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 303109) (lf 3293461) (lf 6493947549655459119124) (lf 303109)) (node (lf 1035920284480454790) (lf 1026922978548154426) (lf 140753058463838) (lf 1035920284480454790)) (node (lf 56630687899719) (lf 8265060179407863906358) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243941) (lf 846758100450377748) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1155211) (lf 3260741) (lf 1153018271965249562) (lf 1155211)) (node (lf 91277957943850287122169870) (lf 125353251864660) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713499443340) (lf 1144016568389894202) (lf 112713499443340) (lf 112713499443340)) (node (lf 16980484301) (lf 1022420480646676518) (lf 16980484301) (lf 16980484301))) (node (node (lf 10256632912558071889926) (lf 3408241) (lf 1153025969217847332) (lf 10256632912558071889926)) (node (lf 101717107957927) (lf 1135039056553410672) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 1008919572671791182) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1728691) (lf 124807858077766) (lf 1728691) (lf 1728691))) (node (node (lf 103364831690892) (lf 819754097153851444) (lf 7231979461982978293816) (lf 103364831690892)) (node (lf 1548469) (lf 1135030259721961518) (lf 1548469) (lf 1548469)) (node (lf 6510338137) (lf 8412724223781565628506) (lf 6510338137) (lf 6510338137)) (node (lf 2072701) (lf 7969849200743446724620) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598023) (lf 3326241) (lf 7231916391796985692180) (lf 598023)) (node (lf 12416524455) (lf 963882476215304197) (lf 12416524455) (lf 12416524455)) (node (lf 8486466157489772093574) (lf 1135007169977679926) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638257865) (lf 846759199962005526) (lf 15638257865) (lf 15638257865))) (node (node (lf 13892722831) (lf 3260753) (lf 6936768493214165762080) (lf 13892722831)) (node (lf 12282405043) (lf 1008923973335646294) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929465358) (lf 8855464078357723643962) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194319) (lf 1022425978875985968) (lf 16175194319) (lf 16175194319))) (node (node (lf 5972893719) (lf 3375485) (lf 828753597209968678) (lf 5972893719)) (node (lf 9076653868811560468630) (lf 1135006070465789998) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 9298167932724164952142) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 17181925470) (lf 8523800679) (lf 8523800679))) (node (node (lf 104464343318670) (lf 1008905281503756340) (lf 1153025970828460092) (lf 104464343318670)) (node (lf 140200551866551) (lf 8412553066105004310580) (lf 140200551866551) (lf 140200551866551)) (node (lf 140752589619360) (lf 9298185957018279116896) (lf 140752589619360) (lf 140752589619360)) (node (lf 141304358887615) (lf 7231790287708884205582) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1253509) (lf 3522863) (lf 7969876226739257507860) (lf 1253509)) (node (lf 12550758539) (lf 1135019264605519879) (lf 12550758539) (lf 12550758539)) (node (lf 14564270277) (lf 8855446061760190873654) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 1022407286104293408) (lf 811051) (lf 811051))) (node (node (lf 11879456911) (lf 3440987) (lf 1153024869437767712) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 1135026961187028997) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843418185) (lf 981896874993287244) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419314353) (lf 140754334187576) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14564139161) (lf 9060384773) (lf 7010591507102250238000) (lf 14564139161)) (node (lf 833265998702641304) (lf 1135009369000722478) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 120410684874907) (lf 1026940568519524436) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577650871) (lf 7231799293808627335180) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476967587) (lf 918834384642424837) (lf 8560172060188781084734) (lf 11476967587)) (node (lf 1441185969646010400) (lf 1080962874132299828) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 107598678076773038304280612) (lf 9372081028500401651824) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162371) (lf 6936723447322287325198) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p40582 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1545918ae11e8a13a42218a989a37040c7138f530f761a6c26184b51a36164c68153a98b9e3d4a9d3c82112ba21129d2c7250e5a327c3d293911be215cc3dd8f532747173c6df85931b114e7611587b90f7a0f949ce53a180e2083c9cfc86310294e761218ec2a737016494e823f06f2007c9574c9f8d22327c3834819903204b449d883c993f4e5c3cf8f5b2722327c0da81b71d36178472a85cd0a5a362264fd391272e4e6416286590cd60d841d4869b193e130c21b4d2d9a5a205a699c8f51a5b255446e4c9f9c4e3d4c3dc869b0f7a130479c84b11a5a327c69983cd271e4c9a9cccf530d36012402184c11e72389c2588a70a72f1a44380486592aa21929cacb2b165a02429c8c7350d221c943318703051a184a6f8c6910e5a1c946f887a50f4619b4335870716522c9c9c8939385a602429c8c7bb1b9a15cc6ef938d8b1636526f8c3a90d221c1c16283610f7237e43de8ce1079a1eec6e686910e0219643cf8df10d9e4e346ef87d9271f49341fe538d83e2177a9c5c97526f24d929c4c3cd1e554e1e0bf8090a70b16cc6a653838a36104c22c536f8f7616142c1869326dd4e069b385870d42148c290827b04ee00da92cc191077249629bfc2ef05da4c5a3ecc7b30b4e1f62475c95911d5235e48988d6a6fb22dc453537b911e4de64a28922a5d71a0c97588a2a5cb1ed41eb92e48fb30f343ec537788ae18ca9bac96d113a4dce3d887d50e360e3a9b8d28d12bd4dbe39887e8a6db1ed41e492e4a6d7110c7a152f18bca4bc29b4c75f0d9e1f4a9b3c6970e76161a9b2c4430c414d8e31f86eea6c3123c25e535f890202429aec7bd26b60e9492482ed05de4c6a426c95b10994b3e9678070a6b71ef434f827d04fe491a44cc90d11314d6628c8540a6af1ad43805355926a1a0a9a9c6dd0fc14cb635b849926594d463bb87e0a6331ebc3b087d68b131ef439f82ed05de4c642c4534f8a4200da9a6c7bd033216142c1869f0e7e0e9a403c80712c14d2e27a86f0a6931d14408c81112be1f0a9a3c191266d4d0e3619342a68b09e41dc934381960a9a9a0c7b10fb14cfe36a87d8a67b1b743f3533b92c2258c45753398dbe4ad2488c7630fad20364068910a5d31ef417392e8a66f1ef417383dd07414cd63de83e10fd14cce06681daa6634b7443b455b8efe054c1af45558ab61cc42aa532f8dae1ec43b183db0fa94cb636f86a0a657126c24b8036a653202c993c7b10ebe1b3c3ea46258bca1892992c5ed0dc6115c3bd863aa647098412d8612926320444988682a6431a0c4af896f12614c7e2f685f1047d24064068900a63b258c47e531b893e4c6624e8036a62f12542488036a5174a2c47e5315815e10540908036a6274bdc4b953118bde17c401b530f8ec216d43e948d1928a2342986c19b033e00da985c96112c624fa400c80110560352984d24b12794c1e36192b4a60b1b24981c7b10fa94c062f586bd25694bfe3bf815306b121fe06582a490174b744b644d78bca227c4518807101621e448f89350586189426b8682901f203c43f48098f621f6c4b98809111a25c4403889f04e60b7496a838f25fb0fcc19c52fb8c464be643d92f792b2248297ac27305794bce1dc839ea4a3494434152f188861892977c923128a23b2976c10305a94b563ed92d505794bae4a28934a5d30f741cf52e781960aa2972c2dd071d4b8e13982dd07294b8628a853e8fa71ec43e952df84e60b2415e52dd92de257a96dc7b10fb64b5416052d9928a21f296bc7b104e60f6416187db25ab21f44a28974a5a7044409c52d180b208f2967c93b10314b36205845a8c4f0164313823ea597011c12d81fd04410cb61a2837e86470c8c395832ca593016412e823ca58f20e4962c95d10ad062628d8582830f06240068186a587045c08a8740a5830b841cf50f585be0d62873d0f521ba096487350f584aa095c87a52bf808a05dc04852ab8c5a11f495552bd8eaa0c9a95dc05b0822123c22c52b980b209dc11f52b784ba096c15152b58f7a09e435052b382fe120c95752b1891e1a82955c05925554abe02c825f01214ab624986a0a557090401a845ca553016c23e8090a54f44743759114a54b0dfc951c75506554a860d881b50655218e4ae8862a53f096c02c81fd04814a7602c825d048523164ad88c4a5371edc35c87570f914a664af8811113a25241c7867f0e4119ce3398677252f1c841c79295929a25644505293810a15d2948c5150ac214fa947c19d034200da946c96f11394a2e4038970a513114401b528786c60ffa942c1530aad4a0e93f8dfb0b323662940c2e1065549fe3a8927d8d8249ee3db83c50f9d49e63db86c1078a1d443e452778bd6184293ac84712aa20ba939c7bb0926161a938c7b70d7e124c3e787290b0d49be4bc8401116b203c45a526d88fe1e82935c42b006d49a610d8090a4cf1eec28d84990b01495e3dd9256a4cb1ec4932525f8f62497c408895f24b6227c403897124cb1f5c3ec870d0ce21f0a92dc3910e26496a931c97124c3258c44f525f8f6222744b683910e361f5a92ec2db071d496e1c986770f85496613c83a2a4af126492ac51b0b11494e341897124a3258c499524f881611e43a98432a49b22b4925c96f12d949262c3873f0749491e2c385210a4600da922c41108c1490e3bc87e8a48316a4244844309b5) (ReplayFast.packedGroup 6 0x26dc02180470e021a541548a670752292c13992e49dff1ec402180470ee61e8c1b083d3267e25b44b788ad0e021c2c34a82c505523b461d483fc9d730114023905920ae187c8274df18bd637c272ac7b104e209e452583d90fb60b6c4b89261071d37c63a986630c21299e021804714830ee415441f983f2299c02180490d3613045208a7c94cf07e402180490f761a6c2608a4114ce164c52d4d2d928a246a520cf531e7212c47134801809a2002504c6cf0c4123d63dc87bd07c9217e4aa881700e11eb647081eb1156217a396c50f0a2334b403841f98a221c943968df1272e19b4348870714821eb450493e50cb21ba47a98e9b11ea1e7c7ad80910ade05cc0bc8e5527c63d14233803d1ce2013c77f81671ea603dc3488707275207e47688eb904a20bec9cfc071273e0832768ceff051a3b429f7c7450d56178c1948327040e0ea49f5c5ff0f864fa648c895912c94f8e22e803527533bfc3dc87390e5a1ef411f835b07ca0fbc7954f5b9dfe059c7a980f7020603fc7138e35012a013406a882b12b621549d481ea9da30fd479048f59ea61c9439693e51d3603dc3d28f5b08e605a42e8850f11ba23644aa895b11ea20ac2b485670a6a3b4422e840b0a523ce2768cf4500a614ec73881710122040c07f8e271c6a025406a45118e4a1cb46f893970cda1a443838a410f5a28249f286590dd213247a98e9b01ee4fa43d28f5b08e605a42e8851108be3b447a280ff00a6024495f81711caa4f8c73845119ea63d6c23984c90e6e1cb429a856711ea255446e851127d63b442ac80ff27db05c404853eba59a12b479c53e99ea64fa42b7809101fe38d426a8f5ea7d33d4c264845f1e8a133c7af53e78a9607829cdd39b0acd4f969d58a0b0f494f8e085853b0ace05049f0c8f1274b256c4214a138ae60242505c17b2749282634886590c7a178c34d805500b613a4504879f14163b44509494b92c6252c3904ed19ea63d142688e3494271cdc02b805b0e5a15645488f5b0a763d12505c0571ce1282634d80550d22016c274805900ae1eec3dc87390e5a1c943d2835b141239c450583331dfd282e02c8ed09413157c50f8a0b1426280c36785b327c215ac504851908864bba9f0c58f1419206640c8070a71707ac9c58846a7bf4f6409693dd91e620e64ae8838a7b7164c6e353d988de15a29ebd3b7102936c62c78db0a7ab35f42ce8d189b6316542c98d009a9f042c0a04d499a92168c2d285a71a9d35266a48d610b5e36c26a4c5b10b6635229e9cd510b6a36926accdab0b5235626a3c5ab0b5a351a3d6c6910f5a1c1a9e8d3d127a634a42c88d8ea7a7162c2c68d08a7a3371468f85971b094f3e6f68dc50b6236ba962d2c510414ed61e693b4a79b0f2464953cb8ebe1d9c64953c985b60b745e953c7867625cc446c95911194f163a693c392b24f064a68720a77f255447a53bd90aa4e764ad882aa73723d49c5c95510b14e169c593851b514e2e2d885b51aad1eb69cb86590cda29046f887b90e5a1ef4392938b0f4a4e6c3d6837927120f947955389879a0f446194ec38b5616d42ef8d5e8f5b19b432c872d0e4a1e949cd87bd0f5a0dd494e8ec3271233945bf8c3307a64e729c4c7b90f7a0f949c44ec38f721ef41f28b331372286c1e98ec28f5b18f42f187ad0e6e1cb434d86910f7a0b4c04892a900ae01545278b33137227d42ac84e90d9e1d7c1e9827307560b6c5748aa7071e4d949d9d37911454e6e3dc8b4b27261ee45e68dfd0f7a33ac04283792736324c1f283cb1d854e2e9c593b327794bbe3b2853f25de18829dec7b90f7637646d1858b1bd94eee06584c0a76b0f2c5e653b39be24e5c33687b927162d2c2b980911b46040c3dc87bb1bb21a6c26193af8b2234ea9c5d3970cb219b431e8a410be6178c6f887bb0d361a4437493af0b7a15cc2b593b3276a4eec3b087ad0d361a443de805500b6293c59983cd09d21b3c3ed938b154d4eee04880e5020603fc26184371ea6389c71a8f39007612d404a846d0a2202dc9dcc8db276f257441053b595d24e4a9d9d3b30b6216cc5748d4d012203fc27553b3960636a404885b501fe13ac6ab53af8f764ecc6e28b03275d4ece9cb879f0cb219b431e8a410bc637c43d687390e5a1ef49d98cdb1bca1b3c3af93b50ade05cc6d78d8f0b6214643a583cd0fb625d44b9894512b2248c4a686230e42088c16e835b19014ed658d9392a7674e8c9d753b18b1632f29d7cdf1272e19b49d58f530b9e3a6a9d6c15306b54eae0be93a5820a02429d1c58b15a93b0e1158ec294831a4452093998cc61c0268dc3ab043e27d2520cdf10d22346c52082690cda1c0a6f8c691164719ac3804a418d221c1c6f88b230f7a4e6479083ad148228fc9c953999be22c9c59493929a3737c4591872d0e4a1e8c336866b1e423bfc1fa8d1aa72303141534df196461cb43de87251be23c849c887a51dfe05f41fa8e9aa723198c1be939119c20eac60e539186fa198c5efc3b1075a2f7a6f8c72d0e4a1e8464fc17f0f452c8e3968725193e1e945918df102fa3a6a6f8cb230e4a1cb464f87a30cd619b49c88d1b9d361a6c34887071ea64e640828091255201547a284e91c6a134454c4b238e4a1cb464f87a30cb219ac33687a5272237c43dd8691274a1c1c7a98b230ad64e8a591d3990d361a4468d80912552)) (q (ReplayFast.packedGroup 6 0x106a21ec1f9136e17d404c8659166218f40248df1164e1d2c320843d0086011c40bd3f30e0d10f64db8b310bc6011402382c5087a27c430e8a1908370b7c20d461d8da61d9c11592fb058110f603e82c5166226dc36980730086006c024820b0c3a29f421e84c11fe2123c071464385e601fc024808114320dfc115836322b510f6598898700fa01140218039003601cc0108049010629f4260848f1546116c071901b1fbe3d9c21e816101de107230ec74b0bc61ab42fe891512de21dc30e46418c7a01243aa879513e2190410483f9238d19060228049208a0bec8774209936e178c03e8043003601cc024864110ee25bc48a85fd0d5a29f4260848f04111906369861d84ea0afa2fac3d31f861db45a3452792de21da220c0450086011c15282ab04e209e41d48a4b0f6a4db41c78a1905ae0b6c4f8841b86ea0ca2104c0e3204504a61248ecc824f4f5c038409983f201246f88b2714ce1c8c3a1875515a244d49cb8643013208244f8841b136e04a47e181268253010c02380ed01ce3e7a093c08100e6007c11f8b31275200840418441083e049c75c8f3908b5049e0948127130e00e4038881312b6210c0218047083a04fc7cc81cd1ef911060408073003e08fc59893a9130e010c01080470092020c7cd9123012a116c40b84c901a9106e9cb8b31010201cc00f823f009237c45938a6715a207e439187430eaa44d4321809904123f6c4db8fc30a62106a20ec07127ae02ea20dc04700923fe40e7913884132cc450c89f127ea0b144db8fc30da609d420d841d04120b6c52583dd24b110764db80cf1e89106e0f28045057e21dc4b788ad01a2106c2fb9079039e3f8220dc04500923f7c0e7907684eb010c023827104e60e34154420993e2079459889b70da6082413a93e5088109d67bf8641083a01248ff81cf204108269fa89b7058a20ac13a82bf10ee21e44b78963115a24cc2fa80d185f60bf41fd409994ce1d544f8809904122904068420980fa006c039841a81a3190c10489b701a2190c10489b704ea4e5c59886d3010201cc00f823f013201246f88b2714ce4fc43aa89f115a21d0c39185e3130e010c01c804703f23f6c0948fc300e220549fa895d058a208415f887b12b2253470c841f0a4e02ec7d08f931c1e18743904e19808e01248a340998c8608240248df1164e299c9cb93f116621d544f88723008607e47b293f5058a26dc3698fc304ea20ac15f887710f225bc4b188ad113e24cc2fa82fb05fa0fec04c914101ee03bc2fb8fd081331d544f885f505fa2b4409482fb130e010c01c8071102a25744108099083e14bc2fb80bb1f6102660218049013238647db838f071b0ee452540998bc600e40248099012e02ec1c686ad14961a0c1dc8f088beb178c0228f79013217d42fb85f91ca21a0a2fac5e3008a012472290810bea1a0a415c9b701a303447a24643a72e2cc4533875513e22b440248df1164e01140238643041641648a2852f229a1e5c1b591328413299c3aa89f1041229044154f6593e2290616d8a4b100b010c02382791481082603e801b00e6082420dc41b1e72038a20dc41b0086011c7b280ef1fd9106e02180471f0d0826533875513e22b440248df1164e261c021803904123eb483982fb024e450420f841b0a5e17dc00c880512aa208c05c8fb19f621e5c7ea514180fa010c00d807300921c0434986df1546038c260901d09ee29f2839c04500923de407793f69f5b010c02480e901ce3e2c2fb8f8e90574f8c0248df1164e299c9cb93f1226a1d5456887430e4607e44158fad136e4e5c5988a670eaa27c456880491be22c9c4c380391fb604a40938071102620544ad895d0ffe208405a80430072011c0248f9b1f26106c11480189fb701f4022801b00e6011c7ed8eb901c6138c3804fad936e3f0c7bfc9b713e208244c3807f008600e4024808120e60bec094812700e2204c40a895b12ba1ffc4218821003202d420d8fbd1f5a0cb409f8f7e905720ac4db5123808e012489191450c3e45029fbd0450bee412a7e1c3c707a62d1c7cec6dd0fc520ae9f180491be22c9c533939727e21d544f88ad10e8607e44158441078e0f2c92c8a4a90572cc44c38043007201cc01080470106205c06a84c908b63ae40948071102a257441080b51f423e7430f8f9288832cc44c38043007201cc0108049010608248398129024e01c4409881512b6257441587ff1042035400c80b50992110420d845b1f8541ce4c38045008600e402380491ef202d4410895d102a01c41b693f7055209e452583ab20da17dc83953f787520ee41808a4b11061ed4139896f113a0e3a9fac043008e1c0c9f9c69505493de6022804300923de42fb8f74a7e32cc456893e58092190420e9220a7c74e5c039801f010208fa7c3c0e901ce3e1a40bc045008600e40238049105e20ac4aa895b102e207c03881291ee2415420f80b6a753011c0248641083a45129cbc6db0e0144d653380491be244d459351d38db618d289ac32f0eaa27c403f8047009202041b1837f23a644d42fb91c694cf07e45338b4720af1db49a9504f878e0d841ef8375149626dc4f887b504e60b6c1d583fb071e3d6e94688ac94cf299c7a2caa31e731b7c3804a6794ce16b42da8b1715ce3bfe3b8856b0f41299e36a87b1136e3bfc50c876307b61f6c4b88963113e) (q (ReplayFast.packedGroup 6 0x18f4021804700920aa41d484c114fa0e34356874d0bc61ed413982db071e2274451896f128a245449a85fd0d0612ac2518e1c8ab70bc43a0441b8eaa106a220c2e107520b5c52587b504e60f541c740d181a201246f88b27013218f44db85e30cb22cc40fc85f505ea27c43a6880514961ed413982db07560e3c44e896f122a17fc3568a7d0092010c263443d84560d8c8ac40d1809237c459385e3013218f432c8b3103f226dc2fa82f501a10fee4bc932685eb26dc3698755083628643b3822b0c46247c490896312b2227c43d85fa81a307e44db85f50132196459886d30c7a01246f88b270bc627c40688a190ece08ac3118127a6f609d2068c0491be22c9c4f8874d03f226dc2fa80990c7a178c0218047100a292c3da827305b60eac1c7889d12de245406882a50d3e131453e86ad0c8617f2068c1f9136e17d452587b504e627c41d582db071e228c4a2893510fa22744b788ad009237c4593820b0e9a026432c8b310da6049c0f2863d0bc6010c16286f901a20afc1fd836106da0bd443b85f90c390bd60fc89b70bea292c3da827313e20eac16d838f113a25bc48a80491be22c9c3a680990c7a178c4c38045008600e43c982f50bfa41fc7ba907d0d5a11cc073841c84130b841db832a824f049c04080730132196400f823f136e2cc4023820913e21d5420d8a190456449a104c127010201cc04c8659003e08fc4db8b3100fe011c179820914320dfc1158363223d08260248df1164e26dc093874d03f217d40238209087a110489783f921ad11060218047054a0aac220827907522274525896f05b6220c17f443d8ee601246f88b270e9a0bcc04c872b0f2a2b442ad841f087a29f22adc0470092435489583f9226108260248df1164e1d340fc89b70bea049c04080730132196400f823f1662010c16282090c8238642ad86ad098e29f2320c7730e9a26dc36985e3130e01140218039008e2534520879f0c8222c4890905321a63e6489e913b044a0584077846f09621072320c9b7008e012445891388413026437c8773009237c4593874d010201cc32c801f047e1cac3ca835b06ae082406682f5104220aa104cad101321e5439582c50ee601246f88b270e9a0bcc0fc89b70bea1964598863d087a29f420f8208824f026432c8b31136e1b4c31e80491be22c9c2f181f90bea049c50c87670456188c48f89211246258c4ac8945113e21ec447827513e21d542fdc441136e010c02382c5057a09c413982a9076a292a13ac2d906c60ce2093c275009237c459381270bf617e40218047102e156e17a841b13e207e44db85f50132196459886d3010201cc00f823f009237c459385e300861be42ad8a4105ae0b9c52587b504e60eac1c788a3128a24d430ec683090e13043508a7d050612ac2518fb88ab7106c4f88773136e2cc42f1879f0c3a1f8c5a387b10ebe156c16b873f06820b9c2ab8a4b15a22b9c13983ab071e1454421455b8fc62d1c598875f0f6203344db86d3010201cc00f823f0042020c2ad8ae708ba190434f827909d2292c76183ab1ca9190602180470d420aa424383a924b2292c13982db25d60e3a30ec41b13e21dcc4db85e311610bd63b981f9136e17d404080730132196400f823f166201246f88b270bc6010c39587550f2a2b444f88357083e0bd453e4275824e07e44db85f50132196459886d30c7a01246f88b270bc6190413a8a190ece08ac30e8623058a247c4b1889f088109d60218047102e01246f88b27024e190420d89f10bf617e40fc89b70bea026432c8b310da60204039801f047e178c16286f9129a09d4520c41b13e21dcc5208356929b0b5c1738a4b0f6a09cc1d5838f057e24ce96c88a284eb106c4f88773136e2cc431e85e300e60084041879f11621f8c5a382750e7e0d04173855714962b9c22e8273126509d63f18b47010201cc00f823f136e2cc401080830ab62b9c22e827512671d7c3d886d3057e21ec43c895912c6248449993650d062a8c24384e491630cf45204643883e2b42320c0491be22c9c2fd89b7010201cc04c8659003e08fc59887230e561d543ca8ad113e2107c53e843d143208ac1b19162887b27c40fc89b70bea020403980990cb2007c11f8b31009237c459385e300860d5c17ac4c109262c0428b894c824f07e44db85f5010201cc04c8659003e08fc59880491be22c9c0108083087a190c093870722de1b7c1598aa308b64674268919a824f26dc16282f50836049c3a689f085eb01243208a18824f18f42f1804500921dcc20d89f1041621dc09390451d1a440482780d105ea0cf45a388b10e821d7c4ac8513278121de20d89f10ee60114024887720ee0bec8df487793e2178c021804914820b5c1738a4b0f6a09cc1d5838f113a25bc48a85fd0d5a29f4260849316022b4428b887694831d04289894c824f106c3b989870f3e049c19e8a410e81049e0748045008600e402491fb20ee3ef48fe8161012a02d423981269483144c4f8894d87ba21dc1398a4a90ef0f741f18a4b168e1ed41d582db0ebe4a5a421d2950e41190e066808100e6026432c801f047e26dc59887230e561d543ca89f10c860d5c1ad882b0dbe2082415cb3100e6008402480831546116c0a983e315ce2d1c2da84432429208603980210106054c22e84ec887b10f45684641845645ba20dc045008e) (ReplayFast.packedGroup 6 0x18d62f686348c6717b43194221808e0882218c049086110be024842e886b012421a4433809210ca21bc049086d0e7e3de839e87431ef41d043a38f7a0e8a1d2c7bd074918562f586148c3317ac30c47cf8f6e1f3a3e6c7b70f991f263db87c88f8f1edc3e34eb98f5e3ae2746c7af1d1920ae023882a9be31ac46f84f938f764d9a7c3c059263d3dfe024924e8fff1ffc00c472d88ce1cb2055c0ab0d413df622e85ef08261d0213fc69904fe09f43a08f798a3a147c01b4f678d323d9a255c165008212aa7b3c69701624c427b2d15122fa0ccc84a4f45a1fe46f41fc91969e131b3c3114ec38e4e1cbc3d04eb98f661ed466949878ea617ac30987a304ca261a753c7530cc61e82746c7b30f62376272ac7710dbe17b432c93769ca3016c2aa4e458be21a6411082a49c330b4c3204e0fa3a20fe488d48a786f2229a580cb010b5a16ac6a64b019abe16d46d746118ea649b430847ab96021eaa5efc6d70d9e2f1a580c5ad0b4e355a3d5cd5f0b6637123d4c7a90e461eaa554c49b01c202c2509c5711425299e0b981710f49261e3d087a312db05fc1bf49618ae6177a48dc6df11ab123c27548b18ade1552453c3770121227e3b9866d06ee1e8a415c079004e0882410c05700b20d7a0a4c77306f205241ac48178dbe2c8a1fdc8a7116e0fea3eac5e50da61d9c11586228f871ebc40b46f99446167451644a9a5f20af221ec7450d560bd63d787c281a317b42544099a26e41d417d91bc80e702640248df103f201cc40280d10e5e17b417a843d1f3a261c3218f28887b1cbc9a983e485eb106c410843c81a32014039872f0bda02640248df103f2034448d9353130d034604c8749100a01cc39785ed009237c40fc83b101a226bc4d886ab0df220ac4dd40d181320ec440280730e5e17b40248df1008e07e417a8f9d0faa2cd452883cb1d4e3c8c59585f701a11f561e98f2885eb01cc34c80470086201404c83b1054a0b143a487af009237c402283c71ca63adc17d83fd115e258c4b0889f0f8621f43558a3e847b010c02382a880e702640248df103f20bd446a88050fa201cc00f80810c86208420d823d07ca12a48b687d5135e263c4d886ab0e8a0eb42fa47d58faa0eb4521822b13f51f5636b87af11621d8c11587d5164225b435593489043190c3d789e31312271435587450dae0eb44104a41876a253602280470eaa4a02458ca0f0e8a22c246ac94d00e6020400f88d5047a12a40248df120ae261e0398081003e08f40238049143a26ec5958b3507ca29441e785e30da61d9c115916b22420eb413985f726da4ecc311494d929a1db41f08f9c926b01140238935137d2536022804713ee24d63aa820891ab1dcc20d843d905627da17ac099009237c4039801f01020bd411e84a9087a235448d49238dbe13b2490d24d07fd246e3e8807f05e602041bf83e50e920ec432188b106c6470a46ac07f05e602041bf8749076223544d7898b13621aac1e885f491ab0ec43a483d311620d8c1dc91bc9163283c50886ab0be910f60398081003e0bd411e84a900fe0bcc1bf81f9100a415c50e83e513762cd41e7843c913b09cc9b6487d84e64972254c6590ede474a17ac2f301321ebc0248df10ee60bd42548805113a26bc51f8bdf0c8621f244ec1e501321aac3a487af0086011c1d886430df21f0c4af896112de258c44e88af08020b1415285f904e2497452144a983f21dcc9a980491be212a459542f58ee602643d780491be207e417a89af076220ac59583d310fa201451f487d8dae01246f8827305b60e3c45188a7128a22dc43e8979264e2c8432c91d30bf221de11182c5057920ae1f18f9c8c831b7c38345f98cb21b6c38142f581320bd440284a90c861aac2f187490f5e01140218039008e012437483b10df2435c8a3905b1f461f0c0b080ef12ce25844a28963123622bc2ff863d08e24fd416283fd06d6193c495892d12aa2434411881b016a001c03844a983f2026417a88050ee617e47ce89bb14a20ec41e584a88bf30f1c04c82f5100a0ec425483b10d56178c3a487af0bf218f49f545f98dba1c02254c6ab0bc61d243d789bb14a209cc16d838f113a25bc48a88830c0a0c142988ad885eb02640fc84a90ee63e7435587490f5e0ec417a86410bf2196459a89b114860f4c36b882184e6205e3e192dd26e917e602485f90c86205a2fccf9d0bf1205e90885f7240120464a288d485eb0ec43b98f9d0d561d2432086f91376294417a83cb27ea18f406846f98bea190e1e983cd131d0bd61d886ab0bc61ebc02489bb14a20f2c17a80d1050617dc8ea464185ce09e4979461d8b621f4a254c0990d561d243d783c70c3a196425489b1076220143218a428953187431e83c701321aac3a483b10bea20141f180d18d56178c3a487af0086012452880d1137609cc16d838f090e22744b789150bfa12a42628a848c3b026432085f727ea0b141e386ab008a0ec43a487af0c3a4222321c27305b60e3c408889c8c834fd416283c70d56011402483b10e921ebc841861d8f860bec2fdc96b116a0ff22fcd397166917d63d793290f850bd6021804901a2121c35086df1552130417a44ab8a5e4f7a17ac4891509034652889bb04e60b6c1c786d325d50266068872f01321964598863d009237c459385e303f226dc7e182f513e226dc36986970d32)))) (q (q (ReplayFast.packedGroup 6 0x1c6c1c7540581d603a4871540381360352a00c0f701da3fba82ac03d008200fc82a53ff8dae09cc3e153fd8a5a04b29fdc8691029194640a892d0ca14fe67bc8556a7ef1d7c993931312854fd6399873f0aad4fce0918036a7e309cc15f4d4f88f2353a9f7c1fb04194fae72782fd1d694f963a48c0ea7c7012402184c0a7bf09e41d153d78e560e929e0c6e3047618ea9d9c12b275320e442253978dc61a829c1c6d70fb54b6e35692daa703209441e537b85b60eac1c85377810a0b529bad3e10ac94d9e36083bb0f914bbe3b992eea6cb1d843eb433b86c60b6419d535586ea4c7a9a9c27907720e7a9a8ccaf09e6328a9a4c3ad12b54d161738740a5df1d549774a098dae282299fc6e30ef6115c319533d8d020e52994c3af10f94c8e36b9340a63f0b7c95e530f8eb21f2297dc7510f494bce174823ea5df0dd43d252e785be0dd419252e38eb61d0296ec0ef01754b6e20f8604a5af087c1954fad876e3eb2943c3b1250d4b5613182d4a5a74cac35050ef8eb643ba8e3c6e3238d456e3a9915aa59b1db43f252c1814200da955c76f0c7536d63b387691b694a5e10f8612a52b4c4c3ea52858ece08ac3ea926da6f60ce292ec5e50ece4f0a92dc6d91261496631e8634a4ab217c417524f8d3e0a9a926c2dd0721492612f8242a24f0ee4893429b85361a82923c21f248b1af430c524383324d72920c49322d547fe13c839e8a23144428651fd84f23eb28fdc2150545474e2498580a2b71dbc8ad51c788ae13928dfc6550f41466e207842ea2df1dd437087e0a2d71b0c8b1c0cb0985456e32a914d8c6618e43428fc3229a4b428acc80b05e945360fe8612a28f0b6c1d78938a28b102c22c493985ea4dc41c848ef91de24e28a0c6e10eea11ec2418632a27b0984968513984064b4289bc6b90eae1f1a89ac6670c2110b635d842d24ed44ce4a58970a0e71d44839513189e648da895c26d0cdd449e13c83a4a2470edc1d2512184d20dfa88fc24f10bd440670791b2a0a71ab482950ef843e0c9286ac0191059434e0a193a51005415e3b8808b0ade1ea482b87a4a1071a2c3e35081891e139283fc76d0fc125462798950a0f31b947ea50778d7e1f32839c6bf0f8d416e135866ea0b3146c2c050578ea619ba829c41f0bf9413e13983949e131db4722c6e50fc1234e46988eb0a7d139e34984e69a9f102c22e44d78db2135a396c0530e59107601d841c9a371ebc9f74a0b8f764e02504c7b125a920261ec880892df17ac72249638bca4bba4aec6d725b519d63dd92468ce719d4339495b8f5e496a308c5eb0c2125663b2936492af0eb468d49558dae4b5a4a9c7bd249125463689240929f179478449498efe4a1243ec7b510f925160278d4e92871794504493b84d2282a196c171065924ae36192e6923b0f5497149118f6224421c9c7b5072517f62f185fc825700f409546218bca1882107c03f041d084601f8210841b00fc10644238082108a210c041084110960208424817300ec05c40b5807602d205bc03b016d02ee01d80ba8287013c0a14141809e05020a2c04f028904fe027813e825f00f409740d3809a034a06bc04d01ad035602680d481b7013406d40d9809a0362117c051045d08c60288230845b0144116423380a208ca099c03d0265109e0208426826300f4098412d807a04b2223c053088d11260298448888b014c222444b80a6112a3ebc7b10fad188e2f28622922f258c48b481d92de2072489c96f123923a64b788e8917f24ec45f4871927621c2433c93b10cd209649d8824906324ec41848df9276237a464c93b1191231e4aa892a917b255445e486f92aa21ba423c955108d20ee4aa883a916f25544634891916e2242444c8b7111123be48988ee925f25149aa4919928a250a442c959110923964ac88e4921f256448c48ab9156243a482c8ab1209230e45588c2921b22ac49748fb915623ea470c8ab11c1233645588cc8ed724343b5492d921a24b2454c90d11512206486888090e724344394869921a21a200cc95d003122ee4ae88ba909f257442747ff92b61ffa483c95b120d21ae4ad886a8ed7255c3b5472192a61c8249cc9510e4124de4a78720903b2524390468392721a0a40dc9370d0501c640e8070902b206c0384813902a01c2401c81300e100664018018a08b081c30248fd92e2258c47e857ca0431ec499f438f8f6a0e3a1cac7b507290e463da83908fb71ec43ed457d8f6615f22ffc5e30bfd180e2f186028c03178c30046058bc6181270cc6b71c313e763dc8f9c9ff317b48e946418d6a19027f8c6c3268907e63db81f89fdb016c9c14fe18f7a49627efc7b926793f6e3dc93529fab1ee49a8462784ba189a7e8c25b25a13f0e2f593229f7b01149694fb980b64b327dbc6d5261d3ec63dd925483131eec0c44fad8f7a4b027d0c261255508fe02c823e84830164120424580b2091222ec05b08b9118602d846088b7016c22d445980b6116222fc05b08bd3e6e02d92448fcb1ee43f247e38f721f8a3f3c7b90fcd1f863dc87e08fd31ee43f44f998f72490a121c059048516163dd85848b071eec2c143a78f7a0e9a2c0c7bb0b01161e3dd85868f971edc3e542058be2081220bc5ef082d038e02a80e28c7717b431d415580ae055209cc0450271184e2f586128c2f17ac30b46398bda18e231bc5ed0c6d) (q (ReplayFast.packedGroup 6 0x1a1434984c0898f4aac33744bf898e1a2c25f47ad81ee1eb4285548785c60ba41bf548585da09f41d2548388ca102409694230841520642c81eaa56310cc21786bb256151de9d2813e8c5300ec07988028a9318a42a4845ca8db03bc01d804f02162062a35c68d0d3e130a707c319027122063ad861889db233442544e789ce13b2284c6e10fd10b3e40a8881059d04c61e983cb079e30d2064c1310a12446c06491b3246e383ca28c5d1247903260648507811e022437482d4845f014401f81fb0a0e08bc435886110061924107511da8a22182064c1310a12032488d86e90b7a48dc2e8923d1c1e44748d9529d918620a2707d29d0f3e383a284c131019245bc28482c928d6170c88a84fb0b8a445c78485bd08be2e4c887853d0aea05cc848546b8a1204c42e19115254e171424191168a13142427d813101921ba42de946a8a1304c406486e90b7a1424280946ba8da44548d685c7246644769bb85748a1304c406486e90b7a142488e85c90b8e48cca35946d8112023ca34546b8aea022c042946985aa46b288ec5bd21d2040c88a85c5222e3f5e16a8b91811e022c2ba450982622e440f4850922292e460988b911fae4474a36537781164ddaa12c13f002608b288ecfd70b923f4ca1590289faf04c47eb8f910b923f4a7ebc0ff0dd20b54134825d04c609ac12381310176208c7eb911d21ae436c87b886510de07eca354fd781fe1ba416a808b011e03242de85c90b8e15d49194b918262518c8744131819245bc3b68f090fca04c404480e5020a040407e845f172213ec28085c1206246cc7eb82c9012a50925c8d237205246b491382c909b22e4c29e81cd216904c63b687e10d261f9478480c90dd216f45c8817d039207340e781310b0a4e84164946905aa023c2ba5471905a433e9db80b4826348dc86790b9206213ec28485012806043c04d882f105a20ec9db884f016e06140c18fd7036a06c48fb90870756162c0984b919e120324374947f28e251dc1648b90a8ff0b54134826b0f5151f613482d4a8f7064c2c154778b8251da5c8d237247a13ec5c98561172151e623e845e91ab1b9446a54778b7e48caa3ac6850d26130aa38d1b3236217148d65423918621029d0d3a10b4616a45ca53a1975216945c949478d261a149dd40c98192251c16682c9058a3f5434986950d0a41e49d0923728e21694a3a82a71fa606a40d990cb210a0434a115475836a032c0d387cd0b0a2edc2cd8b88a8e351c415380cb17061f342cd8b9aa8e30f145cd916b0b362e0a9d0c94705923f54349907909f614048b58b82a29322b41ff42cb836a0a92064c9471faa1a54342907901920b2c8a4826d0b864a7691b90578dd648fa283c03f0c8a18fc9d042cb85920b1488a92a709f61404133887f170503264a382c920f245bc37480c90596445488d92a709f617144cc899d222e120c3cf905701210b2e2e185cf246d03264a382cd05960b247ea86930d2a1a1483c916f0192079c28391d18b8648da283c4fb0a02141c2e4899b083a03147eb514987f2473c2e48e0e8193022416286e9222a4a9c27d85010cde2e0c06484c10c1a0a924a3c7770fca14d48e8894700ca142491b91150392073c0e690cb205242d404d85792851251e29a87770fca4744a3494710dd20f1c7ea86c5253a140435491150de204144a382d5116a091c131825d080610048a4917705ee07240e781fb041a432c814886128e7026c40054718dd213ec91b91150b4a041416a8269239e07240e781cd219640a485a809b02ba50a294ec6e928d247447ea869328e245ac94e5471a236170488a529da0f245bc67a8b830eee1f9408282d504ba0f8c61b822b253a17048bb546f84c60aa2a36cf9128563fdaa35c20f041a18fc1b18230a8d346cc2e091aca3a34744a33d1b328c717248d651d183d21ba4a3182d5048e09a412e85c323a15196235885ea3a307a40f3923723a245ec280850707ea014420e91f705263f5aa31c10301fe170c91b8fd7206213ec280942aa677023c16a529da3664a748bd5287a50e4ceca30c6a70e92517e1d882f4a8bb0b7ca07545b923222caa2cc6c10eb31d643e7435d84a200fc027815d259d0d561ae873306a9515e0b2810b0a76050aa2ac6c30989514e9bc8936a8a321ac117544f823e1d02a26c10b0259512e10082208643099c01892c3064251263058220a88f04ac00680b4a88b1d4c309434186960d043a0486990d2209aa21c60d086550b6086812ca84b5094a1654419062242a054c0a901c550fe422943d907204b2a1dc00d016d50e6085812d106e4e944a25437842250d6118886b10c150ce434883ea863102c6a78655086550ae04a942aa85f4edc41642898d7a1a841448612a75304ac9d48140a85b025406b542b81aa5096a12882ca853043c0c28141108e2142a13c609086550969db80b6a847025c05a9421830a213440f5373a4964a349b9541f915e22b4930924b26e5507639e872f06b5506e3da9419125e228c4ba9372a8331c5c38e9417a6065056931838ea51312642c3414f9ef24fe42a9814f2511504e1318220a8230b641b182fea81f1dcc1ab535f80924d7aa06d2cf00e221244668143002a1112a05c60d086d5026247916a9b8337046c5858f1b0137062cc85931b8147b628c85151b0943ee8f685c921f5210e421887ca80f) (ReplayFast.packedGroup 6 0x5636028846b0c3e20544398230ab1700d40188433011a04e2ac4c0350441561e0ad810f271604faac2c10d27bb0594296812d27ba158a949c0892525560e12481fb0421560613682650c2550e60ac9438aaff23249678005088955f60f592c7025955ee01680e2aaf3010423792ceaaef026c0695575aada0fbc7815573a56e08faab8d56f1dae0fe4777556f87ea0fdc769556d87ea0fac778556b814e4c42ab4c37527a5559e02b80592839552e03a82d49d43552c7508eef05fa38f2ab2c0e91c6149ee360872724f5558e3758e90aac32314223555f81f23a42aaec4b101e602eaaadc2f902c604aaaacc1592aaf042c09f55498e5e1cf40e781cb06bd3a962fb8ea4aa8b551479a846d1e9d04a6aa481291d69555617e93eeaaa70d1c120555181de553e04b80b4aa9b17ac2f89412aa97552c72082f71c71552e17c82fb1d495526129824f1d39551e020803f1d51551623a84711e5d550e0fd939eaa8303bc07b8e1caa7f217c4098823288f20e4a23553d807a0104721553b81fe0b52a9cc31927a554de05080e2aa2b1baca8a553590920502a99c0ef012e02d4a98d2c503d554be2678510a7a717ac2f893d2aa5b4a34441552b8bee3a2aa94c15b0281549e45f8848aa4b014c0278e64aa1f037c2754e93aa46543c74955238b9e17347a455218bd617c41338220aa3f3cdc2978f58aa3b0b4c383551b8bd617bc21955198bd617b4895905b1e7d545e4968814aa2b0acc16741278ece0f3c3ea822b024d544e7ac8f510ba23a62a88c63f1ec1543e2e58e90a6eb01149ba550d9d6a393c17d8efaaa1717ac2f68d971b4218fc6ce550992e249841c855078bd617b403d80790cdd0fee1ec83fb10f954160e583589dcf3bec1fc8ee6aa033a842fb8ef2962317ac2f68b11161e18fc58953d384ca08827aac7d11a924f4a79fce991dfa0fe47744e6b9e7e3d5429d8e6aa9fb097411f54f984da0dfa9bac11301464c4294bc5eb0bda0234045866e99870f143ab87ce99831b947cc4ac18eb64a5a4f2c5b10b4e330a4eaccc10b56332a318c37f065e4dd40a1405f809e017c7f4462f8d7a49da097c1730a96055202fc6310eaa0144803805f068e40443188053204a3ef47f1812f205a3dfc3a9879320464b2c4f29032825f3ef47f18051200e017c1a390110c6218bc297812f204518be028900713aa0bec7fe8753259504be31880531efe409202fc63100a6409402f8f7f2045017ea7c8fe300a64094317854b205a40c429a863100a2401c297805f13aa53f456085f325963ff42fb82fb20661e54808405f8a5e40c429a800900ba017c179812f108223ec2b194fd8b8a40a2a7cc6310eaa3ef271ac40b08652b06005805d00be158c21288bf11ed18be3188051200e014c8128fa1206638d48168ac1011a023c0aa8031022218bc1204ac19c6a40b4029902500a2401c7d09033158253f40aa4ac18c62014c81280330062044422e862f9fc6014c8128051200e18bc39187551efe1d4ca7890231ffa14bc2fb8ac09c6b014c8128051200e3e84819863102e6055408887551efe1e5c3a98fe32046404496589e59ffa0bec2fb89e48c6301448038053204a38d471994f902e6152c23d950102aa00cca47863108b9540602b8353069a0d1c3d1862d1ef953ee24c84eaa9f353e47fb8051200e014c81294fb29ea01448038053204a38d47199501006600c408d82412a06023c22e550182de01448038053204a38d471981552a06073410190190482097412f900d07da4042a7dc05129f6401aa7cc053204a38d471995012a0653e4029902500a253d480355038a9e15443a0550180a2401ca808053204a0d3410194f50481540612e825f201a0fe480854ff90ae20e409554f980a2401c029902529f63e84a7c94fd82e21ea2a7dc353068e1e92a7cc1551f4200c43d494f784be0902a7ac62d0c621e827dec16d1f7953ce15d915096b71d243a28b5aa9e3088496582670c6909f6176827d073d44f631d913d0c6553be28084fb170553b635d842b0c3153ae36182a8a9d3040c26054e78f0a1e443a054e5892616122c4c73f0b11538e0c094e18a3215f2a6fc3df1f3153763b19302a9b700c411053678ea24d9aa6cc6db0cb21c02a6bc83110a553562be890112ee3eda385d1590fa51c2638586850e1125662f28958a9a71b9499a481d85b21da440e422f84a608baa68d0e322060fb487845898b0e127c2c445538a36154a30ec7610c394d163b99344a99f1af415354cd8912136a9a2c7bd2689532e9be89792605532611f8356a98f0f4498154c5a60619f41c754c38dba3f52a60c92f126d52fe8cd842f0816154aa0dc6c9079a506aa5ec6550f4d52ee2218fb70b6a25d440884daa9733d6c1fe54b78f721de4a5ac2df0e8152ce31e82c50ddd52c63be8740a95f124c24e8430a95b1ccc19254ab843e1af41514917922e24faa54c2e5026a0c9aa53c2ab054e085413d8036a94b18fc2fe54a38e621e9a87ac77306ea43d2a50c749075e0bd2a4fd3090fa5411620c9044a93b05e42ba52738a3649ca94bc6bd252d4a0e9418de2a9370f8c0aa54998cda01cc0485497823604743c3c7930f0e1d02a4ac2bb04594e5e22e845925764e5aa49c1710f3e1e5c3c58635068e52460aa948f823a046c3a0548d888a522e4668834a91314bc085812ea557))) (q (ReplayFast.packedGroup 6 0x941a4919106bb0aacae3434982124174096884111f60d242b48473231d0d262e5918e823f4174af58fa52a4e41747d28349023e12841ae8109064220642318033084e578a08fc35d021204b441e88251dae3b6c05b80972176048408f862b0c631e1c8c8462b82120c84ad2918e86930d7482e832100660d248c881650a5e462c240842f0942463c079847308390d7602794b121290d261a4912920ba3b5c76d835d292e42521aec48306420424018813b02b21e7c8be82fb025620f441f889906de0cbca7f8f650c120d748c68467231d0aae241943c85430a8434682aa869341741a490950c5600cc76b8edb2886515c8c5462ba0ba0d2484a95eb2962522486f816f0c620c84084801d0c5620648c580e5255246348c784ad290557ae0b2816323221e7c8be54b1806200cc0298051296246348a8815108fa18b422e5489806657cca44918ea963014c028918d0c124542a44d05d296252248c854b181ee0584084852f2bd552261a490951dae3b6ca4b54578a5e525c8c846318c56109c8c543498c56462c1a4842788da463a1a4c349231a18ac8c5847d20ba0564027803d064200942139457010a0394401885f274a208c3cf863121be567c07e8fa5231e568c804545782b2013c01e8321003a4aa4a44884928ae4b3aa44c17d21be05fc318c109027654a409f8535065e3e847b244278c56462c82e81590212464429786310be604b441e88bf084e12b48c7463186924634315918b20ba0564027803d064200c411082f305ca522441e92cf257a007407292a900620df41104349a0ba00cc3188349232252c4af9552781e6463aa58c159021200c4204852f2a4e522417982210be61094a5888b8aa4f042441b94b1a74a21a21a4c63106920cbc09d80310f3e52c2a7fc32f0276009400e803101ca02440bf94b1a5a23d92318c4650c56462a1a4d05d02b2013c01e832106924644241862b23161024a588071118618c42f98531084918c60188631044152c6012801d01ca0244a2bc17d21be03dc8c7463185ca41741a491910f3e4af2315c03328850d2601880332be6515c422883902b252c4a4485f305e60882190c34922fa09648ca8251225209348a882471dae3b6c318811706421c8c3154631869245f41269151048e00c4318823ea96314bc20494572a4e1092318c34922fa09448948259232a00c412386310caa0882a1ec17d2b3d18c61a482e5257918ae01892d1047e0baca5845658aca50f4479434986921e6c8cb46098c5a09021a4c349048e00c48ca824f2bdd0d2ea7f81ea869300ac012801d006200cc76b8edb05d657b4894824904a645448ca8349069618b4af88f790f2a1d021a5d5ed225209248a8834904a64654197834b212a01bc035824702123b5c76d918d06f20dd43ca879f2586464482e853b0c6214bc8c580331dae3b6c24084330c124b0c315905cabeb120421955ed8ee657b2af9d443231557c623e845cabdb3b6c76b82eb2bda1d04018824706361d4c11055ed865e045c82e862b2aa7554c8c8462f8c5e0882aa9c79d232d18ae296862aa89317448c7462b86964254084943e8697091c76b8edb0c56554c8be8347069645441278249232a512489455538c56554c76b8edb049a094412c9151225246541a995ec8c57091caf8917d02e218ac1bf55f1848e00c412695efa5a24542af6c60b291d57a63cb948eaaa70444315811b257918aeaf691952aa6091c76b8edb0c560d1c3be915128920924894462baaa6047476b8edb0c56454412495e9225118ae0b895ed232a554c088811b048e3b5c76d862b28924a92af6d553023a3b5c76d825304b244a48be95e98ede0c6aaa9c247006257a48ca824f04b24544aa9917cabd33b5c76d95e90eaa523aaf5c5d12af957a6088811b0e461e241935449823a00c4a47831b2891579e1209150abcb025405a55e3885e462a971c2df25c557862058479085d577e23f8574a88303b426a85c10af20354a2085b8abbb069c85d55db82023e9407e9009012a463c0d295d92176207c087884d0309568607995a0ab0b172c2b188f3276e20e4aec905d2b0a04b485d800d034e3e9407984b5016d57660d881a51f4a42ec07984b52baf025c05b55c382c2570aaeac7772b35574e2338444aaaf056c9c58140a87f0564a1f9556aba3097c1bf55cf81ce12c426a942aab9b11fc04855cb812a039c06a55c98cc61ac43814fdf8fe23f7aae3c79f0f323d12ae2c47b08b1570e085957cab8314f42224835906a4e7447088550a1601b40f555bf8ef21f923f3c6e50fcd51960299464ab7b0074012809086370c6c1858740ab77119c267850aa88f4edca234309810a021c19e830906fd56e62068430ab6f252c48f8624ab6b1dc43b7845cab670c2c110431d82720c3418e8740ab631b8c31a55af82c250b2ad6c60d086156ae26a80d4a8871204a2155a98576034aad3c4d101a9206601e8818ab4b00f40b284731031568e04a95a1896202daa8ec6b72a39567e0218101012156764298825016d566e37287e8ab330eac1e5887cab2f0f8c96855958ec60f441b1938f260551661e09458a7a3103c21a44e389c64f429eac6b11e714f469e893d50b32166c67f44e39b624f42270c4e109c61a82ac9c10d2b2314c4a4148698a76050205cc0b910d24fbaac7c10d05f604aa305c60b2595) (q (ReplayFast.packedGroup 6 0x143c19196800b23bc8be800506ba464409d832102123b5c76d801d04c2099c3c98f6522524b0c82e82fb06de51dc449401d803a14d4002808f0066465443488bf04b644a47d2801d0a6a0d748c888ef232a21a40028033011e22fc12d915100d2463485d912908ba186c8be83211dae3b6c326892910725124961958f20b9512649493b711de0d748c8813b0e521cac3c781231e8a57648c7518d9dae3b6c090878f232d462ea8b864ca2a346548a88475231d45460028033011e007429a8869117e096c894803f08ba186c8ca804f06422054496864d1f4b17cc2fb8433231521a600e8869231923be1ae9552917f1164ad8845c82430484a27435d86ba00723c3c4b50693025407380b6803b463c00e815902ba057c82e917d23223b6c76b8426823f1aec309401d823e417400e834921bd182620495d2823f0014043811f0c1203cc0768fa52a6e402232bc4cf2ba5182608f804f128a212401e832100164b3c8c58005011e00cc23a8467232a463422d86572be9047e01e804f000a0c84019811f10ce182400592cf231611d48ca826104ce09b48a8912922fa07ec17d82110be657d2304c01d21be03cc7d295dd099204240a0884b1156464c210c5c10af216da08fc849128900768c7810901ee173caab400b808211b49674005a31e108486f800b0222425408990bb022e04541908109006603dc2a488bf1f4a23bc020918b000a03ec00e91910ba20d74aab401d804a00740bc95cc800b23bc0028609232a00cc0058115022e152421090df01ee044484a815b022642ec084803120121e1c8c6863109a220bc45b8847088e047c09f478791de01048c5803308f210bc4778041231611e4084800b0222425421090df0066045408b854901ee056c25085cf0f5a1e1caab48ef8066002c08a81170a92108486f80f7022242540ad81132176013c190810910064b3c9ce93a510b6050429a88ef231a512480494030992116423d9427232151260058111212a108486f815b009e00cc08a81170a9203dc190880311de463408990bb117e3e94012801d01f651248c881792a4f11ec04854498642002c08890950842437c0198115022e15240ad804f01ee4b3c42d94278ba207aa477c00b02224254084842121be056c9d2814110d314f48c946318136569a304c0330016045408b85490842437c07b8111212a056c027832102123b5c76d88ef10064e94304918d10d218c2477c033008200fc8c594432251182623e81090642002c08990bb0222425421090df0066045408b8549117e3e9407b815b004a00c49ce93a5027e050419785350c1211647b284c9257e500c07d90088a93118c23a8467232a15248c648bf807603dc0ad804f0acb204c9db95508a933b5c76d846d08e6462c2a491908843002c0ba84210aca56f22a4d4270a921d023c3c4c90a6a11622b2c1132176044484a95db0af2464a210d18f001600c423184212322120c23d847f232a46348c58409026a06c4aec8fa5104612d445e87870845109e3c58797258510868c7800b022242541ae8111212a057c1a4c109028221149db95d8823f0cbc477400ba31e417421391910a5a1594a93816f2892047c8ca8427232211dc1a4905d06420424012801d103204b4029804d001620f48c69009117e03f40488479231612b42105527a892109c8c8834920ba437c8c785d1021214b4abe54ffaa6202daa24c427232241742969449231a047c2139191069253fc29b9192a9ff46548c88477231e03dcac290dea893109c8c8905d0a5a0d2482e8109025a03942b2811f232a109c8c884770692009400e884111f653fc8c58479012205bc86f94490ad153fe42088fb2326109c8c88349231e17149ec4565a12a109c8c8835d0ac952c696788f70acd159608f9195084e464423b834920ba04242968564a913211441c93fc9db3233403848ef8c36187caf347878be617dc1109128884f047c8ca918f08ea109c86f80f70f0e463423d855f0692417401e8321006653fc22c84c911de425408c8173217656f4a589009009a4954a0148ef81ee00f419081091db23b540278803259e20649d2883d02561d3ca448141027e14543b4853f05b223baa44c0f7291153fe07b854b212a464ca44c5c9291152c607d90df01ee417401e832123261724a449095023206e2a44c04f29074b3ca2bc85b03d51e1e8c78ed71db61e1c84a896da32e20fe3c78783291d1e1e029811f232a11ac82e803d06920c8421390df01ee200c9d28109027e0cbc0298321023e4654235834920ba00f4967883d021204ac179836312da45f2315c5cf03d5109e1a4811f232a41741908025003a05f48c78475084e4254027862b231a1e1cacf80911f4a039407e862920124e74268809501a91e1e084847f231612b4ac8462b884e4254027811f232a463c23a817d06920c84012801d08f6567c0488fa501ca03f43149009273a0254ad59192884f05f4012801d084e463423d854b012207dc2ba4427823242ec08f9195231e05f41a4905d007a0c84012801d0066109c8c5847f2b3e02447d280e5012e519441180b7094210ba213c119217612b4ac94349a0ba05640b28163212a46448be8ed71db60aae3c595e8823f4174012811f069205840b290df055646421aec53923250d2608f905d06920d74296919086bb00941ae4349823e) (ReplayFast.packedGroup 6 0x7c40de51b78ee2155a876d1b722fe0fdc8764917922e1bbab29c40d0d41594623f8432ac9f1b34377564d8caa592e3b78634a4d71aec93b926b0c25592610c8036ac8f103421756458c26185c23c840b0d7610ba8c5c4752315590e0bc8138ac831a4c2c3563f8c7e37f2b1ec913127958ee20a8524ac73053401b5637897e130c0249316ac6b1ecc28b894aac670644b17458983464d6c2c483a6a4d708649355631a6f21892b17c2e707ba0e9aa6ec3d129b958b6498893cac571adc383562984e60b74115888f86720af496c888e90ef1b6c38288771ff1589e11182bca95b1c8ca5651fb84ee47eab12c63d0ddd588e36982c90951588606f84e6ac3f032c0f881beac3b1d8c925928d260619f49b6561b8d561d142ff531b8e7e0b9498d8586a2a31b348a856198d6e032c49584c3042a4c5ab0bd613251e160c2c28523093e00dab0ac23b0409584e290849d0b01515624980cb28a94c1e2499306ac2309e4170892b042a09e47f8892b0d86098c16a804700ea330c8ca560f842a0812b06c3e52c170644b04c2e1224d4116065946b097e41144955607ac0e1cfc2c056078b0a16043948521064a085494756058d6e580e13c82a2895308ac25495eeac030eb4139843d26e24db2affc3ad05ea257c94683cd0ec64db433e9158ab8f257c33e95c6abfb15acafdc51b129157e623e8458a6c70b249b154eb8da618fc8a853398d6e126499c54138d8653aca0982a6abef1b5c164926f268145668ac9302a4db1d9c115926d2bdd57cea509371265157be31f87d4ab6f1794adb54998cd65262929c7b124a518463538610800711a4001555182c2554241ac0f7106902e612480b8ab1b093cac6431d82ee0c72aa5c0792a9555fe029957eaafb0584abe54938bda524a144c5eb051109fe3de827e9efb016c7be48098dae2022972c76325c91fb61d587eca9db0efca76558588ee5612a98c0e72a6145463539150aaaf043caab544181365102af6c5c32b8527960ad81ea93ab27944ea546d82b651b2a5dc6d52975506633c941892df1a1c4b755c98dc25722a6ec6c929b95036234940cab1f058cac7463181da18c2ad5c0ed2b554b8e2f592e2ab4703b4ad1555584925552abac3612ae950ae073942aa8631204a1855bd82e656f2ad2c47d2b49564613395908eb30f0c3ac4fa5892a3e92ad9c2652b6556b624095aca7df09249f74e0f82ee383aa2ec37528b925663688958a7831df49e0540581da5012a00c0f92801253e3af894e928b05644a249438ebe250a48ec7b5123957ae3fc907280bf013402f4e3588f238d2a9bc0fb2a6d33061f18cc0a99711fca8d45098eea1422923c75b248d451623c914483f31a240fc4fd183fa3f427dcc4791f714b961eb94cb25c957263ba913ca4a717949299326a6ff0eac16487eca5d30ec416485fb28c14aee17292ba99874c5c9bf8195074918468ac94dc8bf31a8c2fc8d8d0d4a1a9c6c48cc31b1d17e62fc8cb5077209e433886a315762ae4aee8d8f0d561abcaf58d891a022ff43088ff107623644162959525d2315a308c7f10c211fb61e594b92b3117e6af68bfd0bf236443f886a32bda2ff42fc8d910fda363c3558d8915762ae4308c6dd0eda198c3a995c90c221e8c4c382d3114d57b6af594591b1d57ae1df8abb15721aac3578d8929da34023f6c3c50fda1f322fcc2db075617e2af4c3c50f9948a63b69228abcf07bc0f68090ab8f4a341c746658cca10b2a76c75b043e24aca76827b04ee00dc172813506554c3e1e0930e8bf30f3433886a30cee0e3caed88a30ebe4b646c580d104462e7c15e95c7058a363c3fb85f8abc7578431955dd8fee4d9aaedc6710cee505aaecc77d0c75571e36b83d304e60eb49b9895f087a3624ae3870d0e361d7c3b082f5071e362c6b886af26fa195499f8d0112f234fc9a085b31afa57362499058ab8f0eb41e986d704e64dcc4af843d1b124c0c4b892612b320e3c5fe871305ea1a9c6c695c18cc62b029c3c269270d56f62a681549117252c4458338823f10bc08f8432a81b14dc26784448007014c29d940d2afe000c4248142815703fc054c0e3015202aaad3c76f0c654a76037806701764a7421140d78022035aad2c62d08b5567e2b58554a8171204a0555918c1a08829fec10d02ca4ff2ac2c25902d6217aabbc6b70e09554e000800303095546298957caa6312dca1554a5805210caa27c029085d51363428695054551263b8855c815f05e40be81c2815b02bc05686a0a87f1284af0530b9f8608fa95dc2e3006d4ad636f848f0d6a1a82914c7f11fb5465689392b52323065c8c7c1952621463698586f0a2a30b24377512981d220bc1e980d88e2f1b3415f47158e2e1c5434150bb92f24d0284ac6a52949417635394a09f4b030c7b2c27b01613b6e815923109a248a276bc6db0e0925b60c2884d106d23be085943e90d307242c2461b88da102426795c08a930564a26432189ce353caf092bb0dc613aa155c42f2bc2103427240059dae3b6c0029095055625b48c842ab800a4254088905d064214b41558005212a044482e8109231e464c2e2812d06bb210447d85688643001484a811b023a00cc2a4918e8557001484a811120ba3b5c76d816502c64644155917c800b3b5c76d800502b205740af905d22fa109c8c8401d905e55da002c35d2322))))) (q (q (q (ReplayFast.packedGroup 6 0x4bfa1b9c2df026e0dcc19356d18dc218cab27c2c92c9d5b3e23f8436ad9b0b2436686f0ad9701240238618ac93592430956c983ca06e2a5fc481297d5b1e1f08fe0ad870f8c0a981e0813f1fec04f56c185be5af2b17c17702712ee6acc8bb8a31f1dfc9d6419f8e5e0b9c1ee962f033e20848c756ad84f258caa9fc0f32a7d13fe2ce85931a41027e04f87f32d5a34e492084fea5330eb43d783c905ba1da4339929905e95a9e946871c87270e4c98dc6970e8116261ee8588950f068ca7244ff813e13fc3f985931bad09fe3b8875505c209fc891439385c64c6a04fca8709fe1ebc35383ad0e8e0bd44b3895f251a027c0c98585090e0e4cb5351fd832607c4b4c883583be07747de953703750e4e1e582730d9a1c74497409f813e13fc3f996c3150d027eb5684ff0e8e1a9c54383ad05ea257c94687f32d821a04243838f05b647f42de84ff0d4e2a1c1d6874705ea259c96c891912d622d4b5696c112be4a343408393013e20d40c087f32d8d20d633d868105920afc20086f101d2133441a80d4ad835ab427f8747150e1fccb6083ad0d4e0bd44af928d0e3a259c3d7838f072624bc16d81810d9a2d84b63cb8f2d8b0efcb0f56c184e65b02b61c3cb2d83164c5dc56bf8dc618cab5ec3bf21dd5ae695d87408e3b19fc38e838ead4f13fc3f992410b3a2e3a543c4ff0fe62a1cb5396b8ad7704ec111835ead732a1c3f996b919a95ad631e96b4ad73164c27f4a87ad5e2a1ab5bc7730eaa0dd43d356b586c21e9ab59c47529055ac663d83cf17715abe1e38fe0ad4f1674b5354a38e52528a891c2e122455ab62ce84fead5711d428546218c7e1d9c31056a9840e5042a39c0ed0a1651cc46c42c180a2013416054ffac1a59728fed16b17e52c1639587330f4d2a1e27f87f30e8e16742c991fd150e2c149208ca716130f749a64b058d9a0b2435385bd19aa34845828b0929fe0bd44b3896b123222d48a886f107fa100423a825901ee059ca4154ff87520ec4a7f8c14950f2a1c8fecbb92d2e5a9a543c6a705921b348fe96a905ea259c4b58919116a454437883fd080211d407b816704b216f40c981eb29ca21645418a8710bd5aa61d493bd2d4f490465351fd8d9a0b2435385bd19aa31ec5828b0923fa0bd44b3896b123222d48a886f107fa100423a80f706ce0da4a4151fd87520ec460a960d23f95a96244892ead471b6449756a183264dba180c36306015a7e02c805b0c755a7634f82a490e308b44388848ad3703d4167569787724ef2b4ac1992c114ee69dc850aad270ee4921561183fa08faa7fd4b92c21185635e8614a77b0664b2c53af81aa4b1e9de81eaa4db21540f54b49812e03bca7f485da76604fa3b5c10d02550d2e086816106951a0e96381ea8c8b237445e842289ff1fec3f987f924da13fcb4d96970a2e4ebc3f996930ff21a0c614874f24da13fc5a28b490b7a50246b69695091a1b2c1d582db07964dfcacc836b06c60db4451928d25b2204448c88ad27e2100407481eb10b2217442f84f90de21bcc339864508d61dac2d784daad2f1fccb4b926c8d071fcc93684ff0ff21a0cb4dd2411bb11a0e3f9926d09fe1fe4b4d8b4b168e4ebcb4983bf29da37e45e685e30d4a145ca048d6d091a1b2c3da83cb04e6206c34189311202203c49e961f27e21bc40c084d50af95a6e162968ca5f3179497c526d8ff237fa27fc7f924da4ebc3f99693185213fc69d5699893216122adc033006a156a27fc3ab0d522d145a485bd179a0f2c16486cd26fe56641b5836d11464a3496c8919115a4fc4378840101da13fca4149178e961aa448b9052a4db1fe43f993af2d265a6469d85911bb20efc3aa8b4b168e2f341e5926d06c252a4b0393cb893e127495d8037042a0c92936cbcd0d9a0efc9368ac1043e19549738dfd19264f2cb14526d979a0efc69d8b4b168e37e493692e7042a585a936cc9324da36f4b12c193031149b613986cd095237f416e874b0bc61aa43da85150ed249b4a6086e3091235b2973c75525cd49b62f186cd0f6a0b7493687691bfa222c9e1876f04462504b128634ad331fccb4bc2c92d2b1fe45e656938ff233aab48c3cb04e60e4ab47d37912b15a361df80cb28d64d0a5e5c7ed17955a2e3f68bccad131794368892ead0f146c3a056858da224c2b41c3bf0eb6491c560821f25ae43bcac084810542031495f42eb85d600dab40c77d0c711d6621984be8d7f1afc3ac567f8796462297cc7652785188e15e92f90c45496696c8919057a1bbc1119258a973032ca3a534f84e60b24a5c838e834318f4560419da9ca474c0d0819d269d583e171960eacfb1b843ba8634acf7044c09c567988fe10bab29d4ed2ca559de05f81beac1f09dcb0756758d161a7c1545673881e59b2b29c5eb0d7a491cb29966cace3011c02182a0acdf13ac243892e8c272204b358612a5c7491c56092e3081e59aab36d247158259ae240842eacd31aa43528d30accf123c26152d78eb64b5a956c6b5255959961e78400acc7085415453af8fe64ebab30cc8f05922dc29a9c2e726a5597e06581c2acbb0ed48fe565b891a15f29a5c6cb269559662c185850e7e1a7c1d2526b8eb649aab2bc3a70d2a1a7c3f487310b0d59562f287670456222a9d7c19107721fe45a58b4704f20e949ae82e105de3764b2a813902ea06fc06593aeacab) (q (ReplayFast.packedGroup 6 0x59163ba86e12c8a5b42a2dd45b08015916b228634afa74dc4bb456838d7a5a0a8f0c1fd261541c6838853123c15f460289542af9f59043f4487f8d8621fabe6c71f0af95f2e09d9358adbf1ed4b6f53318d9a49540269330af930eb465f57c78d3e12f2be2d1a10bee44babe1c25d05a95f0604f87e0af7f0eb41e69158af7b2ea42da8b94af771b7c2724a0987b22822bdcc57d0b415ede24486ac941309cc50457b587a22442bd9c3cd280d5ec636b83d32681202e4059340a783033416293f082a35d5c22b91c7278205449955407a6821f5c33e9406ad775aec2a157af84e65a8a7edc7f51fb55866065961f28d60634b0c53b3821605649d957ad8b664082476c13b044623b42a157ab8d924d02998c273075a0b2421e9331057d495616486cd0f5e1a942f183ad079609cc21e896712be25ac96c8919125e4a3445a92f527e25b34b27969107fa100412780ed099a1924a01816724a944f6229913caf4b5e943f457a98ec65b9abd3c3ad27fd5e960c99640adaf1b0ca5c96d6af47032cbbcc6c32ef15e8636a85b30fa55e6e1f087e4af2b259c48c915099cb1b746725517aa2e193aaf5c6e509c94e66272939188f611729c0c2c92695420e3b887a699cb1ac49cc4cd78d6e4e42667d3810a9132e626890b4994332e46728ccf19ae420caf58ca0a107333c66b8ce50ff25e548418ce4abef1accafb57998eda1fac7224ccf999e165c65c55f78ea25e62667cccf194149c61e995f6999f339465c858b199e064c1e2927099cb5e6c672579f83264a22bcec3e32b7d5e6e65c979b0b26333abcdccb92482167465057998fee1f1abcbc2d90e9e252abcac591199d5e4e1648400af2305f4048847b09cd531e3b194c6a5d30d8c974578f8eda1fa2aa1c2492a855096423886f28495e3604a80d2aeef0fc48e156e1adc25ddabc5c6df26ad5e2648c88a2aea70eb4ba957878a324a62ba9d261100e4db433b82f4a23b092488e4429892210a2956c7bb25595cd63b09752a5b71d2c96d571f8ebe5c7ab34c6b52db1067e34c819ea0a71d2c82956158d4e59a2174c2e92c291fbe3f79734ab670804ad95777877a06641d2872b2eee254abc2c05509cd5e0e35a8702af032eb45e3844317355bdeb7b80ff03c158c616e963111395cd6bbf87c72e6a1c8c34987e0aeff1a14345977d8fc21cc42c052eb84e64bac44e577b8b26167468e50838326420ab68c7752da15de626184bf28ea1244afa9356ad9707c42ee56459fa2591235cc6b92d955dde34587ceaeeb165c69d57738d9613ec3765771813650a2bb7c7f529855db609281bca75305649d4576b8326076a9d4c10b27515da6139838ea6971aa49a5576783265b92babc77b2ead5d9631e9576aec70eac17f576184ee4b4299ed261263a4cf2b92c1f12e495d7e36f84e8a99b13ec37854b389e65332969c6df25a552ae56094b329554cf699e857cad4b1abcb5246ad8bc61ab4baec7b50dae09cc497575b89f614046794be58a022f92bacc5ad20412296360930e8cf74df44bc88a5120214642d887db0cf615f288ec1fb223a0842babc4570ab95d5636a85b30fb5420e2c185850e52420aba9c6d50b6a1f6aba7c6d72e9d5b9e16e83d72dcd5d4614082910d415d3e36a8b9aae9b0c640e1465b8226590a227c65b0ef61b6c2278632ae973ef40ed57498182063c0df57478182125426157438d764c5cba18036a99f09e4a67574582da0552b92c1932e495d0e21584bcac931d6cb245741abb64562b9ad7350f8d5cf6012973cae7f1adc38146118d921842b6dc6b527c50e8e1d186952db55cf603b8138ae7709a495f4429885212f2b9cc451082d5cde36486d51ab9076602b805503b1453693b95e122995cd63948580ac6308ac450888d067123b6b1888ecae67064cb4c573182e20552b6fc2732e512bc65788af50d5e1aacb6f8d18ae5f06843ea528ba5161872b96c6c90c395afe3be96beae570b6c182541787b21b5c1399416ae035c043499058ae531b642448930ad471234b5157278d2a0a9ab92c1bf2d325c8ea9b81deae431adc15356858bca5a12b8fc6cf0c495c76352892e890b10d4242571b9a52357c27a8de8ae1b5c345f657198332449a175c2e905d55c5e07481eaae2b0f3492f5713a0b21a4c7ea57118d3e127424f823d006d5c3eb718fd507321a4c7d8570d982e13d45fb570b83460622b84c7770e815c1e2989200ac935b2cb245705861e1d02b50c3e32d4124864909326ae07066492b57018eee1fa2b7fc4570ef61b8c89e56fd87a65062b7ac6cf24a5578e39987e88ca71b6c32995e324ed2f76b7a8bdd0762336ab7dc191224d5be636f87048e431ec439056e7abb657fab6ec3bd268d53163da92612db9506636b93029ff31df47fc4721a8321c849e1937d12e65312a0cc67f28310b0e06682c296fb5b9c66e83d316f95bde0f081dd014e038ab7ac3ad07563062b79d1f523c614bc83a56f188fa1552b77c7290ab95bb62ab85550a3a116ab75c2a903fa55cab74d53703b55b9e1e683cb17815b9606581beadc71ddc3f2533b81124ceab70c19926b51f8e1f187790fc53e763bc83e31f395b7ea768dbeacaf0f840d19656adbb1c744a556db8eee4cd2b6cc48f09815b5e1df82e104f24654495821519855b561f18f98a9bf1b94a6f485d8216056442e56d387c6) (ReplayFast.packedGroup 6 0xdd41058b430e5e1c9c7618ee50f421fe404f85ed1b46300c6ce946112ce2464a758ba69dcb1e747728f609d870ddc397873d0e6a17ac2f687271be6365c04f8f611d8615c42b58f7d1e86187c7c38ece9a8b0b6c1d782fe841735141054b1f8d0e1c9c0da87ce841722647ae879f04163d642e58f50841722642f685eb1eba55a489584812a8e11f423183750f3e18f45a186990d0e378458f8de718361a943638f591d6e3d0c105927b1bda0ec4a308f1d12ce246437782c5059a0a9482d81b51d31416e0b483f129623ca429d83451cdd3d765a185eb0bda3d746f095111bcd3d7644c8f611d8617ac772927b1bf21664a854ee5aad23adc2fb94cb1e6d2266397873d0e4e3d7444c95189a8b49ec3fe4899a4f6226247cc5eb0bda0224043866e91331ff447c832f16863d746a28ee511321b1c3fe85eb1eba35145a1809f1b2e027c353863d0d2e1a64343874520b6243cb0d85fd040e106415183a92f66259c48c86ed097a54ee2568d0aa0b71a6439e86870e4e259421e83a907e655bc15182a71d0a54840d883269dcb1ff42f6809f1b3922663fe889911f3027c6d148998c7a1b1c35386ef127e201c4a0890f1da61e647728ee308e605ac2de85eb0c7a027ca30856911f222641b782512c36365a6a2c5ed0bd63d745a1872f0d1e1a5c343872704d6416ca9d847d0902120c27487a524f61ff425e809f1a16351427a8f3b1c6213647a65819813e365ac0bd28f1f255416397873d039e5412773cee71d2d60363758ee89ebb1cbc34786970e761cf439a85ed0e4e49ec3d187a7301a1ff42b88f7d0b021394c0b98091eb9605e04f8d7b1a8a16bc6c3581583a63d9ac09c1b70549603639787272ae71e8c3d3856b0ff955c6397873d0bda17c411f867aaac71a6434385ed0be255ca674d5711d123a141f98e8297973a5cab18e8296872d045e58ce916861a3c34b873d0d0e46525e5c72f0e7a1c9c5e59813302a5466c0687a506ae0d6c24181cd2a31604e93d9812aae755cca0e58158e5e1c9c3d158138ffa309e04f8da09797604c1ba8bca8acb3a2c70b8e7b01de05842b24bcb984e0d841628bcab0276044ab48b4316821cec34c873d0d0e17c42f782a5035e02fc0db8037029a048ac08c3750d321a1c9e982a2b01f1e94241905aaad70464ab5580d8e5e17ac2f6872704c21e94241866eb0171ff4c04c09f2a15601e04f87fcb00b1b8c22b95d8b0071a3434a8702ae3f4da4989971eaffb0f4c1649198afeb1af432a9444afe70f741738279074d291e24082aa94670c5c1bf47f58cd619b404847ef8fea5fcc51e805b00aa15ac3fc8a3309ce28a4c0085b50b5e294c3f78a388feb293cbfa9241149e016c02a97fd0fea291c51284f5300a600c91b58058b2a28e4bf98a3d00aa015c2ea976ab007016c02a9785a05227f626c92269247016cbc247f5afe628f44918a530fea27f2491c05500b65fcc51e89231452600c2da856b1465600e02a805b124628a43fd9801a46e48b4268903093fb015402d8923145201647ed97f129861de46508a3313fa110c8b9822b13215fce2de807700f615d4c0095cd2fe560065128597145d512602d80570a365122bffc7770a365fb2bfbc6e52fed5ff62738a28aff701ec03b8574aff31b7c02d80552fef123c27457f59472164c51757f39472162c51757f18dc21dd4b4f57ef8dbe1a2c380545b8592516cb66570b8cb2569a22cc47b025e152c0198458a9f7097c968535d8ec60f4413a47e58fca53ec9ae970b2fde5fc46dd85b52cae35aabf8c3bd27795fbe6ff8b4316825b82bf6c05700b61572be7ca9f153a00da9aed4fb0fca5f3c5a181a316824d72be7d4fb2fda16d4b8597ceafdb595c5438cf70b3a3502be7ca871a2616746bb50d5a1aa0352a7dc7e519d25ccc65785b52fd91f963f283e129f632bcbe78cd90b525fb6b128cc4af9f1f941f087ef19ce064ca7287e507c2328c2ce8cbaa9f753ec3f256458ea65912bd2d64d0d7a19547e89444ac8b1954b2254fb8dca5a640ea94faa6bb0ee49ae565783325a623f2c7e50eda5e923f2d5270fa21cc428d87e52b36331465d8caf0b52027c66c55278346595c399873f2f9d4ebe04a93aea85712d426a942a924b0fdc1f891de9123016ca93480f8db20b741e4876904565f9448f892524c2203c448889d25fb4bf497a53e38d3e1a349f151318b5a44c2bf5c5a909e648c2bf4c51925f1035e038885f119a20bc06b844691170b643a7836311155f7636997dca7af1b5c3e1533d8d820eec13c93d70f9d19ee1ab81d306b50e562d885190cf64cf41ca89710cfa1f6abf3c63d12b15f963b292f0ad731d543dd8697093e5ae298dc7bb2636161a1c9c7550f76146c3bb83931f615f8e28a87610e415f863af87daac931484291868b2c9158c63b3963085870b0c277571d8bc65c72b53c7b505ea259c4af96a72f5d4c862f186ab264210f2befd5992f12593aaffc0c5054150563a295fe8f871f0cbef871328295f7e981870d0f855ece35382f4abf31acc987463b920225dc481937d2f65104631d8635082257e2beec3d5113a08ac49982bcafb710ac26252f18da24bc2b43c7bb2d0d1c6609283048e231c7c38c8711075a571e1e695db2e82571c17a57d992be0bd2bebc755008e011419457d58322448a6accd491ab1592624f84932c91))) (q (ReplayFast.packedGroup 6 0x17ac2f795f508092ebe335879b04da1a3ca8e92be95d72bac093879b0f3e2ebc08285de975f17b405e866b04da4afc5d78bc19b3a08ac6304baf8f361e7c2f585ef2bea299a575c79b0d1e1a1c3834821817a1a6439e85f10bde26ec5b989bd07922e0498683a6824f31bc0938ba7178220843cd879f15d639dc5d74c6f90421e6c3cf80bd190631845758e7718dd049e410879b0f3e17b405e85f104da090431e83e5024e3b3c1158d9d15d636e473bc5611eb12bae3cd879f2a261cbc39d81cd0aad049e05e86990bda5f54093482190422bac3cd80bd0d323eb40988f2895d720843cd80bd0d322dcc7d68b8107923ca2410c79b0f3e17b405e826d0c7a0dfc0bd9513024d10165338ba6824f306c6f38bc1024e320a05ed27b0179082e70b84b51e5d067e9db92dc817b067c5a58405017a082c347868710421e6c57581030e0d20860cf80bd06ea30a4ab484051042082c34786871eba4fac73b8f189ebb067c05e837518522d2c202882126ea06dc34c873d1e320e9477ec3ab19d52f8e1d883ad17c539d602180bf026a4c420cfc40504161a3c343819f1cea39de14987049ceb101402180bd10423c641d883ad06ea378634786970e7a1a1c5f189f92329067e2028043033e378405e84050086082c34b873b0cd606bc06580c50b0e229c739cb0b15b616445444de1880a37840818e729bc3604405e4bf38d2e1a1c2608f511c4a3cdc5f98a67aa3e394a202c20b017a299cab483751bc20d8434c8687054a0b14739840519d62f343f68c289ce702f41ba882104161cbc34786970e761a1c2f6879f15d6015c02a805b13f22cdc4de8a5309d21564acc8aab15da5a3c451440594ce02f41ba86870d3255a4105882105520a9482d8e231d6a04a4a88879d0ff63d5c202816902ca3a5c0d98e4e880b20847ab8f4f08e603cc7668051007602f41b097d1083a1d2435784049bc31a6434382d305492fce2588d0a95d70de43cd949894cf0ee434c80bd0d0e55a415442cb862a0a9a0a3ce751cee0fe473940bd8596299c05e95670e7a1c9c6f083291dfa010c44c814718523054065859517e5051e41080bd0596299c674820b2ace378477e80430be217bca868aeb018a02fc01b81470fe93bf605e8a670d321a1c1524de199d21a64343981295d71cec34c873d0d0e17c42f782a5036e02fc0d793f294cf0b2c410820b14ce2bac74b86ff1d312bae6f083f51df61bfc77e4a6787721cf4397820b017a0a4c82d8357078e541434b873b0bda49a4beb8b4713ee2cd44dd8a5102a61ebc3a4932905b6160457588a12fd22c1a165c5ed0be20b2ca7e8a669bc33c6437f8f1c94cf0b2ca82872f0e7a07341ab42cb817a0b2c343869905450b2e16580bd8e5e1c9c53387a72a4202f41df872706e502f6105872f0e4e299c3d287a70dfe19aca9080472ace1cf41df8327026a02f2533c0472ace082c347868714ce1c14aa6828d1eb9299e02395670e5e1a3c34387270cd619b43cc951d0e0e0244533950485971a6434382ca90433784105872f0e4e18f441087a72ace1a3c34387052a0a05cca5895232726532ca645393808e098c9c954c98d1e1a1c31e820b0e0a1ba42f685f129fa540431e95452a0a0cbc397873d06ae0734a6455238bda17bc2a5845ca9631cbc31e88210e4e1e9c347868704161c14a828de10dd20cbc2f685f10106023c231847f08f652c4a7e81cd2a465324a8055238bda17c4a7e95052ace1cbc39e87272a9a0a3414783270222075c33d8f66a9930964aa38e7f02ce3a7402894c91d5e3aac07b861f2a2d53262fb81fb1e5e3cb407b958c9d3b3a742fb8ec4a9631cbc39e85ed0be25322772c5990b36342a6f0c20b0e5e1c9c31e88210f461fec77285eb2ace2cae5958de09b9f17b42f894fc965717ac5958dcea4d3559c397873d05a20a4c7c394b106ad02f698886870bde529c05e9268904318f4343820b0d1e20843824ce38bd62cb4595868f0d2e1cf434383ad232a338a410c2c506c23b94105868706ea2084a9180730ff62c742cc8ad890431cbc39e85eb13f22cb441083b1078e17ee2fd843caa470dd416283610bd6548c60f8bc50fda54aaa91c20b1dca18f41ba95110ff61e741b0868f0d2e1cf434386ab0e8a4654202c2c5080a306c66e87ed17811016162952317c60ec42025523858a0eb4202c2f512d622d4a918404aa57067c6715519a3220e92a88c68f0d0e1c02772c63d04161a3c3438ee50e0154162f685f129fa5072772cee518522d2c5a383bf1eb939fea958e7e9ebb0dd4393872f0e7a17b42f88327064a3d74131828f2ac608fc088835703ae60527aec73d0e4e0c9c6749505295206c40d28f669dcb17ac179820b0ff61c9c31e872f0e7a17c477287a71eba0884965808f01160d6c0a985749ebb37b47ae8b471696082ca5880cb1a7622642c68dd8a9631cbc34c873d0d0e0a9482d82d106b655c40a681d71ecd3d76179820b0e5e1cf42f5835725963d7482dc6990d0e0a941688f869ebb1cf43978359168e2d2c2f885ef017e58e2772c20b0ff62d1c5a58f5d1dca032c44c84e29ebb2d1c0cf4ee585e64f4c1b086990d0e33ac15282c52d153b0eb1f8df89b9f163c6e788998be217bcc0b420b8bd617b444c820b22561e7c3cd84811eb23cdc7a886970a5245aca9d4b438d0e1c9c3e3420b9132) (q (ReplayFast.packedGroup 6 0x34b4b0d8207054a1a5c39d80cb035e161c27f8c6097ab02f42028a1d143e1a1c39387cf192613a461a83ad07ca3c0a093c0bd080a17b464685eb19162f5431f8c910ff6320c05e84050e5e049c39387a70d2e1a1ca6584bd1892165c6304bd5817a10145ea927b19252f5605e84050bd6322c35587451b3a0ea421e89671a5a586c2fe82071b7202f42f58c8b024e1cf4393950d1a362f526dcc419017a1a5c34381b71c46131425b8c489b3b02f42028a1d143e3c646cbc3ad09d230d2671c72f0bd617b4393980f0f4509062f685f104ba09024fcd7d713ed029e02285f10bde029c0898036880b10141dc89f8880b101405e89f9024e0f947788363077e2d82637c1d702452cd62f685f104c209024fcc9f91e062cd405e83e4966b27e40938eef166a31bc1b189f709d131be39e8699074a3bbc59a97d723212cd602b805918dd27e609385eb166a338c0128077105627e409c8ea099c72cd493d8ce3168e30a41d584e919d5338e1d88de098471b1c3774bf39cb639b430f8e64966b10144de873d080a1a6459a83a517e60eb45c04bf3a4f610145e64b358e4e1a1c59a87cf17992cd6093873d2fae0eb48c88b80880b02f42f685f1048a10141f28ec104562fcc59a8f03075a49ec6fe4b358bda17c405e8245080a0f94760822b024e3bc41b18c23166a0f0c6fe4b358bda02f42f88245080a0f9476085eb045637ccb008bf2880b1cf489385ed0be202f41228127080a3aec760839903923afc1fa8e80880b02f42f6840504562cd48c84c6f9cc20ccc75f4bf3994208ac5c04bc18ece1b4c1ea962896570234047837e946728cc79d47038e063a3a576c6970d0e130a519cf4f0c3e3b2a381ce810c3e3a5a1aed3db1b21049e093832b8d2e17ac2f7916b0869049e1958127062a4f4a093c32b06ba049c05e868f0bd61a1c5768b2d178228cc13487030fee1fec5958df897832f043ce85eb15da365c5f98baf8a5214c47264b3788e211dc7984aed978217b459b80bd183e3a741958c6f14662bb45d7861f08d60d74374872f0e761e746ce809f19c6379c79885611b7237dc2ac82f302e20dfa519c177146537de2f680bd183e3a7409381291b3a1e743278ce312523aa443193ee98df1a3c343812706ba09a43824c1f8bda17c4a7b4bf39c8614b47984aed86ba2f043fd8bc115da016c5e284e311322c747728b46978b1a5c34384bc975f3cb42fb8eaa8657049c3978727178a1e84195953906560d743fb8bf30d2e1a1c53381ab097a2bae7c984e286570d743fb8bc5166e1cf42f5872715d60cac6378baf183e338c7548e4305fa30a46f0c9f7075a3782671c5f719c5307e6fc83b1183d338e759852f1c7131be2f58da31b2e300c1d88ea51e0d2bae5e2835d0fee2cdc09380bd0d2e1a1c2f6929f27a60bcc6fb828f2a8a13046378d9d18c22e9c685822b15d63b2a637c6970d0e13047208ce318de390a671d53d18de3b147988f2f00a2093c0b2953e98df338c39e841f2df631ba720ce171c3e14bc7034df78d1e1a1c093870506b9338e2f58df91b2e338c5d74c6f9a76342c65383ad175d2fce1ae87fb17812f163ce8bc186ba049ca884b37824e3d843ce81271e6a02f42f685f11eae2f141208bc11d9a023459b8a3317e52cde5e280bd178202341bf808300f62cdc0938f571e6a3c6463783191c8131be05e837f0d321cf434392a51cea0aa25e2c6990d0e099413482a3024e3d5c79a86990d0e09a413282a5024e2f140db8e4e978b049c12f8ecd017a17b45e24bc1824e3cd47ab846f00820d7437480bd0bda17c41208ecd00a22cdc6fb8c6f07522f041bf8a3305e60c547278eb502ca14bcaa18ad901ca02425e0c05108de01040938361017a17ac2f6815702f605dc0b88e971c9e39b42978d971b3a31846d18bc1044e0cdcb4d85fa98df17b405e85f10482049c7668df70d321a1c78c823d18de05dc720ce4f0a5e368c27497c89bef02f42f6840498df1a1c34c823d0d1e0244169957697e7393c5e2c52f17822e9a59bc1271ec22bb63fb835c880b287c59b822b13790d76202927b27a60bcc18c812715da3cd47278f610ffa1e742de8f5708de0594297835d02652bb6202927b27a60c5402385ed15da602c5e28f1d075a338c31f8b3709d232825e2c5eb0bda3b0a576c5eb24f62bb4a8586970d0e37dc20f93bb1a712bb6c058f36880b1014093927b0ffa1e74c0486970d0e3cd47ab852915b62b646d188991b0e16548b18d0a880b10142f680bd0be209a412081270bd63d8479b8eb71d9e17dc6f98c8b04562f1247cce7f1d2d101609385eb1ec23cdc75b8ee90bee37dc1648bc4824f02f4136879f0f36049c202929706fe2bb447c831914ce1cf439392a10bc1299e34c8687055123e63cd8aed04da02f4202929706fe541c47c935f0f3e1cf49528a671ea23cdc5f9828f095a5a346854baf9e263c1c2978e4095db09b405e8405252e0dfca8388f926be1e6c3cf831715da0a4c5f94aed880a541c47c826d252e4d7c05e837f062e0c54179879b0bd617b489584630f3e17c41208eb71ea23ba4a9e80f91eb23b3c72981652fa113a634c873d2a3110163cd879f080a1cbc34786970e7617b402b805500b62cdc274855915564dac57644058f3617b405e85f104da09042028ece95d73b142588e10880b2bac5d7879b0f3e) (ReplayFast.packedGroup 6 0x176415a4dc183e20ad26dcc5bd03d5367607795569b2f1cbc39d805700b6156268dc10f0281083634b86870e4e0832262cdc11bca366c2c58dd2841b06c40d984c5041931be02a92c0966b044498842b5a4f61a5c34382b5098a1cec253c58109c50ad679982b51cf615e434b873b0b02004c72186990e7a1a1c39381b1036e3a2c78383a50f9e170c66583ad1b890ad60098e43056a06ac70b42b58026390c34b873b0b021a1c39380b3098a06b4106c7cf09c502f62e189e4814701540534013802602f4779812504aa094476e83271d51004e79780bd1de6058c0098e630216083470b82b5025620f4051886701f2346c76e8ec52a0a090215ac0bd1de60bec17c8ea905323c1a106c0131cc6042c0278f2f017a3bcc0b18125007a380c34785eb0d0e03cc051812b05e60bec17c8ea9064e4b2ca908edd1d8a507479a95450e0a49ec19986eb083a321c1678c8f094e0ad415693208147042c0278f2f017a3bcc0b1803d0bda17bc41b883d274a4b3c231954508ce3cb422e853502860cbc1998b351d89004e79780bd1de6058c01e8c6f1b2e20f46ce8db91c5a0134409886301463aa417d812b00260832051cf2f1b3a00f463780bd1de6058c6dc8e2d009a204c9db8d97107a015c2f885ef008e37cc179812b0212043401b8e7b0146385c10583489be702f409283271dba01347798163007a17ac96595211d8a545479a4db99e5e36746cb883d18de015c05e8ef302c600f42f58db91dba37cc75480472ad639ec086812b05e60be496595211e0e3b1479a82991bee385c9db822c9be7365c41e8f2f1b3a31bc05e8ef302c600f417d812b0012004c9cf4db9817a3bcc09283271d52563c0e88e7a9b3b03b407b8e2d03963a2a6cbcf2f10ce365c07c8d1b1dba373c7624d979e5e31bc05e8ef302c600f496780511d8a365c0478f869b2f00f47978c6f017a3bcc0b192cf00a63cb400485ed0bde1174a9185351e623ccc2e293dc98df118c23984671b3a3cc259bc1a9054d159612b9464845b03c4aa740bd817a218c092803d0e761cf42f885ef045a3b140288d1b1b723b741258d971d1605841f88f231be60acc71680551c46159402180a118de00da2b2ce231b2e08b47628db91dba092c0288b37007a1592711cdb91dba08b4762803d00a202f44318d1b0496365c745816107e23c8c6f982b303aa38b26f9cf2f1be62cdc1674df39c9a3cda6f3c4b50175365e05e8863045a3b1468d8839276e1a5c3438de71c2e069c73d8b1f097a3e4c9fe8d9709c5379e059820b017536e66f38e2d1b72385c04a80bd10c608b47628d1b219d36e6149828f1d5208b476280bd10c636e2648c10d1921379e05e8863045a3b1468d883900aa37cc7548de71d160584711804301424c4408482931e0e38e617e812a9c4708b476280bd10c6346c6f98de71d164edc70b820b25b937ce02a80bd276e011c9e9828f05e6385ca23954f02b239ecab58e629bcf02f4431822d1d8a3aa46f38db91c2e02f4431822d1d8a346c9db81a91cf6082caeb4de7836a36e6aaa8f069a373cbc07c80f301ee3b7470b8e8b036a0a3c78395551d5108b612f8f86817b211405e8e39183d02f6092803d1d8a014411680bd1cc6056471e8b3710263cbc0798e170e7a03e407b8edd1d1609a414781b502f64a92611c53512892cde68d8f2e817b02f47918b371c2e308c6dc4b37966e3b741348171045a049439e828f05264a92611c82d18463786073978c966f02f47918b3701ea378259bcec5017a3c8c01e8df31e6a2cdc6fb81611bc307347454c23817a3c8c7628c231dba0acc6dc4d1b88e655143cf8f30984702f4791822d105a09a419682f3184609a4762803d0e5e1a3c3f092290f36346c3ce82d51e6a3cc407281651bed308e0938de703ae074c7458e2d1e6639ec6f094030b5a0d2a05ec22d1d8a388c61182b11c5a3b7407f8269078e0f3c1e982d51fbe02f2711c3c7045a1cbc34786871c463b747978f371c9a1fa46f981270e0a0f445b74e538fd6138a726c6eb0f363cd2711cf3704d205c41168ec500a200f43cd8d1b1e6a0dfc3ce824f1e6205944098f2f0e7a1c9c07b80f31d16385c14792a0845b3b14436832f1c460d146f98f35049e393411681fb2ad23aa2726cf230e5e1a3c3f483d3024d390607b81ea9c7b093c6f98f349c470cbc4228e229c7714d42f685ef0a7214f479893911e5938e61a3832f1c4755647314df780a2093c4094df38f363cda6f3c1cd03963c8c6118e2c9bc303a46dcc1d71c59346e2f585ed08c62cdc68d8f34966f118c59b846b1b3b548c79643278e7a1c9c14683272a99224e435889306dd365e79885d51e6d346e13586ff0cdd32460b0812a991b51c4641c0952b563cba630c1091cf604340878e431cc6011402b8f66986b063c9884b6387a22d8a611c5ed0be20aec1228ec4904355b4aba8eee824f02f409383cf024e0f1c410440580a6119407c84ad2a5d02f605e8b73017a287450f8127078e1a6439e813123220e9a093cc23024e02f42028a1d143e1a1c39383a90f92365c6494c23824e3c7409380bd1e522f561dc83e4824f02f42f68405191a17ac64581270c7a2f541d4927b19261aac21e8967123230d416286ff18463242624ce3d07f238ea61ac6990d0e02f42f58405191649ec64981270c7a2f541d4843d12ce)))) (q (q (ReplayFast.packedGroup 6 0x269e4d387470102007c19792d101a226c40248df1135e1aac1e88e110bea263c1d482790d6e08f24d3c9a70e8e01249978971100e16744ee8df11c7238844e44e398092010c24986b5098138863aa8045008e29c4708843d14460ea49404b21809251524eed32f12e6223436b83db0102007c19792d10ec62c8435589dd1c3f08ac9ae4b218e8e28de1d89158934f38844d349dd809237c40688b20934f387c51b8593134e277436b83b12b2a0b14718c3b92ce1388670f8a41146f164c51b4e1f8e8e384270dc2d919dd385e02280472ce20c8c16285fb86c217ea70ac7f72bf138463b183ad2dcd382e9c793409c131b243774e07a34212c47d54c6f808e01246374e05844603426e0d30929b9351e02790d299df178c9e24c6f8ea649124fcc9f705be27e2632c44325c1318604a80e728e25e3262dc1f103b91d5e3bf875505be5a1a35cc7570d7130b61a484d127710236047808d084617cc39ad4db02710836a19958e8247048c90c84d12429048e26c84d52425028e05180a101ca004c20c86970e7617ac3438727024606c40d581b70f9e161c39a828f1d2212f407684ad1c52083409a8c2d1a6233bc47c4c2d9d120ec458fcbeb0b262f9a430c0cb09c51cd60518123014206c41d341238146048c0d380a10e6a2182091c0a301421cec39e8123041a21840518b1f0e761a5c2c3801308321a1c25e8a3383e2138a430ce2901da3a4239ac0a300861cec39e8055041a30d409143a7aabe3a0a106c0430be217bc63740a3841a028c07880e701e602847488e311dc6373c7658f491cce1cbc347873b0d321cf40e78f2706be071c19b8f4d0aae1fa41d38539185a0f34093420d814603c407380f301420394397873d1d2238c4771817d00aa373c430847b041a09a49c381cf257e011c1af92a5077e0dfa106c72f0e7a1c9c43087350bda11ec7be8535014603cc10680f11dc6373c7658e671dee0ccc07980a11d22039c71880650e5e073c0e381451e4e566c73e8845024e043c04b884f079a060a430c20d0d1e1a5c272420d814603cc0788ee301ce38c46e78ecb00aa02847488e67041a0394397868f0e761cf42f6872710c2020c241847b1466316c0e78c351e4e0d7c98d83370f3a3d342ae87e11a9231d262dc0a301e603c47718dcf1d96399c00984190d2e1a1c26085eb0bda3bdca828333190a310c20f8c5a90c3373c765805502fa399c00985eb0bda17bc22d8861270e024477b950504c609ac1998eaf1e9e28cc2fb8c8490c3006c071420f802610642fb8e9d2a020ccc72c420d814603cc05081f11d21028e0508e0d03e2028c70d8e0901423834397868f0d2e1cec2f685ef041e155c106847b08b613ac02d80a11c1a1cbc34786990e7a17c42f781cf038e31840708e15074e1fa401b8643024d083e710872f0d1e1a5c39e87350bda17bc39384611efa3874275808f08f6073c7c38e1f1c2a3844aa485390b8a0cdc632420d8142383400984190e5e1cec39e8727034a4c6c10640a39c12028c710853d1c0e042c00984091c46133c70e40a39c12028c29e8e208147004c2048e091c3a03b470280a31c16043c71084cf1c450286aa08e1701ee351c14980551b9e3c3c7658861041e02840eb8dc0841f0a3c75793752aaa392a050c0f71c2e004c1478eaf041e17dc7a78d4700aa010c050931101ca1cec39e8cef024537061f58f2699df09ac021872f0e7617b42f78cef2be24aa40bc855690c303dc0098e17051e3abc10785f71e9e351c6e78ecb00aa010c050931102120a4c03280e50e5e1a6439e886110ce20f46e08e6728ee393419783331e4e3bdc3cd81d501c639141d283e49b833c3c0218e38841f03dc70b828f1d5e351c6e78ecb00aa010c050931102120a4c78780651b823c9c107886110ce20f47268e671c732cd471c8e4a9c9b019419b9476841f07ec033820e9b83385c6e0826901ee0a3c7578d471b9e3b2c0fd805500860284988810900ca019c072873b0e7a075c0ea8cef1cce048c95f820f1e9a11ec4308f49274a390e29c81409b8303dc70b82931b8138f60348067125a1932711c06500d2388a71dc76305ba0e52711ce23028138b6204844490e321c409f4e23909223242224e1781ea03dc77142cb84ae096412982cb1da5380e23392ce9be711ac9674dc19dee0fd478742cb8d321a1c74f82cb27a512ce19584b32a49354e136935e966b015c59a432b80a6014476340138656004a6a3c0f72ac933be347869709ca54da646c2f31f79320e13692be98c31cec39e81cb038e048a61ac18d186920ce4398832983f15e429e942889670d1c60f44a58d561d142fa42b59ec260347a8420b9a8e3d52053ce6b014e14dc29c8e64814f3cf429e8e688027004c721820b1cf6029c0d28e8a814f3ccc1058e7b014e38b40098e4301d206ac70b80951919082e6e080a71c5a3ccc2bc820b0e761a5c0c085870136004c721868f0d0e17b479784bd09d656ac26a9441105a33bc6a986cf109e077c0db84b3094a061c1e38f07070e494a105ce17014e06046308e2d01363ccc2bc8c8329ae0612053cf331e5e029c07b8df2814f082c7318e3b00aa004c72180a71cf60ad42de95571be73704745420b9e5e01540098e431be60ad42de804502224c4479980930142385c10580f3016e20a447095bb1e5a11eca914df39b82) (q (ReplayFast.packedGroup 6 0xb541648c6f235a2c9c3cd85f72355263e039807d0092020416a82c923390ab627a86a90072011402380490f5e1d2415682f5131612dc8a182fd20f9262e0228043008e3ddc17e8f9e855f010c024901d096e3daa156c4f50d521b64244807d045e19f400d80e30072007c040896712be204448c86f10dda18f415784dd1c5e10e4b9496d1055a08fc80142af89ea1aa4022801f008e020415b82af05665ca47648f251c923ab4968834305f63bd2351c69f098108be117867d841201cc5a0803900fa020416a8209137626845a3946112be4a34acc8e3114a108be35189bf134208bc16489b6845f020400f8cc125a21a8c4df82c50dca00e403f8043008e1d2435389892f1e0f1c1bf876d129a262c16c82c9131e26ac16683b128c24a1c1b1975312ca257c0f3893f110a4a34bb1936d04e219f415286c313261404376822f22b926263b693348d4726fc16280730086011c4c482a1138a00e403989a1167626cc02180472be61a8c35782a527c629e24c4c07313660f3c4c449c5877229124dfc03900e6268403f807d01020b544df89b7167633041bf8a1906c60f3c8bf83e126fe292a4dfc03907621db44df86a728c225ac45a89c507fa0d8c4c5c6e519824cd44c595f313f527163b683c72b3526fe3b6803900e626cc4df87ed29a629124dfc07300720d8c4c4ccc1142925363b687f31c8900e64c4820913ee253466089bf079e020400f92d10dca01cc4f682c9134227c401c876d29a627141d69331134e278cb2689e8929b26844f8894d13be16644e9494d939a006c03e80e300e627b44c482c901020b5410489f70042020c4a6900d22de46cc26c845b23492536104809f13a501ce4d0820900e625345a34073809226841048043135e2b642ce8a850d6a01cc3fd8b1d0b162c1c24984c0935f26844a6c7f11299269e13997dc934301f404083c52ce21ae416a41238246407480f84cf203508f63fc9278841301f4040823d05aa269c10447d38ea21fe43e543c18d4a0f4c36b936326124c9a104c7d3047a01f402180470102082416a912f13423e52104c209047a2cec16483c08fa7082411e8b3b07820b243e98209047a2cec1e0807d008a011c024808105aa0f4c83389af13e20bf417d83fd18de22cc59389190d4a5f1470449af80fa020411e82d50782082459d97fd0fa2106c52083e48fa71f4c4d0c209047a2cec1e0807d01020b5416489af15a20124022905f134214a483149af841208f459d83c1059201f404082d504122b444d0852d135d26c69cd81ea935f0124298919e9343010c02380490f321e3c30b84bf164e29f420f8877896a46723e9c209047a2cec1e0807d008a010c024808105aa0b247b98fa70a622b421c6c2db282d08f61c682090d7259c435b82c500e608f437f87d304f2292a3e9c6b907821b5c1048045003e011c04083d90fa627c420d832325a228641b080d10ec658a459847d3878209cc1ec86d704120b6c1d59599282e228c3ae875f25b221dc59846b98d661d443e9438d87821b5c10483a9078a1adc03987fb162e0f4c1c6827325ca286420d89f105b621f4a0b937d0ec21d7c4bc8ae716624d0472a85ad15450e36104838c878308244db86b90782280435987550fa71fdc3e443c18d7208244db807d01020f043e946b9841226dc4c489b113661acc35c83a9047a09e41d5898e8d7326c44d98209136e1ae44d78049140226843fb91e3083e41dc4c94a0184120f144db49b180fa020437482d5041226dc4d3c3c52ce120161d789348413082437cc043009212fa104c9b107a61be45208a01141e082437489a70e9216744028a069403283c10486e914b628043a38805900a1842507d6ad0df31be44d8c9930b3a26824d3c59d13a51be610486a70df226961d6893587b226c2440c8072f6520161d4807d01021f4e16a96708c871d843e94209934e011402388050eaa08244028049248e1adc44086af126a2694321898f147e1b5c1e9874522b21d8c20d89fa8c8722043578643077e0124923823d1c2e09c49eb89ae934b0eb4516480591021abc49a8805134a283cbd386b714220ea411e827907622712508c935141e269444086af05ea257c5908a26941f1d244e949a5926a2682402c3cd0d6e0f4c402898e910324d444089a714b626941e989a0934b01244d286ab1be22afa4d2c9d30086011c3a48a0f134a25c440382f5075259d4b6d4a0f8f7e1d7c4a687fb13422ae456295f30b1e17b436d8a2d260e2aca4e4c6db2e15253635b80729103011c02489a70d6e22044e4899314e20f4c3a286ab129a0ea41da93ff144525364a68e17075a288a4e4c04700921adc02183bf2cea13024d8c27327ad269e49a8aca8fa716ac3e949a580860124a0c930313261b54b348998926b27244d38747134a262c1e986d70102007c96880491be203445078a110d561d7c25297bf076224d44fd49a59642106c586895f251a492c3a387bf0c864c9c513898f131226c41d6940705b65f8c35b89a500e639543fd89990b5a26aa513d24b0c864c9c3df86d72dfa4d043b08a2704e60eb49b94a27948628c472a8a270d6e16b403987fb14752c360248df10f7e1adc03987fb1c420ec421e8599161938862cc89de96431adc40249dd87b24ca24e4c59d14f2164c5908afa934f269c3a3807d01020b547088e311489) (ReplayFast.packedGroup 6 0x22420a8c01b02a1356600d96189a8b006cb6b4cc380365e42656c01b2dc131be00d92d2968f006cba142eb80360baa5a0c01b2d2509fe00d827e8b13006c2c44b3b80364f2a598c01b24d5067600d819c964f006cb294b218036585a58ec01b2c0d2c5e00d8cc2961b006ca764b0780364aea57dc01b270d2b9e00d924295b3006c9474ad18036529a0a7c01b029d2b2e00d93f8958b006c7bc496f803625ba55fc01b2629229e00d88a69427006c5094ab980364eaa49dc01b12752ace00d935a9417006c5054aa380364caa54ec01b262d19d600d8674952b006c9574a8d80364aca01bc01b006d024600d809090ef2a3425b8876951b3ea42568fa6950b08ac53c4a7d8f725c2239cc01b0e720bbc176827925a50e8e0c883e1074529e6bf28a71a6265cd2535c56b0ff6175a4b0c5e30e9a0b644a541f383e62582405c80b2f6508fe370823e94b7057409f4a5587964cc24e6c0531399011e2398046817b03bc05e47af8f5e4c821cac7610729294601f97d0949716f46ac4a458fa25f02521c7b32f5d283e3528a0e884f532c2134a418d56505251fc7491a89104634984109477123ca874a3187aa58c24f4c15913d128b6086955a944f1194716401f88f6007a010c76d0041288e1f09526943b1474b9c44298d6a10a21b9c75506e528663aa94a8942b1d54a5b43258eaa0c92508c7250e4e1ca4391831c89531b1c2544a0f8d8e4d8a503d51b2561280616d976293fb1ebcb5249fb8d165c423adc7b32d45194e35886528c271d6c30949f9879e588a4fbc3d12c39000e0af800290131d8c40449f18036120c13593aa93db56ac2e492c693d3042c09549e3881e57d24efc60b13a718b47be460b8eaa182a4e6c0f71c0527160ac810b0a7a1bb4a9a40478b8a011a4dfd0ff07de46f24ddc80724c20b6ca508677071d26de3b095c693672c6c3a38aba935f1d443e749a19342163c9d149a1956a166458149998a763b6a4c9d0af09a242ca194c7550651263e0b485cd03d5262e2af97ca919314f4aab46f988fe38d4af0840b2b6a152c7bf86690d763f0c45f46ed9062232406a8011088919f635286a7191118562048465084917ee01d80f310291566132831929b6383a213c17908fe15d43cb878b0f3e109c18e8e0f0a3a047a220c0ef01ee3f4a20dc7730f4d0d663bf81530ab10ae61aa92f306b10abe3c2879102410ab607795d6845f11b423a92168413082488383ed21ed08261fc97768107057c0a040818a0213d4656407f85420a9c0ff822080fb1fec3844073803602449c3826b0f45012635886632889011e0b285390ace4f844a240458576525400780da8087006c02b93ec807303b426880d8803f152c097803308b9006e00f89af00fa020416a80390035007e104801b00fe01f402480810106491c9ca801f058a00e61df9670803f08244dd89bf14a20f2c00f83ad00360bcc01c85fb13f100e600f89bf041229444dd9601143900863f9979a803f26841048b4700360124923801f135e2cea00fc9a1136e0b24374807d01020b544d0801b083608245a38b270d4a1ba40408083003e19bc370863d1342006c20d8a19136e08245a380212c9e24fc93080390f363c2201cc9a1136e006c022804706461104beb4021934208245a3876d008a01245518ad12f822c5c27d919d20c246b42978799234d007e4d08a190102007c96889b704122d1cb3e8b310c7e08ac8aa401b9342006c15680210c7a006c02380490df200e430a8a708073006c37c822f14aa01cc53c89930d4e00e4a30896712325b3427d8a6b0592008403e808105aa19f402380490fe65f12010c0730036008437c8a788043008400d80391342010c156c6f914f9010ebca9460804301f4040807305aa006c021804713261b0c9f182a480370084117801b133201cc54e86cd13422a8c357803904125184164896712321bc42808a95013e2a32010c07300fa010c024808100420ab416a8e06855b08bc00d8073153a0b244cc4021845e006c0398a9d13320b2403e8073010251a200dc073055a26cc27a867d007201fc02280470092020415c801b0a1200848a1907d05f647141bf879b068659f2010c67d0036142403982ad136613d436589a1136e1abc01c801f010200844b389190dda18f4acb967c80431abc3a482f5096e262a00dc073055a26cc27a807d010608bc00d80e300860084024845b0246263c15784d9096e3f3a157c073055a26cc27a807d045e006c07182ae931f010c25b8fca857301cc15689b309ea020c117867d004245bc22d82b913fa48da15cc01b00fa08bc0719028855b0ae415683c7131e01f4041822f0cfa006c071804300420124284845b024612c47b684cf1ed1263e1e3867d045e007c01080810106135426882bb0a1208fc22d9170855b0ab44c749bf80fa01cc04082d51c610ae603e822f0036038c15782ad00e6268459d86af00721ebc4c783c7056e0ae44df972912be52842ca8a45269a2bea4dfc07300fa020416a8ee0931f01cc4d08b3b0d5e19f401c95f32d8e2912156c07d00e608bc33e801b01c6007c023808109ea0ab44c78ead1d623fec4d5913b2b2e449416a82b3225926ae35482b705724d2cb94893c931f01cc4c7807d008a020416a82c920c1263e01c807300fa020417d898f05aa0b248c0498f931e01cc4d0807d0102))) (q (ReplayFast.packedGroup 6 0x18144b3896512be2af448c888524961d4c183941106c228142a1863d2c9e267a2a1c77308361e8c2b587f3155a187456b43d58b26274452c897f07aa0eb4586860515790f564bf8a5913a23514515435f84ca0dfa10cc19d0a860104009803b04322ac44c0859d14ca18141af8af7146a1aec3de86010fa20ee413c940907aa24ac3fd8217162e1b9c35046018076027c1eac3b901963eea1afc7471302181457b8b0d13b6221c1e6809f2d950866539860107aa4904301860506be233c3a3874912fe2b5c3a18b210fe65dfc01a82190c250d7e30288cf0c321d0c561888512ca528482e86af06bd221e561952d110d233e55e859d14dd221e56182db110a0e3c4b2867729411d0e4e8859d138d186601d803f007a0efc560821f2cda3e5c82886690cce00a406281370121180e3af86cf079a1814993897124c2201c4dd895b03025a640c486032f7e5ea4ba086af13fe0b5c4e38a6f06ea5af2301d32712e226ec302874713a22ab455e8a8b034238e21eaca2b0b3a0f52300cb4112fe1674543897c86bf2a0c1af8a768a870ea41d683b10a861674558897f15ce28aa2a1c54314ca26044ed8d451469150e2a1897b15ce270a2a1d69507ab4904510435f8eda3f6a11ec3cb269d067611e835f033a2ce43fd8a73130a0f5425c8a1305a21c2225cc2d30e110f564c2857307822a843fd8acf0ad62b9428a855f0c7a1fd44b1951d0dba2d121e0c6b70ff638643fa8f38833b2b3c2b58ae50a2a15cc2af898514e6010401d803f007a06744ba89731a5a23943008533164a1d3c4f78ac1043e491c3cc866926be03147d1419d8ad62b94567855f14e60f04467819d07aa2a820ceca730ad62b943b28acf0abe26140208443097229ec3618543165e239c4718d2d26f223a4300895925c22c9431e85af288a2bfc10b819c8a872b3c4c2874b0e9e2c9458689ee87831454020803d121e239497b86010a662c943a783d513de2a84bf38ac086bf29cc1af8acf129a2d142a18ae50c062c941e08a6b16710f061e089b48c07150c57287530ee21af4a048603042e1864a5f94448c072614a048b2114f6164457f4543929a2d143d88041002614541ea897512e625c46969379110a150c59c8601164a1d4c30186670c7a1af4726874313de1d3c97c82d705b629249a288870c1a4d8453d85912e322bfa443c6bd0c3250248cd474386ea5b02301c7530a2a25345a2875f0f6217943018aff122600fcb5b841b13de0d843a78a012cae2922301c59114f61aec06596668c031d2c84a4543807e01043fd8e2d0dbe2c943a592db0c0629ec31e935687ab25345a283d5142e26149b485b1264e2bfc1e6858914910f564a68b4507a24c9a1afca73154239241ea860115ca0d7c50b8743164a18fc59c87fb159e150c4438975060623444f78b450eaa29c22a1c7650a851d0e56787530e8623445a2809f14e31db43d048d187a25cd23a1c76512ea150e9bc92f1045626d2181c03f007a0d8c16c874f06050d7e5508a7307aa180457284430eca39242f2803f0ee65adc4f787430ea61e843d387f306c22d143d88fb70b6a25cc4b8971f110a23ac1118acf0a2a1d3c2a1894b140204ec16b8a4907ba0d7a3a1c773164a18fc59c87fb0e863f6c7db8b448e872b3c592803f14e118067248a7315421dc43008b390ff65dbc75387a91dfe2d145928acf06c21ca43a187550ebe27bc4688949142d29c64ba8d2d25b65e8c53d48d1807e00f41e882d90606221c4418d2d24964b6cbaa8a7b2b9a2bfa300ce4914e62a842f2863f164a1d4c77f87f3168a1ec43af8e5b12ea25c446884b914f657345678aff0a2e1804489ca172f2e2b044f744b98076010424486a909ea12e2300c7530ee257f47188aff085a2b3c2c88a7a87ab39245508a73007e01045388b3907aa2c943528601122a492c489895915ca396450b8553168a1d7c72d43d594e62a847248a7116721d4c72587f3168a1d7c71c8ae50ee21e9c72d897526f2250c21c8ac11cc2285c59583d49cc3054cacf4e5ba9ba5e8450b95fd15fd392e5388b391dfe1e84572876d0ee625645a28a1725ee25cca6e4a718ff6392c592875319ca3a9c77f8b450ee62b9450b895907a229c2725c7fb1c962454489895915ca3bfc39489491c9b396450b4e499c922c9431e8aa114e6393448a891312b22b943b88e59142e054c718847d2b3d39663ea89b49c9b18f4725c03f0082180c3a58ace9c9318f45508a730cce198c59c83d5142e1dcc2a98b451c622b9471cc95926263eda718c1532dd9154e3f9979c87ab1d4c5398553168a1fcc3b680210f4a29244da836105ba0f54942455394e62a843b3898529ba0f449fb89730872110c4468ae50ee2154c57f96ed02762b3c19d859113de2c3453d49638d9e110c2da89629c5f4b0cb214e2d8cc64f52542c3db1509154e3b88552965f010401e855f0ad614cc28a8ae4958700fc01e83af2e5529ce5618a73165e2be636089ae958729cc1e28b2e8c0b1aac21e93e9007e01043a2860494e72be4539859d15852be6561859324822be25ebc3b1075a2f5a710d55505fa219c41e89e89c2f090c122808f006a116a61ac76508861b442d7848d0a32234c26d401b803630d259ac01b166913a600d84e89133006c44c47f580361fd21c9c01b0725381e00d96b89c07006caf348918036) (q (ReplayFast.packedGroup 6 0x63410b80369d7f3afc7964f31a44a119490d4f2f87de0fd48ec4ee39dc640d40ae904297cb1ba4b8684fb17c93afe07a8ebe9e5b3afc07c80f11f193ca601e803f00763dc2793c68d2f8d0ae63bc82b88ab717bc2ad49cd81ee013c0ad800b28ad08be07b81eb10b2216c42f89cd045d3c3e0278f0e9e47026c60f4e9f9e46411a37ace9f0de93ad60b08eb4872f1ee43ee83970e813a7e07c8e9e9e4b17c43a04f23a0821bac8254f13832e00da787c05300a2424a537ca6f1a453c1e2568d229e07218c1084eff80b209740484ef59f8a318480e4ef38dd228ac50b850109f65d6c92a8cf89de303cc07390289ddf0254ad54ccf81ee333a771c16302c205648464ee188da109276ecfd32bca40a2767d55d016a02548114ead9fee3e4404a8eac94e301545384ecb80b20242764d0e9232e0fd48c34ec78ffa3b163b6959a9d8746cc29c90989d833b0491c846b244d3b0623a8467245d3afe75f80ef01ee3ea275fcf8901e6438a75bceb71d7e03cc0768f629d7f3e340738ff29d6f03bc07b80e91ed5270e3b989c29d6b059c0ad90369d67015407d80909d6340fc8308fdd28824192667c0e920511bd6a02940120151bce83390991f56333c04a900c8ce31bd433886f29d5f461c87483ef23313ab67c8904d199e4242755c3f722293aa6344869b09853a961628f4507ee0fcc87b4e7f82c239fa515c6e929de28ac5c54e9f81d63fca74ec05b08f2024274bc7b929361f74a474e8b820e0242744c171068e05520a1c10b02851a0e15b8c608267058434181329cff05940ac908e9cfb056c0b4903a9be7014c6f94e7b8232055273bc77905be0d5a73ac6bd14cb1d4c93b4a5994ca2962611d3a5184615d2736c17d2bbd39ae3dc86910d121edc3fe87990e0939a67348c2f07b62dea734c3d707b22da2733c6870d2e13021a8c3512b79399626886312916289a731d0f321ca0fcc87e4e618eaa0c4c3a04e5b9cb6398412b824b22c1398672d914f049e461272dc24d04b209548aa4e5983fa4b22726c3452e611856a1186149c9705cc448400f8566003a4e2c4d91389392623384cf1389333e66780b49c870aec6304e2d9f5e403c8e591c9238a38b48344e31a15a426c81c90ab1f02422c0b184b72b2538b62328aff89b22bfa091d19d2426048c855901d243203ac4e24ce599ca12d42568fc89c0f1fac93c4ce5a43a12dc7e94cc9b0021354267902498373dbc2688fcc98171ed413986cd2c5a5b32498c273126110ee21d84da980f15ac2ef4c058fe233925cbc7550bda1df4a5a4b6faeca25625a3c5eb0d7a1a825a2c7552e092d0694a932e965f1a7c34a977c964b1d842d587d695ff039c4e24af784b200f40b1946495cb0a0c14a84e095af1344318948b088d191623686450a152b26232840909a2568c22388cd10512b0e0fe862700b212043069751153a56e255ec0f7096a02f442a8857274a4edca1d9528955b042ca944aa982fa15d24dbc2db07561d244db421987960eac10c497b9fa209844bd4aa1a9761bac71c4a8ba21212dc7c64a879fe6436415990e29507082c9034a779992168c66a456988e615a2538c0ff01210d5602b805906a929be31f8d2489df1a2c342805500b613ba532ca650b4e16ac6024a65981a16c46034a59983630542d18c0a9497514491b4a2b977a13d45cb4a218e9617fa50bc08126a23362040c081193a13ec64a4a05a17e432c37590d093b71dc44ed4a01a2163e44ae78ff693ff17242e3923293b75bc43d043398ec60ce2105cd4904152746019803505e1082e1058a4b1b8d1ab624586ac8fa70ef43e949c78e920ebcbd449c38eaa0dd43d149bb85b60eac1c749b5893a381a4cfc08506fd0e8616f83750651066e177819b074126164c292d092631b34498498584be09843d1464f8e9e0b6cbf140178c3e193c49388c510d6111c00b823093070b6c67749818b56169c6d4497f8b5616c46e2497d84d20994150497b81a60c9417192d092c7042caad495b807603c4967491381e6575a474c3af1375239e087818491c717ac3a9874091a30d84111867a90e31af4a2240d385be0c92007c24b284a20bc069800d001e21c2467c1792bbd221e0878e4281b3135406c47a981ce4b1c6f046e787b24e0a32ec5a712ee1f5c2d389770cba4d02332c7530f4519762de85a712ee1974bd5858f0cca4a0c36a86d70ec21d8c37346658f5257dc2d389770cc91ea63d488872bee25dc2d393651759221eafb85a712ee197472a8bc70f53169c4bb93228e871dbc4e4865908721e842af853e8dcf2dbc5cc815117551996ba793408cbb1b3cbf046138796184a30cc7132f65184e1d696a68c0b096cb0846038d661fdca6c4601ab960254a384543828a49d4ae54239847219747fc449b84f602fc0c78aa8860f1adca6c421988023d6c43e41518efa1b8cb4f980504760544562849b238d05463be86e32d3e0542060c0c1168d06763c18e2e80fb067410c830700fa150c2ca859314b21fecbd14543860e18021ead4b926ad01f62ca875307aa150c30186010cca198c3fd85e100fa24ec3d4460380f201dc4c187fb0cc63a9c3d4877315820dfa2a1c6010092198c2a1859312fd18062c98ac88a8715c42b987fb00fa4d5c1319475018e02421eac59314b10c1e53985930d4e1b1c2ca803f007a0f543a483b128c2) (ReplayFast.packedGroup 6 0x21dc37983f905923ecc3d4901082472cdc0528f550bba048a5f2c16102b640f2379cb5d0de521de885904d0a623ab2091c0a5259a074c8b78f0905361db464f81d50fbe03245f288771d8242140918b9e966f02947aa907f0d2a1a1459b4f558376029483f86931eaa1ca42c3896f83e225ba7aac1bb014a4b340f8817d0eda2e4455484830f460f8c1bf493392664fc27a7c8cf097d3cf625a84ad1f150c4e189826728953cee58392a29e6f05fc2ba4f3381d203bc7b74f318b3616345db4a0d941a2efa1cdc22f29060e6c7984f2fa1ee424419990da9e4b1d4c35d94452586383c3d14ef59dea46d2791c6c3054d3bd68ab861f23493bce37592109dc7032c0dd40eb8d8609dc152400f81d6003a764c24d22cd3ad63d192c30639327e23f84370aea1d4c64f47cb86c61fb23a8c7510f953a967528ec89d63040c0394e9f9f563f643758fd29cdb173ca414e2d9c5a419a718c10d2aa138b684486eb2109356e3aa83170f4531a63a88c35878638ba5f2ca2b0b9e21de164887719e23434692844323492d76833853123412d3ebe291b4950f0b2438b4a07a4fa138a4e2d5e909c525be70384e2907f03fc039480d8cc202423efd2a721d11a8e316835a8c5f12fca35848f08fe281c20584e48ba71a34351435781c6076a144c5cf2d650a1e1f690de814b174c06580a484872c1c95e40ad82225d12054c3ad17b102962e980a90f721ba43f9879d0f1e4a4c5c897fb015a06ac0d882430fbe0d5c0bc88910f1e1e0c272868b0d2e029424b82d5033a4b0c8fd803684871fcc3f581ab26de138a056c7f30fd60a1c05485d30fe61e743c187eb0f321e3c14487b90fbe02b473a824303790d5ea9b81db169e4bb46744243aff62e4494987d10dd2079455481cd08c611ec8a081a71eaa5b1c1f181cf25da090c2718b210b06583c2898f4f1d620b24166880d06ae0ec41d58b7e86af40548f791e5214227148374289aff62e44374978f2b361a4c976944d05122a1c2718a2b06ae066458e8a171e5e2f921abc6e927be161c50b873f1e5e4af45f2428997225e3c11f959b2a6e1a3c3dc8e6d02fa069c0f1948f02aa0d5c9aa862e815b5b3c05682888ba71fcc05487b90f061e3c2e98179119e15d403d883f0d86130434b9675092a12440ce92c3042a00da41fc6e925262e4416a80a90ba605e42ba807b0fd61e3c3ce87b9186a2d6c0ce8b1d09c51c0e2c284e28ba702a40e186e925262e44253978f03920702253c2d516ad02a63f980a90ba649ec34b873b0196129a2e9c7f30ba51bd62f68e951d0a3a3c72b8e810e0614f41998c688ba72e4494980a90dd20efc16a896e873708bc74f9482815b11fcb2340a98fe602a40d780ac851711fc207811e815b0a2c054878f0f0651d425f92930d861ee405686e917220b54090847f0aea01dc4b4916b006a3d5c7968432853f05cc73d428b81521fac143c19309c502a614381b501521f7c372972281531ee40548173107e2d72054d78f25260a1c14587b9053e1a840da87eb053e02a4247849909c50a1e5c8878f0f061e743cc92930f721ba414386850d2a1f7c16a82a5073639d46ad873f0ba605cc41f8155281e08fe0fe823e8ba70a1c3ef86950f321e3c5c8839b0d0a1ba494982d5054a1b941df81e32af618ba1cdc7df1cda11fc2ba817303b90a1e3c787830f321bd473a8b9125261ee437482870d86130424983bf1dc50a1e3c787830fd22d3c3cc86f50fd61e743dc83bf033a0a1c3f587830fd206ec1dc83bf078e2e4494983a90dd2157c0f28aa922823d5416a8f4f1eae16142e942879e660ee41df8e752c2a1fa41e38b9107521ee43e8828d050e356ca2592cb1d6a144cb3e835b09320a6c0dd8f0f03ca073c1cd8eb11c6238b40ae8ef328b63bd425b8fcf1f0a3f2c7918f6a824714c40914ef3ac2a516c4068b65250e2e32771ceb505aa3d5a75acd5b0c5e00c4b1d4d5b968a3c9237ace6d119e06ea1cdca2b1de658545f28d5b01025f7c52a86f4872f0e5c39e868f26360e64bc743978f721d041cb839b2c825e3a74bc26b14e138a68d4906120163ea48d18aff212d3836131944b2596503a142c285052e1a826add75b1ab65d6c27a8d22986b1a1c34c82a696bb5b540aa4b5b8d16493a5abc6852e4d117e75a8ee2853711ec22f4287850e0a6a5a7c1731d2d02a63ef87b90152076a564c0130e0638a47488e8f159238325a6cbf117d6163c5f6480d85922d7c5a78b4d16ae2d6c94c45d38ba63cf4353945b16ba2d645a98c3516ad174e40685d292d32a748b5480da8b63d143538f368ba73cec79c8969101a174c506cbb10b2a2e2a2e9d3a10ba5280e50684fb14053d5e345969c9d6342f4805809b1d6242f48d19097230246a40b18c1e9eab023c03d8cc3039e566a15cc3e305713d3e3748be5142e28ac7a2c2c904313cd626c9530950f2a1ca684f2f85920eacb3f4e9f88e211ac9094a879e5e47041f591b88deb18fc6f24357806208040aa877906ad035e79a8e9f22262a1c878910d1fe63d1437a90d9007a058c235861f01ad3d361a6820304893d260dd82930379156e0a9855a9e8b44447f984d922193cf65fc8c21182630d46044f3b97362eb45e38c35176d3ce63a497b29e6f32846638cb1186a334a79ac05300a201348004f33807a010401d8f749e4b18bca258f249e5b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cde82690f72122435c79782fb10b92c7642a8857274a4edca1d8140962f4edc1564abd821e54a2522c48f2bd5287616489a6940b3d7c7138e9b1ce22af47a94a039132138a39cc73d0e7127b607b89ec90171b2440547df88ce1f7a3e2c1610f8927460798de6848b492412240bb81e202ea06cc0ed01b1221e0b4888693671ddc522414382b2050a4b4c1611cf919a636f908087275ffc1c9421d8cd2087211fc25b047d125e24b8a1c92271b3492c4405808210123f7c3bf16391f7e0798c2c8f8b03bc9d747b78eaa2cea332c69f162d10366b084f51a550c467799208820f390c8cc40d7820e035c0db81ad03120c5c3ce878b0f3e1e5c15a8e2f06223aa42714107881a035c08381c70312072c0da85350f3a1e7c5028e2d1d3e3ab408680970af206144288853108e20944a2927909c642d42508912881b103406b879f2c4a3cb43ef8e2d02c2589475f8e9f1d5a170c0f58857276e49e427184a125b910363ce80d6820f035c08381b502fe15b43cf962503de19943db4107820e035c3ce96251e59041e0dd810701ae05fc2b6879f032610343dbc4e30a9a12fc1cc80908ccb035c206c79d24f1048e3448b9f174a163c5ce40d7878a048c06b818910c10a2e1e287fc8247048c06b818909c61dc4332840d16860a2a332c7c5081a1dc493d83118f6e30d2145c7b718d1048e20686e9097e3aa423f951b0ee20a2c0918793077e38ba145c47f2a361e643c7819d063e0c44792828b14f91316273854b03b5103626280d70312138c3b8856d098a103406b8189037612fc2a68e030c1e5944019803512d1183e3a986690f4513162069278854f1dc413787a30cd2278c153440d881a1e6406b8189098a15b427184bf0a9a0e64701455baca238d428e855c873345ac10e83988a9b268455d8b1b0b262bd2262ce071ead103606b81ba87331034b28430f84ee2b1206bc1af0326035a152c7232ddd035e06b927901ae138ca3584bf0ee245ac36182a5081a1992153ce350ab909be3b887291efe157211ad19921320cc48c3420983a603ae1048eae81af035c0ea8f570eee566c3f497012a6e1a1434984c31ca5035e0d481ad03261dc43c780d709ce1514228856f01d5080634b868f09d503ae735878f09ce016c23d8799035e080474540d7835e1e6408380d70ade15b41878e6b03a60e64374818f01d61cfc137835b00b2024411a8ac484df394c1f240eb83a60e64bf6855d003602443a0820108aa03ac1f18f3c81d727445a28e1704dd035e0d7856f0f3215b41878e6b03a6041ca3a84bf0a9a144c39f851d0a8a0a2cb2886330c1e035c8f0835a81af1e640e98399078e06041d4929f07ca1fac0758eb90fde035c501924d05ba22841538b371ac6356a153c4c50b9e26cc92e40d79cb6035c15383f9098a47348e4861f22b91536bf6855d0122102c100430f861e15340f0430f8f1e15bc3cc856d035e041c0f080570a8e006c0488f590f72142453e855b1e9a0c3c137455b8322156c100c079031a063c00d80370e82080c100826e9eb7162c6ec4f578dd23d5a7acc6e91e793d5e3c78f3c9eab41347fb909122364454724910e91cf026c47346898d12162c2cc8bb68d132ec42c98bbe8c5f599ca3a86890c5d3cf693e87fc9e5b49e44304e418b9e3902792c3c30ff926064c08dd89d5b48dc82b91b29c5311d43264d5b9ab643926b1c6eb1fea50ac7c74d5ba1c63e24a158fee99e70f4c1e68b7499934c149848e08993f17bc2f686970d1e4e625f2cbe51f8e12b47e74be5896a12dc90c4b37a2324394375911095173cf454542459fa209141718324843b08744384aff9996165466d40a5a93e1bc203ec0a51e1201f2500c1b71d492716bce80ac8247356c7929643006610ca03ec07d014a5e7405681232a6e06c40d581da82472714052812320fd1c0e241857482471774a3a86852bd2048c2ee94750d261c0a4e2c0a520fe51d4966869310d21a14af48a3292df32c41d58bf880fb25bc03e8173014a1ee43b692cd20fe526c019811d0236238cb28894692df01f405292cd20fe074c34286932bd2161427192cd039a1772379ccc92f0a6002325c1af1d4901f603e80cb0c9519be07680f92019192e052807d0c963c24a9b464b814a192c0ed819324f202942ee84e28c970294966907f03921a4c2c2896e81d71aec07584912fb503ae0c6818f1e5a03ac01b44a781e203cc8d642a7a35638a423591a280fb029483f947500f9048e0c989c480fb029496683e10eda41fc34781230eaa28048b78f0905362cdc9aa866f24923c3c1bd879f02fe1a143e486950dd20a9c15484a7043e4cec53880e525260414b6785bd00fa192c76090b51fa64214913923715fe40a2325cc9f09ea192c91084b11fb1192e3798be50736191c3258d62993f33246798cf91706495464a466f814a45bc0918b370eda1d543d1832309061ba4133821f0cdd28063dc817314012cde1df81229403523ca4d48778d4e4634bd94665aca2510c3324123814a048ca3a907e8de74454500911a824702947aa812320fe1a5434286e90de6041416a81a928dd1bce99d93770bba15d2091cb370386029483f86852bd24b347aa83990d2a0a948b7812309061ba4133866f042e074ca05876d0d1e1ee43c981210f3e5e740ea819305e2238c292802909c616f450980e508be) (q (ReplayFast.packedGroup 6 0x36142b0923c97ab162c6d1858b079a2f549778f2d182e317a5eac3ab18012e266d4858b1af12cc62df85c3222d21861c2858f0b3232cc2cc858f1b0e16642c78d6f075a16ac4304711936e2fea1c2c385171114ae07492c728050e161c287111b5e336c6f683cd1b8a2fdc09b81351b1e138cba4852b0ffa0e6459896b71bbe32043a58bd48a574bbc8fa8c810a562f5616e97e28e230d745a1838517aa36943888d7d09c61d1c94c8c712d6e4bbc1b987fd073319ac1cc4861879a497c0c08861037d2f562c98d710b260f342d8931912e2201c21e91f70ffa57046c44b89870a2e245a18cda97132e246d78c191b8a37b43b0851905b60f34390874f1b1d2e265c485930b2a2f5461a85b11ae130d61e6925f030235c44db96e517d92e265c48c0c97ab164c6c84b439996164c65a438597ba2d0c5ea83ad070a36bc6e28ded0ffa0f349778c811e5a305e16e81bf03020e525eaccdb1996164c5ea43859d1a0eb46d78dc51bda14643b083cd0fae57044b989711bbe4c742f18d8f09c61d2ca0493c31abe0e14b2d4bf7a6aa06f464081811c752d0e5a183ad279d2f561d68cb4971336944db8dc69687275466e4b3b8d161a4c3834b37966e16642cd8d06966f34dc2cb8d9e85735b540a986e105712c3e62685b318e12bfe00984b7095a3872572c01308322f12502caff1939261e916923f0c3e45ea47acf311712163c5c648e589061c1241fc47f097d1d66009847108ca3d02392cabb161e107c53646739bba107c693455b89621f7a063d625018d0ed69be90ba818f0f140634397847600da063c0c7072e15bc2b68672872f01cc1cb8d8d078a370c2c98de8872f0e5c1da83c5072e01ccb12855a8d1332ec320cba31b26580462e455b850619046cf4397878a15b42b780c7072e156c339c54d0929156ea24849585a20b4c0484397878a1ff403983971b3e163cb128d82872f0e5c03985990a3637fcae6979f0929135e90791070b9248221cbc0730505031e0638397076b1fc4a61439789ae156c06380731b1a0e5c6e185170f660f84b568bbd0a1231fc6f183cf0ece08ac2f2888b076a305a26bc0c70d12156c063807319b2363433987eb09ae5c4c6e144d78a2e0ea426b874f0786305a339c55b00e636346f485932c4a370a26bd0791aba1ed4bce96e322de2ef463f83c71bc609cc44e822b05ba1d9c33984d6872f1dc428d970f0f1e0e5a2adc3c50ab51a2636e87f12c55156e06380732452156c6cf96250c8348a40f0455bac4a156a1c9c1930725156e063807324520a0a299c0cd03ca5b0a141c59905050e863a48bfc852b198c4c340c78772031a145c7b10ebe44cc9b440c7878a0a2c063962507420ea414a8cb51b1e17e4262c935173d0a562718295098a34f42c78d42898b16b4262858f19660f34810897111d20efc5fd44c58daa32f46c287d912e249841df8cbd180256645d243a19b22361c2c78da2818f589414580c70742138c14a8d5f0b2635421d0c4e3052a162c2cc8d56852b19043cc862e818f156c145829509c615bc2b683a90d6a0e8457a8ccb073213140638dbe898b3714355893517610e8635a856f0ada15342c98cdb079a0e641d080c7843a031a1d0ccdb0a2e377c3a583a11dae37921d0c3a90ebe1c8416d83bf18310e6635a866309890a56271828b0ade15b435a82950cc608742a680c78122031ca3a8704852b0a2c35a855b0b5a157c14a87990f3a162c2cc8cd3079a40844b9897111ca498438289470db610646e6874b19a61dc41d486890732566444e871f05ae304c63c8533275a049459d83a08733334c6e98399176d0a562d687090f3e1ad42b7856d0e0e1a4c25e829503de4402317c6b52df1156e2ad85991eb5183e1e597688ab74f6c6f644e186f60242262c7f5018e045a1ccc75f282d0a2e14583c50731125669b91311ad50a2e14595cd20e601cc248849503c2363224ac5930b32370a248cde90506367a22fd2630dcd1106ac0860e852b198ca5287f48507162c6ea41e18b1e360a039c07324f601cc34b86870026106425e905909c5047e1998c4080e70f14039411783c2130a08ac349285e378206bc055107d01ce08f80d70dd214d424880ff05aa0a34123825d04d209ac1498073035a06a40ea81d11e52117c7638a05166e31a457284411e1e3b04a414073823e04543748ec701ae12441df80ff26764ddc02a877100e61c943948ae50aba072c7de8f48822b035c374811f092203fc16a826904ba075c0e783bf05060a543b88f492c86045408b835b0aba23d42704491892a06bc0c98491023d125608f84c5036a047c92b84918c5e138a206cc35081a13ec67d411f823e0e66b1284e284df1a9c49a411f81ae1ba408f80ff01c60b5414a821d005e1254b2884bc823f035c374826f023e06d425f847f2a96380c4f8839884df035c3cc856d051a45ac149887103c312443ac411f81ae0b1408f93e72dc60ea40f08c690de6054c1df8d61189a2fdc3649594823f047c14980d6823f12fc23f94751faa3adc63484a101ae14d414a828d17aa130c0a9877f0922076c2ad826f023e06b4bfa879f1f72117c7aa8b4303d531a663491d1222931a62e085cf223530d6280840c95af119c56b4c2d813627b25a2c5c903d52d0e42a8857274a4edc5a18349163a3fa25a1cf7b128a3e0a59dc3bf2595) (ReplayFast.packedGroup 6 0x2a2e343868f080a1c140098419178a051c0d68f932bd20ad40db8aff1a0e5dec69b4405940e1e7c5454147940e17743cc879d0bda17bc06393910026051c7488e371d0a3a0c5e58e8f1d2a439c0b18404828f281c2ee879d0f323b9c0098419178a1fec2f585ed189214c40a38aff1a0e340c31f8d04828f281c2ee879d002631241d385bd035e38c40a340c78ad6031a339c0130bd619ca545c7991e7d0cae6e7832a940f2a2c2ec8013083217ac3438a07035a2f1474989af0e4a280a570cee907ee3c72545c5d9002610645e28e93140e2a2c57f8baf1a012a2e00985eb0e4a226434381af135e138a503cf93002610645e285d90e4e281a1d3c0a1074d298e00985eb14c62abc20f8ae0862f0c5cb9e48f984d24bb2140c215050231ba08fc6870d2e004c20c84bd0bd63a1472b88f91516047c7404cf399e63a140ae8e5699e7056c0b38e5c971f33cc5c783cb194d144626885109f1f2d5c1508b5b260208827c6c7bd04f21bf43504f8b84c25d827c4c07300f93dc63bf835a85630ac47b84f87849e37ca7bbd1ad234a40348d08e65217d3b2612c8ec885630ac47bb4d63a2ca4624159901288b715542ab877b08b525a64b48d628d471a8c20d4acb8aaa016c56547238e461ca42ab4f7589aa500a73fce35043a3a726b1ce7f1ac6057c81a4d3388e6142c6998f749f070a3c7c14f858ade15b40484f83af860812532c65514c93e0621592aa9ef7013c0268fe4901b0f443b193c7298d197e32f880c9ef3054cb744f77856e3ffa360d27b0d812d8e1e68b629eeb11cc2b346c184f21b045ab8b5b0d413dce8f9853b21493dc6a799008933f021c4cf407f8d8601fa763cec70fcd3db61649664911f1d9c369888e98cb1d946324f6ba4c226ea772c73f0a26110c3b288eb25ee3b921dac3d9076a5da2288c4670a213da62418de2885b1d4c333842c9ecf14dc29e90a2930714644c14f639ec616cc2d88d4a9ec735542da8da69ebf5ef42d885b317253d7604f8d869eb70f4c1e88b68911f08ac1e782d906c6223a7acc09f174d36ae6d58ba9265e318a1cbc77d2d7e56c4229839689871ad42614f3d8b663cf2145c5e5051523460c082c907965a44451928d25b222b496f88d107f93cf62468f3c9eaf5e24b664f55af8609acb3e4f53a7124f32226c6e3089a197cad34a8784e60f2c5434f4d82e252425b1c3d316c53d2650987a09e834efc2b34f3d8c765f3473548438f6a0b6c3a788429e63228c30749fd93fa228a797d1e923ce14e484f4e9b8caa3a6c8ad4f2da51a0f2c38e96de9e5308ec2084f25879a246496c827305925b34bae84cd0e2d3c3e10f97f4996f1d1c3a28cb691db1d94a2e88ed21e93bce4a0964e9dcb5aecbf24ed7943a362a760c6e32c953afe39987a49d6f2e7c68093811a7d3abe8fa90a70a7247da315c5150c553aae31e964e9d3f1454a2943a18e8e0e8274dd1451ce93a2e3b78753297939f634884bc8c571d3c3154e7186c60b641e7965490fb1da416e93c288bf0f6422f887c9cd70f34a8493409abb16bc6ae4e6383be0cb40ed4e5b8e8e5efa3cac7951cc5261610591f68407080c4c249f793ee0d8c8a446918d161a4c38044eb8d221a6c2754e538e661e8a6f1c7290e621e8a5decdad1aba336463f8bbd101e378a721d7ef2ebd0c4618891988f2b1e548dd83f9232538ee914947e9ac725a473f904891cf3ccc0738ff6802f093c00b4283813603b46b188e709e656720f0c28303c2367a716cc970b3632f20c5c84d0315389e04b809b1edd385e34586930e09381e6f38ad51bce165c5404deb8ee6282a6f3c5990b3629723cac3f707ea460a3c4c7950f121d026eecb572aed369634686950e092cc6086896d0ed50a1e59890f9050e43aa492c925232e0fac8cc4d6381ce358647394d72805296e1988a5a9ab714dc2348566886f41c4294852d20d910d621b8435011e56222fbd21f247617dc8a54cdd806204e253bc9d514ed313628c848d29a91e063c687810e81282e3aa94b4852f0a5c5054c419dca5dd46d14ae598da158462f4a17864a52b439f89b50b0d1f3e57284e2870b0e1457283850e4e1a1c3e784e311320e124c1c6c9251615f2315c2db07565312206c7b513050e1657c838515ce3374626840d070915a63a397b2881b1ff40c996991ab6310487f976723ea05a48f8847301ee18ac4d88859277e10348f88a1723ea5cdc1e68761260625c440385690e8e1674bd98d269ab736bc6f68d5f16023edc4ba891923ee357c6f497671a524d2c27a8eaa881b10346f54cdd989a1ff432e4c71842e0122626c385164209dc5258193037e06f4062953703b602b40b68fbd0fea5ada620d767075a32d42ce8c9c89c30df42704c358e521cc43d04c179f7a5ba25fbc1930b092f5613b80369713095c9674b3196620fa41f390dc966343b41f990e094971eec996465d966219724c0d37722410e162718385019623f60c881be90c3123447e97548cbb292c88d438590c20e1432e93b119a519761c2865d130216fc87d4981870a197487e85cd23e519761c28861171219742d189808cbb0e144308b8917aa1ff432e8dd9079a1d843eb897311d636142719291281210e46ab89c90886374a32ec38510c2162c6d18b890b160f3432e89010a32138c0659409037e350c0c0965a97ab0e144308b8917aa))) (q (ReplayFast.packedGroup 6 0x32645c38a5f1a2a0eb44f08d0f0d5624d468b8a5513bd278668a89e119320eb45c387730ea6280c4f382c91a262b046028be91a2e0e343af86531a21279e50183ad0796279c1b083750fda2fa2501c3ad0c7a198c6899151127e186693088070c32183a4f3c75304e6106c4f38d17126a1a9c5608d13140627745f44a038dae228c9be92d912f24c9c15e8e051a21279e602807d1a25278664c83ad170e09cc5308a5f18760b749b688a326fa4a3496c891912f222b44f08d0f265e345c6028d1305921b34353823d143a3db454391510de20d9c0b380e92315278661d8b872c0232624efd2291a25276e0f892291a2601f441049d98fe64b324e7c7eb26cd27063f588a48e0749fc68a859919f9052616f92ef1386052438147df8bca1d9474f895887930b8c3ef413182620f224d8c1810481117628495d508b90f265b183c8935f09ec5ea46ed81da1344376498382be042ca44894491f31abc3558d2e91eb1d1c3a28d92860f1fec18348e7a8ba181497348d18c0a0d6a054c3b1015122661e883d316cd0f265b983c9170104a609496fa90431fcc2ef47df842a0c923e7ca4312e91e26a6e8c2e8f030584a4146558ea6195435e914c8eb30d9c12783388eaf0f341d5864e8e831b34468473d8bca1b4c40d473b9e5e3d9c7b94739976e0b246ea42819ad60b245cd401380260a02397c0131f191c9e0098f4c8e4b004c3c4470780263982382c0131bd51c060098780850b004c14246f58026292a375c01314151a8600994e68d33004c75a469780265242347c01315851a360098e2e833b004c0ce42af80260aba343c0132ea10d0600983408ceb004c53e467380261d5a300c0132d0d17c600992ac8bdf004c99c40ab802602aa2f6c0132569048600981208637004c18d431d80260c722f5c0132a051606009939689e7004c50a44e98026525a259c0132585106600986a0880b004c3a043b5881211221d3c68d0d2a1c021cdc02f006a127433a42cf807a0b3a19fc2c908050caeb048980864f027c6bd42cb8d52332215ac72b1d7d0a5e0438f54848316c44c1420f8dae0ed2089c33f022502ce05988e68403039c3004147875a5c52050c6cd0141006e2b6801a82531adc39c411f82d226c2089c25d227102c623e89de811b118c04640a7877e3562051c8f5141902861e592de80371c8c4ed401788d6005a009c0a10026028c03d801b0e5e1cecbf68aa88027028c6cb805b00ae004c20c8bc5014e298a051d27b002610645e2889909c602860f8801b8162044c39e80a1028e0c941478a07023e1e6400d80590252016c3ac80130082012c02b80a319e6204c42f8859276e01545768ac91b722bfc96e8a6d0b9e38720a3c0a10162044c503811f0f32006c02c812900b61d6400980410096015c0518cf3102620e4b9e956700b6016402b873d0bd617b419383291d4227044f389eb041e2fcc77d8f1912c6393a00dc0a10d0e26bc44c801b0f9d04a60948259049e3aea094cefb049a3b3200dca07023e1e6408980b1014215ac3f98129028e0a3c00d81be828f13a42f685ef27221cf41928fbd2a0a090437a83e5104104a600d81bc823f044c05880a10e7a1a1c39387c9023e04a4192828f15da051c00985eb1c0e1c920a3c0a10162044c39e8129064a0a3c08f805b00aa16f400984191ea23d0c7128ce50fbe38ca094c11f140e0094b2180b12a9a044c08f80550402028400984191d42273c09489e1028e2f144e5414789e63d42094c11f140e015410089cf0bda27ac02d856b26d6276208fc0a1023e004c20c8bc50d0e1c9c3e48a02823f02c4397872702261e8c503848319c615cc24a4113940e1e743cf81130252281c3ce80a10d0e1c9c3e4868f0226004c20c8bc5023e54e4058869714ce06ac14b84e282533a6434786870e023d847a885cf1621044e503879f0f3a004c20c811f2a7201042f685f10bde16f42b593910966044c1ba94f7015a04a474c80a3080a0e6a089ca070ae2047c0bf879d0162028439787272c865cf40898eb1037d047e05080b10e7a047c9518127851e070a08fc0b1014255345338a070f3e1e7434786870e0223e4058ca07016202843ce8ce8816302845708e988143004c20c82cb056a0b2c050927b028d02862f685ef140e031c9c883a70f32049c3ce82cb036e0a342de81ad0162373c094832b19e65414050811e86573ef405681d728b90286050832b175d02c634b869901622cd40ed440582b639ba1d3c5dd0d0e57a40a382cb824e004c20c82cb0526399a165ca07018e0b2cbfd927b14050b2e09382cb0d2e1cec3fc8581052606ec57f801b150229742c98a688597281c06382cb2ff61a1caf48a0285970b2c5038127052615cc39787270ae2035c2f685ef018e4e4410080130bda12545318aff14ba295c53a85310886391a165c127052606ecaa5801a856b06dc7334147835a2baa093c147140e0ad4343868f0e0a004c20c8bc5024e031c93d87fd00fa0b2a15ac6870d1e051c382801308322f1409395e9056a0b2e59b86731b19051e0938a07018e1a3c34384830f321c1c94b8574824f1a1c34784050e0a0e9c5038147035a3e4c2de85ed0bde031c9c88a8b0f3a1fcc7738127193e06dc16586eb18922f2c7b18e948dd73bdc7698ef90dd63d8a624c16707f22ebc0298ede975f004c20c80410735) (q (ReplayFast.packedGroup 6 0x41e8d284cf2365021e123808b010e023c8c38a9504ca09b408390e9107621bc4be8ef5235a03dc897803f22ae0144b658eeb28ce520c0ad816902c242648d890670222109c5088b4f128e185c31b8dda92fb46b407b826d10760994897803f010e023c0458a9522ae014412396cb1dd6519ca41815b02d2058484c91b120ce04442138a1123422d3c30b8f0690df461c136883b04ca44bc01f8087011e022c54a915700a2041c87491ad01ee091c43794830b9246ca437c08700f2023c0ad816902c242648d890670222229c0974851835642fa41dd1b508ea46b22fcd46303d5041e043808f01162a548ab85f9038e069c0e4900d020e3eaa2fcc3e7008a4264043808f01162a548ab90bf107606cc0da90671f56056404b91b314d215e48068185039e21448cc88470bf120ee022909904ca44bc043808f01162a548ab919710763884833483b836225f23b5cc1f23650f9e0229099021e042c50a90be83070be48cb40dba17e46cc033c579030901160e681cb201a298c833816f233201140e290bf2366043404d8a69232e0e0c0c1885110a620ec4188a2d230e019c26a91ac80cf026ca0180db00ca0aec3b5915705e65742022c32f2332298c83396cb038a054c85f91b32b7e043404d8a69232e0e0c1f38a670306461c033885110a60d1c437883122ae011415d933716fa16a45bc4a69836a297c7d54a6787060f9c0c1918710a60d1c41895a922ad298e0e6919914c6461c0d983e7232d298e0e69199034a42fc8d98a6302a65b8cb1285791eb65ac2531c1cb201a04440e691991d12455c15d81b118c23eaa530c5470639297ea1591ac94bb075c4924a4b82c230b250ed5e1234128560d290669407069c7d549e7834a42fa4c9d1a12bc24692253c4a7012e1f3625a9421016d0a768d889930356419c3e6900d01d20a723e6c1d12366426429c8982853b46c40c889930356419c29681af232e17340f2813305e60bf489785db053a1f345ee499393263eaa4e0d1452349264e8d881690b9a03bc0f58857276e46b42398787023e40340e88ec29267308c42a489fa0ce06ac7d5489981ee46b23fbc66f1ee91f8e2e197168f933bc476e8ef11d9d1d6e4c98fe6832f0ee40cb81912909199617c885c852b065c13c83b91256085c06582952cbe562c25f429587aa07dc1dc827912564b547f84197832e06561778195224d065e06583b904f2504c332930112563fc413186c3032e449c39982e70eb61bec14a419781960ee413c94130cca4c040ca81971f0200da3adc66526ee0b5409c810529d206e42158f128d6301eca2744b98d62198c6f8875307aa1fec75382952cf2227c01484b914250f5606583d50cc61fecbbc43d58ff60f52385c0f72d651afe06390828a8b151428d80c70ad61394345848f0f92138a311c4b5169101a603481ea8bff3fb42c145f9821e0cdc09f45898da608ac31144c5a00e0ccc7f443bd8ad601f21dbc0571ca10e861e589330c1d09fe2628cb504fe5b1c6c8427f877a363c1db83a1098a32d45fe827f173e1b5c2fc82792c66315c1d887630e150ef62628cb503224cf21dbc4c52c1632d213fc3b71afa16c42d98d711a7e131465a96ad18ae06445cf932f12e6223413f8d8f077a5214b7f8d8b1c3e58245fe427f973e131465a96ad18ae4cbc4b8880703222aec13f85f90bfd0ede5cf86d7098a32d42fc8abb195a16245738d8f18ae22641d483b70ec60e848ac45ff97fa0e84a2f44c58bfe315c3868d910ec60b742628d8d0fee2ff42fc94dd12ea4b6448c8b9f282e0284b2783ad044608ac31e8d8f1b161afc7608eb68e1b1fdc5fe89c11b1e1b761d685ff098a363455b8b9f143a29546c445ff898a36343fb8bfd05be17fc31e86dd07c60dd4b5b92ff00f91b762ff863d0fee2ff426289c328b21ff22ffc7f717fa0b7c1ba85ff07c63304b6981490fd6363c50a875b1af917fe2ff87f7077e2ff22ffcd910fee2ff41ba84c51b1a17fc1648b9e8bff1fdc5fe82df064a081c2628d8d079a17e47048cc912821c3448785ff21de3622262c4c51b221fc436e466b93864d54977866b29391b764f383ad098a364436e85f90fc6285462b8d7d180a3c246c48d3f173e178c24686d9140513164f385f9075a13124f3c7f717fa38546c747f78fee279c93c8d8e93cf17e4a50895f05b60eac52e47f78bf2292c6c887f71b1e20145cf47f78fee292c6c883cd075617e46c686c913ce26eca0d92e526fa315c4bc9327260a362c3b08d712c4a35f424681511a7d292e52582db0bf2363c1d794a112be2976946860f173d292e1d582db0f6a17e43b687eb1c8a41cc5cf8d3f1a02183c36c82730912228cb44892f1b16178c30186e11b1236343f18a1c94871dc4300475b9a7e17e45cf8613875a09cc309870f0e261d6c7984a1d973e315cb228ed6942b17e455d8ab7032648a45cf8d8d07962954af98d8917fa1614b248582941b49fc6f44a0ba4fe377a1c5c38b0af915a61d685688e2b4df438a4a07a4fe37b2501c7b525d5279e1398b9e93c303a407b84de93bf146c4da8fb0872f5afc02d839693b7349c2c58d068ff3276c68a87030ff2276c93c8d1493b7276c3df89de93b71c0c4ed8d172c162fa41dc874907623f849a38b87078e30ec97486d7265e344caca89730d6e0b1444296a92c051c0e3818d0c93bf) (ReplayFast.packedGroup 6 0x13b455e4015811e403402290e9002246cc06d906702da060c44c91ad0b92005407d8eb31122118c23f8483234a46842678409095a191428587ad169e23740b388bd230e0c640464015811e40348d981d1217e01140eb80db20ce060c87491ad0b9215e444c91992d963bac7d58623096a129c0368167055a00548c38823103e20a421388bd109a238448291a1030e142c2d083eb08460e2426984cb0f5d060e047900d2366074485f804521d246c40b485c7030646b4239829d1f562d2408f84a1096214dc4c9429da36246b42398183011e40348d9804521d2171c06d906700aa5b2c08f8535138a06dc1c2426d8a6e047a0c1c045113243a206dc04521d2226406d804521d205842fc91b281b7023c80681d1217e215c41c80db27fa46c206dc08f201a074485f804521d220e4ad781252d9605cc06d80c70aea11fc5ae40db808a43a40478a5d2019023e0c180db217e011487480e9011e074c84c91b304da06b40d790671f56170caf687c516ba132426c80c7138109b68cb804521d2036c85f808f03a642640ad91b3030603a4b6587e310aa215c9d288390c6e06ac8d690671c92258c55691a5230e14d423d8f36811f036c85f804521d2023c075c1ad1249023e833808f10ae4edc42a939d01b642fc1369099236646640c98191008a43a407496cb124a06bc7d585c3012a378405b83cb01d612844528a04811f01148748161011d09b606d90bf008a43a40ad8925035e3eac8d681df8f0e4b14720418381b642fc0228182820f44a42dd40db808a041c06d81df008a43a4775811104da05a40b391b1230e0d445308e4c84db026c02290e9070646ca104c0c70ae9077e02290e903be419a075c0450022466407582bb02e2455c1a3837e83bf46cc52591ac828b05fc5958574820f060499940db808a060406681de811f1f8c8d9408782ee0d7a022d1b3008a42640088087236205f404790bf01b6403402a80fd112202448d691a508fe14f48d0861b116e242408340db810e46c402290990022036c29e91a500b611ec70140db819a023c04391b101b611fc23d8f7681b70044701808f008a426485f810f010e46c4b65805b234a13640a288490a86461c06d8f36828b20c430b40db808a016c152808f217e5b2c0c4857915262bd427787c71341023e50a81c7201a46b426a866f010e46c40be804521320044b658159021639248d2805b08f62244a1e8fab2b9620bc42381410a6a4a4a043c08f217e0694043408f808a426429c810f0106036c4224087808a42648338047235900460088045041100463b5814520ce021c00891b102d6023c85f81c903a6075487490992366403429c85c701d208d69c58aac828b004404790bf028a060e14e90e8828b023c4f34011811e42fc04380111f56069c0d783611d4900460088087028a152c84c820902ba060a104d099011e42fc0438361039206940d4823520ce19948cb4183a366023c85f90e910760754806809507050516b658b90811f021cb65808f028a09b48748045213205740c181b11f56025c7a78535041250a2136c145010e0d84b6581e504d913c60638b9083075b2c8338b910a6a031c0c193a8828b023c250808706c246c40b584f12132011427b8fab028a215c41c87e689ef01148748b490b8e46ca0a2c04521d205144c744f1810e46c404784a106c213c487484f7276e20e41568fab0fcf4ff4500906689ef021c27890e9108a221c8d944f1821e05ac06d884502820f9e29c91b281b720e442783e701b63eaa1f3c1b127fa419a1c1c9ed2359023e043838321d2059c0c08011011e5b2c8d983e72132170c2bc85ff09e21324295900d03ae3f848cc87e716f913c6b658aef15e634641238d51235a13dc27894828bff5a642ff43e7a3660e0c8748011048e46b42e489cd14390e0e043804507ce42641c1900d039e466452d88451072213c06d8fab036a06c48cb8a2d20cd036e1f3818101b50e0e043809b070618de7d58a5f23650e0e022909902ba06d40d8919720ce0be459882098af246ca008d1a5041242fc00890e9010e011484c810f0a8621bc7d58845109e46cc2bc8637039e46640da81870706465a437c087234a00448748209217e011484c815d2366192e04b8c1e8c2f18c48d64543808a42640ae81410a7a46ca008c0110c2e49e42a14617810e059c10490bf234a014c1238577235a519c23380f71c82520c42a884d2aa5150eb6584e2841346940438361041242640ae85430c2e192c7d54617810e0d848d28209213205742a18617096a46b22a1d099034e071c0e48fab201a08d48d984d90a7a150a41dc1e50ed7021c1b080ea8413021c1b08045041100468d28011008a43a4043816709420d840a29467008a43a40f5885b11be46b4add91b2828b011487480e9201a075c075401189424694043909902ba05148748617217e043c8d985c30a7a307c5a488c900223eac71184c92dd1185e84c91b321d20a74043815d06c214f430b900d03aa03aa30bc08b011e5b2c07487e312662c7444f4145810e42640ae91a506c2185c806876b217e072411a91b30a7a13640a288491062572c501476b8c2e469431bd00d0136021c84c815d0ed5185e043909902ba46941b081cf038e46cc11a90bf0a7a051442588ab020e46b206dd0bf012e036a083c107084109b65c880c71d49)))) (q (q (ReplayFast.packedGroup 6 0x2f842298ca1098e33845609247161a199c15544c7abde58f45074453997a3c2437297a519c2114c3ce879b267e3b04b688cc71fa238d42d185610bed114e37297a519c211341df8cbd0eaa2dfc3668a4f0f722864265863d0cc225ec48b84c7264a329422986c3135e1602265c76d267e01f43d344b7878e12dc269848f0995134e20c86c30997163465244b798660b645bf82c904e209dc4478ca12dfe5e946638ce10ed214642f186a50e9a129e48989368863123c3618418848712cc1214427883a0f9c2c785991c5a4904659441d87ce10744a69733168510761f3894d19b50f9e37289888713353c52243839eae56621a8cd6b1982323a19ec19324825a646a1859719f10bde2c285830d261cc43f041b7835a06dc5ee41ad855a0bdc92083ab035a2fc218bc29318510bde15681b717ba4904652859719790ab60db8bdd0b3202a2152c6cb091213d426f429397c63bf211acbe3185106de1d481f1032606fc0de9699182d06b62cb8c0083532f5c5f841838c1610120b6c8a312ea501a07ac25504b21bba078d7d305e9036e24582408177164c13f40b98c1a278c38340b382220554ade8a60811f023c02d90250172405c0da8f6f03523fac02b8fe903663f8c0ac82ac811f02e480b80b320223fdc05d808f062e3f8a05dcf3301ea0a4c008408f80ae3fa4085803d02b602ec19788ef10ba04fc179808f109102ee01e80b32022016c8128059200e015c7f4807700f20dfc17989e9275220f429d8f87205a1e7c81940b981e20eb407880db01763fdc05c81a72c12032c512859d145d03c605d8ff7017206c47f180571fd2036c4528059200e00a403d8e211ffa087c0658b2908622a04811841f15a9036e05d8ff70172069c0d88fe3075202cc8088059200e015c7f480771c423ff4415927901b603c44ab8a4e81e34f7c893833d06bd036e05c927901960ec44fa89cb0b3a275a05cc0db2e7a3dbc05d8ff701b603c481184b7034a3fac71380b32022016480382f3063202e47fe40f181763fdc06d81a51fd6389c7b780b320220164803802900f603c417983191ffa10bc25080b881e35cf406dc3a90166404402d902500b2401c02b8fe900ee009c7f18e211ffa036c078882b2b224a6c819861f06be5a044f583b1166503c6014807b08663f8c02b8fe900b2401c7108ffd0166404418583a925ad036e06d82f301e1036e02b8fe900b2401c7108ffd01b620aa078c0571fd23dbc4f4883d104a1f2206dd02300ae3fa40ac810b0166404402d90250be6036c30a812c8177016c81280571fd2056c05d80f11ffa20ac2f9816d1ede3cccb9e8fe30306408c20481ad253a12c481441ad80b64094811846500ae3fa4059901128da036e06d8e748307016c8128059200e017c3069033049e11ac20e84a10d6105b60788ffd051e0fdc00840f181e23f8c05d973c81e3016480380571c423fa205dc059200e015c7f480bb1fc603c479980f500220a3c7108ffc81e30bcc02b8fe901763f8c4f4883d104a20e401e815b00b6409402c90070052017c7c3903301e23ff40b6881328860164803824b00220a3c3e48f6e82db016c812802908ca0a92078c2f300ae3fa405d8fe313d220f4433805927de401a05dcccf00b2401c059901106323ff4124803f00ae3fa40ad805b204a017c81484671cd9023e02b8fe902b202cc808805b204a016480380271f0e40cc047879f049240b47fe852f0705023e02c900700b6409402b8fe902b23e1c81980b32022017c9678469011d02ce02c80571fd2131411a80f10166060c7f140b3836e3dbc01d823500b64094014807b05ee3fdc059816d08d611948199023085e510cafa84a11ffa17cc02480ba82db08d402c8057200e3fa40ae816d021e0fd47f581ad202d0bde7b780571fd2057402d9025034a3fac156c64b206106de0d881b705ee3fda078c2ad1ffa03c414c828f202e050e1f9801081e30bcc01382ad1ffa08d402c8057098a401c1268fe902ba016c812805f1ede00ec1a88fe302860be44249017051a0044078895b1be611948198383ab22408a1a8c2f32e790bde1fa9016855b08d402b8fe902ba0bec17b8fe3202e06cc0db81ad1fee3dbc7998feb1c4e555c55e9429108a163458b42a5a886408a11ac05b204a015c7f4853d206102ee02c900700ae3fa403a8079098a08d47f1973d05e6560c432882301760a7616a8010846b0bec0c1d3b3028505b612683331a8d036e297808f8f3e40b2046c051223d01a625687ac808b5234a01401590964e9447d885500d2159a008d1ad002246c4239804521d217440468fab01de005484c91b30a72047a046c08f002246c402290e9002a42640ad80db274a215404640eb899254da06dc015213201148748945157a2144833408f802a426400883e7236102368d680f7284d004602290e928ce46b402290e9002a42640ad80f70022419c11a801521320044833804521d203dc047900d011a07548cc83ef230e05fc8d9815b2d9614f48d281eb08f624ca046d1b3002a42640089067008a43a407b96cb217e0d2cac388c92aae469429a847b1e6e0d8c8c34011a366023c806804521d2004485f81d501d500460bc804521d2005484c815b2d9600447d58d9d169214d425888cf2341004600a9099011e403402290e9002203ec759889108fe46948d0853d0c36) (q (ReplayFast.packedGroup 6 0x139c2c98a8e887f015402d84e7154e10c62cc8a8e87cf2a44a248a92871f016402a861f200a13448ba438980b60154915902f09a248d21b4cae32ffe2bf21b3cae30ac22b3214ec09f15b501e602d80590db6576203ac6e900ea01e4164829c86a31b2ca66433d8eda1fac97d4329837e196c0e142618ef61b8cb4f933f09064c9413083292eae05ccb10809086534cfc37187990e521512163c6e900090b0e9148005af320012121c5250809028eb399246800b3304002824324ce0b1c0518c5d0b2631da051c2c70486499c00283e71982028c16185f30b261a22051cd830b32028a161c2c7058625346d842c38486499c4a681230dca28ec24782c707ce090c9338eb92baa0f1c3bb800519821ee40a5892308a623d466f8d931bde0b74139851705850b1e37282431faa499c00287d11b3e027c24842c38da61d9c11595b724ba10e443d82c2848700141f38cc10dca13243dc894d12460b1c3ba844d2c8a0ca45e48ce706a236ec6cf8de91bea1ed416e87690a2a178c2cb874b278634dc450848f1476566444e84ef086230941d482428653253400283e7055633041639645000a19041948bab18d658046d94329998225341639645000a0e2428a88f525310b1e4a68ec7078e00141f38cc109920ca45e48ce7167a2ce41a88dbb1bf6367c6f487b51b6a179411585150ac23c244458c25058e0ea4122833d1baa168c8bc879d25262e448af82d507e6454a163c51504561b4c2f282dd0f6a227451889a7114622841b38369058e4de49e187d50c4a1d2c21f86508653253400283e719820aac194838f0b3236b21c7c7470a2a4a641c4c59918fd0ca61d68c5d1b322e8cb00889d1462364c451836326f25cbc5ff42ab9976166466c40a3929a370a002c6e50556001405182c90711028e372894d0146001415583ad19821ee41948ba116ce1b7421e895f251a4db41388431071d0ca6372894d000a0aac1d68cc10f7215a44af928d06522dac9b68271086216745c5442b8296115cb1043298b320012051c0050556330437287b901460b2476283c70eda5914491842b0b320eb45b382dd06520e3e2cd8b8486531af42478a3b09de1064138827b071e0ca49be8b5512d64172215c94d075a1a9c3da8cc10dba2dac5dd85690e8e0b744b2893924ba0604289851725122ec21c4c3ad0d4e1ed4366827307960e22051c00505560eb435387b50dca5e3c1e380a30d9a09cc1c4c38905ea1c3c38983a10c1e0334b3788a2871309cc36687b512ce257c96c928d0e2e1c74066966e83430eb411e83fd0e26220445740a388560aac00286e52f1e0f1c4a683890342028c3a9876d0932499cbcf807d0a421e9caf895ea88572534920812287130eb41b083fd115e4984403934903025a6409141a199825912002c2ab000a01f40d085bd01923b1c1e387dd08561d4c2288389096e0b243e589231982129cb228b0d1841129e0d084c9067a0aac002807d0b7a032476383c70fba10ac3a98451071212dc6609645094d12de164841d2d6a2f02253cdd30b1a34d21c4c00503421144164842b0ea601f466086e509921ee4636833d18f2168c2c68c47091e591457291af07121a1c9224451834216f4264833d024506860d0894d177d0686002842b00fa0aac660823707960b2464087cb2c8a30646f281a1083910ae00282ab0f6a3304372894d0eda5e3c1e3842b19022efc6ef8daf09a61c3416e82730592178c35287690a2a1d2c253442b929a132419e812309920cf4215938d1b9910ae27684cb0eaa0b24155827305ba132419e86e52f1e0f1c3b6894d1246001403e87b519821ee42f186a5098e114427b8da91b6e12dc22689130e06228c51d889d09c20ea43d3842b26ee197a27bc4c70ed247b427b445189da131c35285e305920aac13984c9067a1b94bc783c70eda248c66087b91b36361448984b71146342444e8a3b08a113de35285e305921b94bc783c70eda1d2c2cb894b126e21e448987171a6a033446a44ed89920cf4002807d055633043728c6d19122dc4b30867d15ca31e42f185a3096e46bc6239377091e28ec06586c3148a39fc26044cb85920aac13984c9067a1b94bc783c70eda248c66087b90f96307460985e30d4a27e425b8c2117e2244c51d88a3113a11461d4842b052f0a5c16a423783e22082002c94d099657541e386e51faa1ddc1558cc10f72248c276848f1476052c11b843908a213dc361830f083209ec4d7814f09ea3e243c793c90d1a048400283ab16be30845e984c718390016361841904e20e3c451928d26f222b4002966105922f1c5e186c70c4100160028401050a5b2227bc6e509da123c3dc84ee89eb1d54583840489df1b0c13b8418846f1b94276848f124657543bb87b92fee075c187855c82975bfc9928457089a08dc765814b116113b693384e289a732045df8de5098e377a265c9230f721b943bb9267129a138c229c48f1476114c5a344b78a02122c6054453843a09ec13b8f85029d10ae065844d26860a8413b94f1048744f42708242861f1b0c20c827b061d109e17183bf2c1e085419282450f364cfa194c42d0ea6491c270821f085600dc58384b30651090e3aa827b048626ba20ec76705921f542c492f70cee3bca155c76d083a16f476383e719821b9426487b9084e30cc5278b7f05920cf475c8cd3096e) (ReplayFast.packedGroup 6 0x2e72130c45704c113de380847d0f1a18b42a78f7c89eb0b6c1d5820e89df12ccb174003800613d2187c003061d0a560018294832f000c0cb44ed8006277a270c003135d04a600181288737000c1cd40138006004a269c0030cbd132e0018f84898f000c7a444b780065cea257c00309c10e160018384894f000c50b439980060e6224ac0030929128e00196368923000c758445380063cea060c003018111460018d528783000c1e0443f800650f2218c00313e110be0018c82883f000c3fa43f3800626d21f3c0031c050ede0019648814f000c05343a3800635121c7c00319850bae00182ea8713000c4fd436980061eda1aac0032d050d260018b268673000c59042bd80061fba112c003161907ee0018b0683b3000c57d414f80062b6208ac00315a10296001935e813b000c0a7409180062b12047c003157d01ee00188a680f3000c509407780062ae203ac0031275016e0018ab280b3000c551405780062a7201bc003006d0156001809080971ad42f8963b083100a636480a4804f1b5c15e83f30671008e8b483332379000e01180030052009c0258075132a16744d1404b804e01d493c89b88053008c00180270052128403a8055011e49e4a0480cb154e045402d805518363f4a014c0230006009c92080751346164c0118003004e01d44d440278746248c54f402580fa08da001c36903b2000c01280291fbe3f8402a805b00ae5d7c24c8595004d00a601281d90052012c02bcaab07a62672025d7f915120f4c4ca402986d23f7a012c1d906d21ba4011805b0052015403d808f2412480c233802520f601dc25084ad085e4802012c02505e60da4011920900b6480c2338055011e03b402b90a90006076437489e9107a237c287859b0a1900961b480232412016c901846700aa023c076805922da015c854800303b21ba4025973d20f600f40ac80250a1a144446d824b04924edc008913f06920a3c7e0402580b6480c2338055011e03b4374802500f223742cd850e80f3015c8548159007a01648b6808d0cc6484203bc0ed0a1a236446d939d276e500c1a490c703563f02012c82b227e01648b68249007e016c9018055011e015c854804b004a5cf483d402581da0564396859b0a21000e0ec83690dd2008c03b805b00b2012c012802900aa015c03d808f00061acc9878fdf226e04e4415843320aa01e4854920922da480c83d913f240203b4233810b02b207ec1248409103201c4409851100322334251841f095e027422396f5165901e60018fdf071e0f4c491899c80070e24553805500b6390c047920901da016c901805922da015c85489b9076e286c03c835516660894001879f24190ede02c916d00b608ac248438f937a0f3c1e58a1f2dba294a1c4c9b9079e0f4c1c48b4a83b3016c011836900aa023c1db838f07ce0cdc15d81d913722634aee8f9d08610f9e02a808f00b6015c1f341d986d2008c0ec43e7997242c20eccfdf071e0154047805b076e0aec1f381f103b20644218c9bd079a26421f3c9ad0b32268a1dbd20909a2480a1b4c02300b601541b484e70de648a455583b7152e169c2d583e6876f48a45558a6b152216c421f8a9287133e7450d4369a4520e241b48aab00460e8e02a805b0de50e3e02a808f00b601648b984d122ed0e26011836900aa016cbaf84992ff23c247394369878e008c02d805900aa272427386f3245a45ec91b83691536187c4ba89871a5a198c54c8389154e1d1435585fd071e12b41ea8a56871f015402d84e708622a5a1c4d07314ae414c5474369a6d2408454d43678b3a09fa14ec58f0175009e5858a3907b226a2011c0230fe6015402d84e7004e2a5c93f8aa7004601dc02b807b06ce2a4414e858f152649040c98a8f0aea295c2b092312056433485b85031ac10d9e54b97ff0b1e2a4a14ec5a308a62a4a013c02324fe016c02b8027053a0d9c2d483690aaa114c56e4369853a16a4914836900fa5ffc2a643678046009c93f829d07120d9c27d838f00fa3e24bff83a323de2c0c1d68a38871f016c9118055204e015c3ad85551db6057c29d8add2ee2064c864436780ee016c02a807b15fa5ffc2ba83671db50e263f88022853b2bd458d924104fe16745364027804649fc01385a50b5e2c6c56f83b7135a48a458980c70d4e0e8c3098a3c804f008cbf8927f00b60154013829d1db6114427d92230b161e64563838f071111469148b3f0b262b3214ed27f00460a74013805b24fe015c2af85550b1e2ba214ec02700aa016c02b875b0a6a0a7427d807d1332488a14ec0270b1e48a459f402781762c6a011d27f08a2008c2bb854c804749fc228802700b6015c011959f0b262aba011d27f08a2008c14e85af091a015402b8fb712e24c740f894e303b5009e011848d00aa015c5a584a7004e2ba43fd8b3f03e226c40ed44a795aa162c58d449193922cca228d27f08a22c0c21f8b1b08a74904703445188a2114c13f843f1569114e55a92411bcd11462cc845115ea16749208a6c88a349fc011805b00aa015c21f8b0b03e2076c0c0819114721144acf8adc88a316d40a3443f80aa015c0f8976a804f016c02b959e8047015402d84e7004a008c013802915562a9c21f8a9708a22a4c22987fb2f9d114e02a805b09ce2a3c02a805b09ce589454887610e8e1b2435397bf2d2e28a2228c05500b6))) (q (ReplayFast.packedGroup 6 0x5cc700824704aa093412c82511daa3af478b8ea3069a0d4c7de80b909061c1c7868f0500aa29c42a38103252638ac0588e130b7a156c785415d80c23bb419785e90bca057443582311d7a0d3c0b1c3ef1e01057602e88551e1a3c5405bc0f7168901861a2834728ba3ef202ec5e90bca01ac02e8e8702c2059c0ad8e3f1dda397c030832f068e3ef475e94350c49018602e8e8702b6397c0b08e3f02ce3bb40b48f1102ae3804059405d80ba071472f8159034a38fa02ec62300ca01b42f38e7900ba3bb40b5816302ba3c4471f8e5f015a3c540e585350a9638ac785804589b2011202ece79016e38fc0ac8e5f02ca3c44086806100ba17a42f38645124e1ffc328c09b0c97072c71546458f3e3c5c036806b0bca178c32640b78c460194030805d02ae17a42f381b11c26025c322864b1cbe043c3ff881f016d192e0d88e13039a072c7808e2b22421a0c76a464580ca01ac312886510461912312c5e90bc60bcc18c86248c8b06c47098097016f02dc25a8f0c8c47188c72f81591c7e0194030805d0bd2179c0d281b11cf2384c08780970ffe207caa74641812e18de0d88e128c5b069473c462584223a8a311c32f00ca01ac2f485e5038a07340e58e791e0238ac04d86231d7a08c441995a88c47072c7158f15068e3bb40b18e3f0362384ca158f0c87ff16641dd41e786da079c1ff4621a90605a40ad93588c331dc4ab945fda7f6084227fc0f7099e55fa144c0f705110c5e04b80f30f990a4e291803681e313fc18b83d501e20c5c2c9858b2bee37b211ac29304690c5e18b84ff24fe065c675859301e10c5e078859324fe37fc3528c2907020c5c27f80f10bc60b6c93f8517281235b424686cb179a4ed4139860f0e2a210a078c6030bfa32fc601874d0d560ebc16d8ba7079603c230bce352b4d17f60cb84ff8bfa164493f8d0b0aee13fc69d46158b22180e93f8da28bfb0eec93f85951b4517e61dc96048bef49fc69d41dd83c6077407e80e28aaf155c39f8f708be716342c8827e8bdf17bc5bb85930b3a2dec9208b748bdf49fc5bf41158a3216c414540c3818604522ddcc3f0b5a30da2d0c2772cc500be017802b017e04522a6c4b3024206e2288c5a70b6633c2048c0910a21151690385cf2209150e95c96ea86e30dc410d80d28a231dfc375414ba64a4cfc0a8814b1fa23e2c06282a88a1b12cc09c44c38ede19521ddc33d24fe342219ecb85060e0eec5f3946112d622d44af924b12ce24641d886a7067a342c16483d32d9a5bf4bd884010ec207942e487f904fe0f0e2b585d887770cf41e18d0a867b0c1c1dd807d0986342419e83610fd6273c64b8307170a4dfc4528be689871efc261850d192e288c271450d898609fc18385891709130e183802507770eec13f83c58ad608da1ddc30701921fac1838b851a121624b638c968747064c2764307860e48a46834307860e34145c286d31a161d7c1e983bb1a120e8c9818c9712e622341e28be71c3e5ab461c43c59a160eec68483c38746582c64b43bb9a0e2e1468583071a0a1d7c35c83bb07862f9a1ddc6b907520e341dd8c96860f341c18392291a150c1e1e28c972d5a130c183827e8987180c68489c9078a325c61c83d10ec657846f88d030d561d142c7826f0bde5a546768be70daa28da1e2c6030a190e8e1e28d070746130c68143c58d4e0f12286cb851a12269435386ab1a060e8c68344c38d560f164d28b8487471d4c1d18d050ede194a1d1c3cd264e25c41e28d0911d20e8a1e2c97124c238545f3959917090e8eae08be684df09bc1d483a3078a14346c3851109863612286c5431b060e8c2a2850d17f636146598fdf180a0f1c6bf86ab2be62e722a1c3a30a8a0f1413f8d850b4232ca286c3bf04dd0f162868d87078a360c1d1854d1b0914361d18d85078a360c35384c2878b09bc1e28d8707aa253467f8d3d077e30146bf85e3074636142a28cb317f62e7413995990db227f21e2c3a31b0a09bc2a28cb314d635bc1df871087470f14137c26f15f23612137c5430a8a32cc1378c550b76361c52089c71afe57045fd426f8a1a16ec6c3826f17f6130c35783a319fd16ee9148542898715142618cb28a87360c353854519660eb42a18d830a9b2e7436686a70a8a32cc1e582c90b0257cc43c893f17f6028437782230c7a2b04b3e8d7f29d63602286c54519660eb43df85bb1b0614342dd8d830a8a32cc1d6895f251a15346c387f1173a22747ce8c548a9b151465983ad0f7e15322a1c5431b0d143621e8d7f180a14346c345bb8a8a32cc13f85a1973a162635383ad07960b242c088af127e10042e796cc8b030eb430c423f847e1fa22a6c51109851516b568544898726945ce43a3852a32cc3da94091a7a032ca2c83bf044a36146bf854d0bc61aac1d18d83098641145ce8487122a09cc92d43a3a8b20a546598d85173a1a9c55883cb14aa57cc1d1454d8e8a1d241d1cd7f044a2fea14ac3a30529151613c8c552d8e5f540c88fe1032e361c5fd9127078e2e7467f87630e561b5c2a2927d1b0915163a486af146d09be1d896ad196626dc6b78a6b1b0609bc5ce4543926a2e72288cd850d5635fc286895f24964a346c28511044a138a288cbfb0a2232cc4ee8b9c8a230ee45ce9347265e3152286cd8509c609fc21e8d7f044a2fec0cb8cb305b6502469e85ad041e) (q (ReplayFast.packedGroup 6 0xe601c8f14814b029474340399cf23c3401c8f1108e6171406c8f0b0232072c71584d5287e51ca08cce791e1a00e478885c508e6023c76a80f900c20174743811903ae38ac52584d5013638fc06a80ad105e14d47a04119814a3b5206ccf0d00723c442e2847300ba179ca068537118a23c42b34039811e3b540308e0102e6036474380391cf2047c71f80b302c500e6786808f1daa01842f3811903a60a7c0e88f15025e3c0429a8e2b1e160adc32b948b0071047e06c8e87011e3b540b2809b023d059608680d91d0e00f423f81731e1a018402e85e90bce05947158f15016e21543ff805300a23c2c75e84590df2037c76541659e1a292c78a40d99e1a023c76a80610bd2179c2f281c5039a072c73c8f011e2a38ac56b82b7009a026c78580d9025e20b40848111003200f471f416387f23bb208fce2b03ae02961f88f00811f0594052808f0a6a3a1c7868f110ba211cc07b8f11023e3a1a047c1651d0e3c340528f110ba203dc030805d0bd2179c0568e3f007a058c715804d011e042408c8e79013605aa047c1631c56013403080ad1c7e00f40b28e871e1a029478885d108e603dc0478eed00ba520402e8e012b0a217c78b8251049a3a8c3478ebc82c70594743808f1dda075c0b1416b8ffe49b2052c1651d0e023c7768f0d00c238040b9847f02d63c5c1358e97014a38ac0818e13041a13a40aa420d8bce14d42a58f151e163bbca45865682d705cc07b806100ba17a42f3825908ea05ac751826300aa29c40818e2b1c26013401d8629012a151c3ff810902a905ae12c8061007e151c14f80ad1cf238fc106821082cb023c77680610bca178c0b58f1108fe10c403b855b1e2e3b241318ebd1d46059405681cd039638fc7808e2b05f60aec88e4165807e17942f181650a8e38f4465416b820a05bc0478eed1e1a0174239816b1dfe015475e824704d6098c0288f171d46097401f890d00e203b4325416b8bce120423c8f171e16097449388c5281a3c52047cf0d0bce17940b88269011e010c74e847f1e1605ac74381c51cf22b5c325416b84d2010c2318f111e1a174407b826d1e29023e786810501fe040c7438e2b1c26025402e89ed1e29018602e80611e22023c75e835302e20d14780816b1e0a08c4123824f04963c5c76a80a5020a03fc0818f0d1d0e38ac70985d105761ea2118c2331c7e00f40478ebd00a20184788832f00ba17a42f2823110e63c3423984f7102908ce1a9808f1d7a0cbc2f485e50bc604447de8e0f05e63a8c124943682d70d4c0478ebd02d638fc088834d0492383c751416b80c23c442378353068a3c040478ebd065e01742f485e50a5e060c46088c310e6210411982bb1c5607440b54353811e3af40308f11065e17a42f28eed049a08c443688bb06a638fc1b78f0508de060a1b7ceed011e3af4126832f0bd21794118886d10c60d4c71f82111d464c7c0308f1110ea243412e8f1709021834ac88035086508462f485e305f608421a9c0611e223bb419785e90bca023c75e824d046221d4486825d1e2e38041a68f051f7a034c3b980b8869b0cbc2f485e5011e3af4118886d1176018478885e70bc611bc294842484bb17942f1825908ee1932047c34f1e020d1c77680611e220cbc02e85e50bc6023c78b825908ee1934494890d125a22ec44d836f07de0fb41798e871daa3ef40b7810504ba38fc02a82fb1d460a3c70981831e0a11e47858f0d00a617ea0c1c5e70bc614bc212408f869e3c041a38eed0c46054c04783471dda0d4c1a6832f00ba38042f485e303061014375860b1f7a3a8c71f82fb0422218c44a836e83070d4c1a68e010e52047429281831e1611f44e945259e1a13de07b80ed0c963a1a0c1c0611e2211a4029808f068e3bb402e8e010bd2178c0c18f050d1e034c7518fbd007e38fc40982fb1e05060e0308f1108d2014c197805d0bce178c020957900e2225c46184250a5e0dbc6468e3e811f0d1c77682511d46060c08e8e0104aa3b543478f0503fa189c3948353069a01843d284f71e160a443438525011e016429a8e7901563c347328e2a8a4b1a1c1c4963a80c3380403085250ca23af41a38eed263e060c12c825104aa1ca408e8f171d463b5496581fd0d1e181c532930a8ca31494126824f0c8b3bb43cf8f168a4b018471f803d02e60cbc02e85e90bca149475e8051046221ac42a86451d0e19443298e2b01d2200c23185750b7a0174b8b46538c8a01843294655816e3c32329c1d10379194619785e90bca149475e823110ea23342f385350a963c5478586571e19191619785e90bca149475e823110da01440308e3f007a179c0e28e79021a194400c4525868e0d3c7768f010a4a3a1c0e28e7902e6179c2f283ed1daa041412e889103963c2c7868ad71c5518962bc826e816314c4058462387da3b522adc25d00ed151e2a58f0b00a601740b2846b1db114961a78f01068e103e1f78eec83ff03dc78641839c02093412c82511d7a3c5c751834d06a6060a0b5d42d1cf105962f385e50a6a152c785846b0891057623f84312b22099c01a81ff087e3c8cad640b18bce178c7708f0c80c33ef405880611dda0cbc02e85e90bca0bcc0ae8ebd112608c20aec06101a602c40ae8e871e2a0444700835303fa1bac19c81b10a8e149470981cb0826103c7158f0b1e6a3c12058c0611dda) (ReplayFast.packedGroup 6 0x405c04d979d23ee3eec0f7805d1a9226140c2839b10a6571441886f32b9501765c8838e809b04740e290c523ee072c0e6814d0336405c8ef85830af239a4a2091f0808f11ec3cf878b0e4e0d1c1a08413117d011685390ff237a059c1b1813e807f03dc8f8403bab96405a01cc26300ed00660228f0500ba38042f285e31e1a011c788803b1d0e006401e803f00c629cc71f8ea30ede390442c88c71c523c5c3c980b90d19006600c8e131e1a00ec743805d1c82215c9db89d080333c3401d8e8700320114782804d0b9e011c78881ab1c7e00e472f810b01ee0174720885510ae216c9d2886311be54a429a808f1e16102c8a295e1099212843d696ab00de3c5ca21879f00e1013600c8e2b009a38fc01c8e5f021600ec7438e2b1e1a011478280471e2211fc02e8e4110aa23149d295290a6a025c0308f0a812f119c083406186424512026c03b1d0e3c3402e81ab03be384a00ccf0d0072397c73c810f003238ac04d8060803300ec74380391cbe39e478680f7008a3c1402e86790cfe006404b8e13009a213c2e795571c82561c29a8855120e023c78591451e2a13242bc85b925ca061a047cf0d00763a1c02e8e4110aa23142f385e508ce03ac22340198072397c087804f0bd2179c00c804d90ae00ec7438f0d00ba390201dc0451e0a011c788847f1e1a00e472f804f00ba17a42f3817d009a39e4087808f1c2600ec079809700321ffc40f80a51c5603f402a82471026119caeb943f1e15029601c8e5f021e0182047c08f036238fa047c0451e0a011c788847f087e013473c80b12d9e1af404780a48163011478284bb22d5029678680391cbe017478a8579128a5dc44258e2b115603ac210408f808a3c1423f80391cbe14d455485d51e2a14f4785840b1c6a3dfcada8440809b011478280391cbe013429a8f150a7a3c2c71a95e1228a1aec0d39666809b00e472f81a51c7e042c01e804f0bd2179c4a288450032069c7098095038e38aa023c04d1d0e3c340238e3f0072397c047810f0c59023e786804d1d0e011c71f80a5011e06943208e78814b00e472f85391e29023e01c8e5f009e17a42f38083108a006401d863680c303b40228f050072397c027805d0bd2179c00c8061108a132426881411e1614d48a24047808e3c52030c5e90bce4352023c039008e397a026cf0d01ee17440268e3f0a5a00e4ae18e5e809b3c342e880f708e6011478280391cbe01740f58855118a013478595e109421eb426491450a6a555c58e80b11cf101362f385e50a761122022c5e70bc601140268f1108de0182038ceed04223a8a026c5e70bc601140268f1708e2018621184ad1e1901363cc8f1a808b01840228e8703fe0104461804d1e2200e472f804f00ba01c404780e71da9023e01c8e5f009e0174461804100e2091c0268f1101d238fc0bc88b9118a3c340478e2b01fe2244052408f809a3c440748e3f02f222f441188b9118a01040838f0b011e040c06c41078bce179408f40e98082230c0228e87009a3c4445d885711724e9446280391cbe013c02e85e90bce179408587ff020e01c407480e71c563b5404a8e130206046477681d91e1a11ec785811f89a2111a08cc0391cbe55641978251049a3a8c72c8ebc820f01140ff8e8681d300e472f89450a6a55641978841009e017403880e71daa03a478081d51cf232444f282f306ca16f40a28eec81d303fc01c8e5f2ab20cbc0858a5b066e3bb475e8a8d1fa23c5c1298ea281cf095412b8644816306ac709404d808a3a1c45d88f300ba14a42e693d8808b22e4020804d01623c4429780451c7d02c645e88231e1a02c407e81011c560366ad18e1281633c340be80611172231402080391cbe023c052cf0b0c363c52047c8c3118200e472f804f00ba17942f1847b1122091c03880ed01f238ac76a8e971c7a3c5a030c46d1e19013646188410072397c02685491c7d013645c8041008b00e472f804f0bd2179c0d881a51c2639e404b810f0ffd00e602e85e70bc6018401c8f051e2a013471f8111015a14d40228f0b025e3c44237808f084a22ec47985bf0ac5023e0268e3f022201840228f0b025e3c4401c85291e0901160478061009a38fc0e58e2b015a14d478a81c51cf200e478285e708ca01140738636809b023c0e28e7900723c1402085e90bce04340e58e2b009a026c3ff88b90161023e78a808f1d0e1724786408f80c2036473c81d31e023c540478e3f015a041c29a80a51e15023e06c8e7903a238ac01c8f05011e3c442378e8700ba060c45d88572e2d036601c8f05011e3c442378e8701b238fc2978183284656ba06cc0391e0a023c788846f00c201742f280ad0a6a03a471581d71e020364083c061015a3a1c7008fbd0eaa17ac186840e81d3018405685351e2a00e4782808f1e2211bc743804100ba38042f485e70bc601340748fbd05e61d540228f0b0aa2153c2f58707061a3a8c77682510bf903662b38f0b11e223141da408f9e2a05cc030808f1cf639e47438155006600e4782805d01b23c2c22c847b099214ac71581d71e02066c22e813081b301742f385e508ca3c3405b84cf2ac22152047ce8700723c142f285350a963c547858465076a231442a808e814b00e478284650bca0ed445b89091d0e07440e98e2b1e021364083408f80ba195201cc08f1daa00e40e281d30149))))) (q (q (q (ReplayFast.packedGroup 6 0x5487f803f001a55f40f5885510ae4e9441c89452ab227a428a874f05b20d9440e91bd11061e7c17f825323f10036005801521fe00fc2de8007214e002483a8159007a013ca4191f10016005487f803f0b7a001c853800920ea0564233847523d647e40f58855274a2514aac8535001900560f8800b800e429c8fb8023218a002c8f8800920ea042c0ac801521fe04b4a1c88ef106e20f429e939d274a47ac23d801f237a296c19991df22d2073c2ad87f7202d008e0049075000e429c8f8800b23ee005487f81c7202e03b472491eb08f607248ef810b02b204b4477883d0662007c8de4015821603dc2e4957c8017002483a800b08fe14c48f1400ba3e2001c853800920ea042c0ac8015155214d40a08849003e002c9d4401f800e429c004907502b200f402780750f3e00448fc80f908ea2e22005c2f3000e429c004907502b200f402791bd013200e400880f904aa4b3c005847523c605748fc4015a3e2001c853800920ea042c0ac90ff1c82215442b93a5107225144f485351e6e0112004d1f1000e429c00a90c5021e00248fb857903620c5c7dd4015834a002687f91f700de43fc8fb85dd00121d4400a85352c4a138c250803f000e429c0ad81eb2aae2c7486281ab1f7500560bc8007214e056c2ba88cf08c611ec8f191eb23e2133c034400d865e001c853879f1f42008a004c0071d5e47d487f91f7000e429c0ad801501062af400690c503563eec05e80ef219e215a003c04d000e01c400485df04fd0026038800700c6013487f8173001202b40aa9075021200fcabe400980e2001c004857104fd00260388063009a43fc7908009068e1e7c03d879706ea45a48fc80e5008e3ef4028824f23d641d4235803d0f0100263b98071000e013487f91bd02ce0fe48cb80090eaa1d4c7de9075007e04ccabe8099021a38340e990c4801305cc02690ff23ee035c24891f1202e3eec04a89ec800f013487f91f700de018c02690ff00ce47d40b9800725262e442ba8e4b08c611fc24191eb23c647c48fc8053008203dc047815500c200c41178257049e465c9649168800f019c8fa817300c6017402690ff007e00ec23d801f0ee6001c3cf94310f2646f48f191f102ce0fe423687ad232e12c42488fba800f019c8fa804d21fe00fc01d801f08f605cc8fc89c300ee3ef483a803d02c207ac42a885710b24e749db8839029a00cc20591e308e2520c04680070012017c8b491f12b4204ac1a38fbb0132096c759403380c60174ae29391072e024c07080d5202d007e0b98063009a43fc79080ad053e055422c801f20ea4314019802b0236047427486e30ede3b041a588e32926000c96580988077013487f803f00ce47d40b9806300ba47ac02991f108ce00ec056829f02aa018483a90c5006607ac3d6803d0a56215442d84a12906405c46288df2cf2091c28791e3081212c42238fbb0c8e3acc24191f8807747ac233803a80ef096412780768077013487f803f02e615c43b9808f0f3e1e4c8de816707f207ac8cb88551d2e12449ce803b1f75023e02690ff13863ef483a816103d621648fc89c31f7a41d401e8af7011a01de8de834722d1019e02690ff02d2157c031805d23ee019cb79807723d611a429b8d5b11e223dc46288df08961114203808f23e101de8a28d4f1efe50c4a7a8ec080cf02b49778fbc80c73c8403b809723d615442a7806700c65bcc7de81110eaa0c743d24063a3ee013487f807723ea171c031827e8077017401d4067a3ee013487f807723ea171c29a805d00ce12848f8816901ee34ca033c067012f47c429a805d00ee47d4234804d21fe05a48fb85c70ace23c4462844b088a101c51391e311ee237c047c0f709fe143c2858647094259ac8fc4077809a43fc8fb808f00de01da047c15300c101de8f885350a9647ac233805d009a43fc8fb80b70f5a215425088c50c12574c8f184072cf1018e02685dc80c305cc02690ff1e42059c0b091bd016641d202ec05d00c201348fb91f10bbe133c2a591ea80bb013403084c923ee3c848f885df099e13548f590172b8a11640eb841323be01744df406180c241d4264804d21fe47dc031807100ee43140dc810d23e203dc26784d52afa47ac80b914501f65bcc5c88e4a80ef47dc0e8901709aa47c2038c04d21fe01bc8fb4063809a43fc8fb806300df17248f8406380c247dc13f806f0a96018a037c77109925bcc0378e351f723dfc8df406f80c647da030c11123ee3c847de875500c24bbc05687710f4a0c742a7806280c33ef426491f71e420184031d1eb099e47c2030c54b2b8a11642098704809b47dc8f8804d09aa072c80b404d80c20694862804d23ea47c423991f70b8a06c47dd84b501e64ee4aeb4061809a018403181c52189018e0c09075218a47d48fb8181031214b43124061838a431402691f523ee072c80b809b00c2018a033d5e123d5018e8629075021a4ff42bc896c80c307340e2804d23ea47dc4e280ad266e477c2df81f116f901360f881c5218a01342a591eb0a6a47dc8f88467099e072c80b86ed1216108202ec797068101360b791f7038a01340aa81cb202e017483a88cf23c601847dd95cf23e1018602681c502de05540e5805d036241d202ed017218a0434030810100ba5e748628985073657148f5809b23ee019c42991f1106218c2030d0c5021a) (q (ReplayFast.packedGroup 6 0x49fc60e417ba4fe33820b8d27f18bd055e93f8d94824349fc6cf411ba4fe366a088d27f1af1040693f8c0081f349fc65e40b1a4fe350a022d27f159d00aea3d85210056148c270873f0f221e143dd84ef03260ce4b4c804503760a64102825f2a6e398a022d27f032616143498339005a5a6492085210a46138428d873f0f3a1e143cd817b03e207bc02296d500f61ff463880b1068e0d0c0ee40b1882202c2043d27f193a34a45f689b71a5501161af95d10409010e19c85830bfe16149b7873f2da21a7c1f1811080571e443c287bb09de00ac02181930382160c2c283390e7e1a2c34f82050546097c976404383261e143cd81890b061614b4c94e50a4604043498e0f03fa18d47cd8043042e49fc01587fd04ca4ef40db879d086a10dc8fe927f078e0cb439d83271af235cc2528d7480875a642c2849f26de099419683e3133e02bc1ab402bac26010c3ce95fb008a1bf437d83790ff61fc43dd87850f221e6c01582eb0d4214342918037010e17c420c84990afe0e1403a81c1051e31c417480b0810f010c022802b0f760bac0ce86a080571bf437d87bb0056127c2708418808b064c3cd8e170b09010e3fd87f10f3a1e6c02180870332385c02240879656448437d872f00ea05c4b2c849d093215fc22d838480871eec3c287910f36010c25981211656021c03a81bc810f148c70b8586808749fc0ab81b716561fc43dd87850f221e743cd83e5026247648ee91db08e606848c480f904ae010c17886a10c021c9c84e804f02be55dc37486df0db653ec7f6916523ae187c5399516808700b48ee918904ae476407c91db08e62cac4cf86e90d6e55dc37a82a304261b6c07180af010e4a7c0218f7b12d241ac08d82ce834349fc3f883e5036e1e7409891db23b2055c595899f0f76448437d86fd096e01d40b8841920d643e484e83890216174463894af095647520abc15704ee06820abd27f0f3636948908157165601d434f8695036e1fc43dd87850f221e7409083e5026247648ed90c321f20a142e895331f6906863dd82f10d421484270419d8a4613820cdc375005e0efc98f4101882a148c080402f86ea034c18f8a1906e619ac10d87730d6e0b7c0cd88cf25261e6444889c9033a00bc147854311ce19ec0e681be805f49fc0698215001a1adc70b802f006e01c4271419d8ee623420cdc37501a60c7c1b9866b0fe21dcc3aa87a7070a07bc20f40f382ea03ca069c375077e034a0c3c2610bb106163f9819305ed060e28e87290aaa5694841417986a20b3400e4109a4de1f5a00ec4fb09be136c084801c82331a041c5410f850e043c08c83ef07f246220bbc1730d2d019e28a874b00cd05be16e822b0da64bf20b5c59b0b320c1a047c75f011d05a603995fa82cb0bb404e4163879a0f4c2f741618de2059c07a870a80531d842da802882bb4e3c3eb4155877e001a0a6c497006d05162b591b682831dc4276413f837a305c0df413386ea08541df84a6825f1b5479e412d8fe6309a095c18f2ced047e1df811d8d86032c2d084a282370ac46b1411986c20ea41fa828682234924102410f850e43b41f583f122f904361db858482130d442b297728203127c01b40ffac16065a064c0c9191203fc08040c9819257dc643410198fa032404d8c868193032463e810119161fcc1de85db16da07dc1648e3b0021041e1de82368193040464580c9020e1fac64441078202322c5b685892d8e30c2080d27f020e04046188bd11912042482e410798b249fc644810712be15a4b058c308203040463e80ff24fe3222080c10112e2201c5e894610fa63222080d6af020104264af8107a49604041e98b6c82031b249939303190a1d84633962518e65eb42158c4e81ff166462c40fd8ad6175a07dc45704c2139c2aa81cb0bb103ce0bc838481e32b04228924681d741ec17e913e81d314544a884430ac2234a045d27f008e032c04596591465039e2c98595077502be0bd835e8117069c023c0e7008e022c2ea88fc811709e407380470ae64d1ca6782a101d203aa023c0e7015e022c13c9721008e4d1ca6782a101d21ff4075c191074a0704189806e81d3582c1af40e784f2533c15080e72b660e7c1d281c9299e0a8407385590385039e13c972101ce03a42ec808b008e1ff475240e7854209f4b2e80e723fd03a60e482a104f25214b0483a501cf3e3c1338b0481cb16742ca826e81171db45ab87e10fe609e415094cf008e3c8c072808b074a0664271408b873a0bbc170944b011604e40e040e5abc647fa070c1772cf5036635a847f090639f206ac5450b82170c88140b9817235542d18d4a817316a42d28da6816735ac6b2960118a102c62308484814b1adc154409b8ff65b2a04cc4952e7d025e2ce826e811f18fc664408d834a161a041c593067901de00d84ae80e3148420b406f8e56394a034c72b0405019e3da887c80c71dfc2ab40618f6a24c202fc3cf0839017616481a080b70f443ac405387023d4a017c3bf005d01463df82ac809b1cdc18740478f7a1b02022c05b12a5010635388f8807f1dbc351403b82063e0a019c7311dc9008e3c7819c803f131480840199bf203c46ec40158d6a12f2006c05722d5002615a872b0e6610c43d14007801a001c757800d23ea001c8538009130641d2006c007214e002483a810b02b23c7c00c800b0b7a) (ReplayFast.packedGroup 6 0xea418c892b0292028c9e882bda40212b490440a78752029a155c051075200ac053ca1906d20af201dc0a700760eb491482aa87b7147c02b804c877b16642c7826e814f00ec02883ad075227643f980a702920f8c8b782452c1e0ce4914859519a1029e01d8051075a0ea436180cb0b420ce40538cd100760eb42c98cba80770eb401d814924820ef413783db0b1e09fa1edd4b90fe63f541ed43bd875a00ec0a483bd29721fcc4d983db80fa175a1dec3ad007605242cc9241168500ee02886e9075216742ca826f0b3609fc19c87f3165e5dfc171803b23f502a60f883c280a30eb41d880510b2602a2033c5e300cd0ebe1c3971c81871b0c8fd80c3006d0e9e3a983d503f237c402486631d4e11fc3d184b923360c6a180c8e912e20ebca03937124c90b4613983d90dae4dca00ec681003907de1ef935283eb1cac15a87a1133e2caca7c842f03ea06f20efc59b0b1e30f2028c05117b500ee01d85a083674b9c10a833882930eec0ef859319365ccc0ef81f70b26326c0d98c2b192a0ce4a3d81930e6205242c28f291941052639887290ff205246538fb712e623ac2da81df0b26326c6328e390abe18f405641f783be164cb128c9a836706cc0fb9733193507de04181de836705246538c950daa1d8c19781df0bde0f6c0d98ca303ee0ea41dd85990b26327464d83e52e4907de0a48ca703be1a9c8ac81e38e8e0eea0d9c1df013606ca0a4c1df2452328c0a487f303670eec2cc8c9c829305240ef41a58b160eea0a4c6e907fe32741de85db0bde0b24008810528fd02b63d3802b0f4102ae1378249015605243fd85991b8d02ae12480ad19aa0eb405581551829052612480ad19aa0eb40558c1504de10840aa40adad5a02aca7f8c14815709241d880ab0772052405680068293052412482f30156065c69086af07621d2417a896512d6221445a81752d5a31ea0bac36328220ff410382c50bf10526b5780aa815b3d741b740ab99aa09240558dd728c2257c9468bb88157092404d8dc70b3209ba052c2d90601011e0cd836e8047008c0fb9292804707c4011402f99ba0ce2011c047155205d40118fdf2675008e0d280470046078c0568fbd029200bc1b74023814a05d4554847b119e06c425f81a503660b441b786fb0dfa008c1f787bb0155008e37e878f0f065eec34d9675004612cc00942d1897e10dc1f740a582ea2aa424188cf036206cc3ce933b1be20e9c2ac80a482eb2aa424188cf036206cc023817507d21ba41b7800705a200421f4c4bf07d20dbc67284171a4d0fa62418ddc85a30fa41884175834a4dbc21940b986ce281a023c1b3008e110405c819b2c1902e605c8047086205d40d888cf05a211140528df10e69111634e8023074d11069148046887f296420883ab14ed02e602380b9086706c446784bf07dd02e6434868b0d262394554404782ea06c4023886906721a2c01885a10271011e0d888cf008e0dbc03e8005086602e46e18d5d1b5910ce25f8be513b63472023c1b1008e073c4678fd7087e01f4002979d22de2ef425f80b908662f942c78d1c887f05d40d888cf17220154448838f090620fc379820b19ca3ab467b404783920f8499b836f008e0cac0049126886f160c7b48aa8816702cc5cc4435849e0b7412e4433941a091c2c68210862b0c54ba642938f760a4c0014043805a010a0eec3f10de1010e10a845280572fdc3c2802b0f760ce4b09802d00061e6c345857f03ba1fc410a804326760efc8fd41dd80561e14b0987bb067200b4001857f09321e441ba837d06f6521c300872703ba5a541f2442b86f60f9a0d4d27f035102ce93f80b2884b49fc5194423a4fe186200cd27f0031108693f9806846b49fc11a41b7a4fe06da0d6d27f0359107693f8738850349fc1404419a4fe4ed2029d27f00a5078693f81e0882f49fc59b4415a4fe3102209d27f2e35104693f8bdc824749fc091440fa4fe25ba205d27f1699102693f897e880f49fcbc043f9a4fe5d3a1f8d27f2c290fbe93f84e287db49fc8f643eba4fe2f7a1e7d27f1d710ede93f87aa876b49fc74643a5a4fe2c021cfd27f27110e7693f9384873749fc552438ba4fe27ba1bcd27f13e50dbe93f87fc86cb49fc53f4357a4fe2b4a1a9d27f18650d3693f8c78869749fc6364347a4fe2eda1a2d27f178d0d0693f8b5e867b49fc5d64337a4fe32c2199d27f1a990cc693f8bf8865b49fc6e24327a4fe2c62190d27f16290c7e93f8cc6862f49fc5f04313a4fe2932187d27f14910bfe93f8cd285fb49fc6d442fba4fe374a17bd27f18490bc693f8ba485df49fc64042eda4fe3062175d27f1bc90ba693f8b7085c349fc62942cfa4fe324a15dd27f19b50ade93f8dae856349fc69442ada4fe357a154d27f177d0a8e93f8d68853f49fc5cd4287a4fe2f32142d27f1b6d09b693f8dbc84cf49fc6754261a4fe37f212fd27f1b75097693f8c8e84b749fc6fa4257a4fe35aa12ad27f1791094e93f8d6c84a349fc6ff424fa4fe339a125d27f1aad092693f8dd8848f49fc6ea4237a4fe37ea119d27f17a508c693f8c28845f49fc604421ba4fe304a10bd27f1841084e93f8cf8842349fc69b420da4fe2e32101d27f1a3d07fe93f8c4683fb49fc5f841dfa4fe32920ecd27f1a69075693f8a7a83a749fc6e641c5a4fe2f0a0d0d27f1acd067693f8d308313))) (q (ReplayFast.packedGroup 6 0xb5400880890566073c81840b584ae041412786d504be16d43b0807b0fb625c4930959905ee0efc0938a0d2dca02d2093c105049e1b5412f85b50ec201ec3ed897124c2566417b80eb2c1e0efc19c961f01de091a082c0e12fe60972075c22304be038412e8a79046e08ec12a80bd2fe6093a05ec25f0b6a1d84070825d14f208dc3be86d50fb625c4930897525b256644aa92f505ee033416280bd0f762e5c29082931f4a084497197b704b502f6070825d0daa097c2da87610fb625c4930959905ee0b7c4ba8355077e096cbdb82112c3e02f2070c0e101d6091c0828a0d0b1a03fc108410581d6091c070829501df050c10840ebad2e0386075821101c2097c1288105049e03bc17b8127048e050e2c88120824f0f5c0c9973301ee048412b825b2e6a019c4b941058b6216d4123973304ad03be1eb89110ed20f5c082897081d70cbc070824f04a20f5c21a825f0ed203ac5069241048e0e542d8818101de25c4b6282f7020b18ac09040ef8dce0952075d24103c103860028257049e097c05c87f322de09544078236817302e405ec1e1141902e65069241016b04842cb8210815f040410d80958b2207f203ac57703c1010e31f8a0a806b00ec0aa403185760f34503400d811200c488383f5238600341798181058a00ec0c9803503560c647e0913f01de010c80c80950402318405a86d91046209c40f882910ca22a49ce890527de0ecc97a8879263a498490484d7209e12d4ad584cd0e3e5ee2021d10703a2483c2ee8c69215202f419688570be6067a01ac0310752070c0c980310bba032c1f74031834e3f040e38105241d005e01a8042801b00340c88016801b441c1fa91c3006203840064031875209f40db8031006a022488383f5238609a479580750bc205fc1bf94870ee6301c3cb824280eb0ea413e84d70821005e0f88411241e1704904400da0f602241d4800d01d60be413182910442470c00b8075015e1dcc89a408b8b160aea00bc3a90112003409380ea801b06440db803b0436003406581a90b220402006c1910752070c0db803b03ca02e400b818d00190226008808b1f8202241d48925220e002c906920f020a072c0e390a9218e14e40af822d274e346a082d01904021354904408b81120ea449291070016483401d81b1034e41ec863852d27fa2104482808b241d02e60f89106811716fc2bc859e8113050c8e14087ae9606ea00bc1fd04361634176400f8a0213ec109400b83e2002c2b6800f02fa002c063856d00ea10ac1af82a12c4a032c212400f86ee0f9a005c08901721fe400b808b00461e743cf800f25262e4455483bb08fe3f840a48087001606a41ba803b00a65c1c83d4087820a0efc043410585aa105c5c783108173005c04480b901121e74007817d17222aa423f810500160564b2e934706fd056621281b700760dd41cf82bc8173105405c4105836a3392059c4190bde0f4c133408b811210943cf879d0d222fda044caa9019620fa03dc3d304a9005e3ce92cd001f003c3ce800b018e4a4c007879d0016031c0da879f0f16005c0e7817d03ca01ec5c883c706c20154448837f08fe20fc379834307c6339431c8cfb124233d203dc79d06f612bc448847f107e1bcc6728cf100ef0eec2cc8212802f005c0be879f0037113499f8574802f003c0e7879d0f2e1e2c00580c7002e13c41c7401781120c2427384eb1ef9003e3ce800f2c16005c1ba83e4802f003c0f7960b039a073c161979d00ee45bc3aa879f095e01f414d847f245241fc34292770de602ca007c79d001e005c0828010802f1e74007817d002e44840084017839a1e74007879f0752073c1978343268e0f8c0db807b003611ec21f801128fa1ba4379917b247e005c916400f83de0b140e781cd0f160994011808b036e091419783e3068610fc8439031217245ec0ac800e848b02bc122408b858a0ea40454265839a1e2c1d4801b099601ec132808b048b0ea4a2687e107c906a60d483ab029106ce0d9810f037e03840e141b3821e0c54150418b8d5e00ec79697d8826300ec00340eb81d6001a08ec73f2e31045e3b4893682275d744ba86e6821b1ba41b7923682170ee400340b3816632ba07bc10d28f502ee3a980ad0f4a198c1b740a792d625e493240978816166c2ca8c0c812702ec606403d85a6335a01dc03b0126065c049803d0762039c04b8b1e8127582c01d405187fe2fb201ec03b07524ef201dc3ad007600f41de8b42807b00ec02883ad013600f411286c30196045c99d968c811b286408e403d8292039c04b403b807601441d4803d036604c201ec051007a1eec3aa80a706ea064c0a087270e6251ea01ec03b00a2029c1ba960d00a20eb415580a706ea1eec1d883a92152024c0c5920d02be00f409a830d063a1c943b7921108ee091418c913f026a583c8b6838914a2023488380f7241100f6906815f06ea1eec3aa907b007a27a4085883902260c2c18d8a430e4a1dbc9088ca1253e11dc8b6861f1bee480c6a794552402052425585032411044e83d837506fa1d541d492a3227e1ccc1718e210f4245b4a7b81132bfe134a0c5c37506f61d543cf878b0d32101418d907b05c644fc71092d122d9024e02883ad014e0ec41d485210a4613841b485210e621cfc2bb92a320f608544f4810b029e0a4c41b90c70126062a1b4c051075a) (q (ReplayFast.packedGroup 6 0x1a017c22f0886085a016c1f12c4a0ce401680872e66064c0ed953701c606fc0dd8085077e00ba043d7330326021cb9283bf1069021ea3d87310f761764394817706725ccc0c985850d3e1cfc0eb834f040a085409f8299010d0b4e05885610665010e02182ea81cb1fe4072859105f9060e2cd836680c7060c03142c3832a590a15ec15701f2103408042ab84ca32fa0b0c6c92bb610041fe816119910a86655858917290a6e0a48cf10b122e0a14bc673008d0a4e1e685ad06010a46339819a82b7088c068405b8d521d8c1e8930512e622344ba89190d920fdc0ad86f1199211d4282805b290500560ff836303f9001600a8004807b00f40024281874e00120bac1750009066e0cd800481b30364002409b8136001204cc099000909f6374842284cb1ba421042638dd20a5a025c04b0009097e1ea800484bb29ac002425b8dd2107212bc6e905010956374832a8027004c00242518dd22602127cc710009091e59d8004848b1ba420942438732001211cd5c1000908de24a8004845b18bc002422196de0012108c669000907e63a1800483ef0f0400241e184720012024c049000907463488004839f600c00241cd889e00120e5c41f0009071e4e48004835b5e0c00241a7af1600120d1c4290009067e9148004833317b40024197964600120c7c6e926ed062e72a8004830b3864002416b9be200120afc81700090346068800482b3246c002415583f200120a3c6630009050e374836e82671964002412d8ff60012094c6ff0009049e37b800482431b7c002411d8d6e001208cc6b50009045e336800482171c24002410584fe164c5d840a5814a0ee49de8122814b041401d80a50ff6042a082cfe107c20a1c1ee82e9078e09e4052819102525f54893819706820b5c399873f041a0d8c082809b055104161fc829f0b5a5d64406897502762044a5984391392157420340a59fc2582c1dc8005014a0f741e393bd020a0d1c07f820d0b220bc2082c0ff007604145b4859516c90416308874916b216545a840a5ad8e0f741e38005050e2dcc01d81912c162d843a48f39250e0ee44b281e5110a5db405240f7a9fe065a047c6a5011d03be2d9886080b30eac02c40eb8fe66062074cb43057503863f98f5881bb00ec43b40bd807617d2051c71f023101a6399806880bb0f2c02e40898076103a03ac03b094901c624e8070804f0f4c013405987a227da025c7370095004e148801280672bc4196400580ea00146a09409006601642ca8088813f0b7408b4075813e01d4019803b000a001c1df83b917fe32ec05180fd1aed028e019874900b200144db97871b425e7462e409f813e01d43f980051b4200cc02c85b30b2a00cc01d819103e25ab414a8fe10772582c62283c7037a2fbc05381250e922224052409f80ea001465d812d00b2027c1e697ac813f016401985b3000a25c41e6814711d2060407396c517fd0226002830680f7063c06e8fa480eb01ec03a805880f7001413f4059811200146bb8033007601ec04f83810fca01640028a2303463684bda8971100e10f46c98ba30146047494440a3800a35040448059065e2a1474d8d98813f028c03d8059000a00cc0c98cbb013e06146d080f711ea384204fc005013e00ca05cd24102d5028e044807b000a00cc6bb8cbb17fe26dc6d08185013f49040b5827e80b30164044d62500f5016602c807b800a09ba02cc00518ba016400296a11b4101660028d77000a00cc5848339197626dc0c9813317fd01060c98140800b00cc2cc8059000a01ec01987470076022402082f512be492c04f97332c4a490458480a30ec23edcb7e8b98814700cc6a587f9198a062c5d5409f806600ec3a382f512be164cb568033007633441688bb4808300cc35780590112001403d809f2c4a4904a3d8b090ff201040518ca30eae2fba04fc0330d56016404481f10172027c6e58295044a334460889b70786369a05cd77b006502260028089006602d62c980aa813f164c0194089806649042ce8d3880f707c403d92410112027c2ee408980661d1c2ce8c451c225a5c651407b8066164c01987471bae31dc7088cd1052a5dea002c0330fe60084bce800522de06142c98bb51ba2334463b8d55101e0f146d340598066164c6e1859d2482349a006c00d000d00ce05c80a900660164002825080b3022412380b5049e00cc03d818101c2097412f83cd072a0b6c17b83bf06ea28641e48059024216448b58210816b064403d403380f6060412f8257016a09442da8033189a091a019c033033201ea05ac0e104ba07dc019c25700f6060412f824f0112091c2d7848d29c223fc481890126fa25dc05a825100660bdcacc82548067038412e83e304be13cc0198509046d02d63b086d5079a1f6a044c19300f7038412e807b04a202242a98a0c8113022412380b5046e02f412b812104be16a43b280e92482084205ec0bd05ee097c05a82370eca1794044824701c2097403d82510ef2566ca6f9289078e093c0d6851304aa210c09040bd816a01ec128800504be038412e84f30a2608dc12b85a90da2110c1f188ec816b038412e807b04a21b84b6a40898b16048203dc07b2d3201ec123940901dd01ee12a87d104ae049c070825d00f603ac082824f0daa097c2da87610fb625c4930959905ee011cb0780bd077e0dc400380b503de) (ReplayFast.packedGroup 6 0x14d403e92310ac20eea02fc01f0036067c2fb4051803e006c09f85f6803f006c00f83bb00a216646954051803e006c01680831a41007e0cf96c7058e007c09f829a803f1b2c00f802d00ee0eec3a380dd059216645c5401f827e0fba00dc01b2d2e006cb05807300be25e445a8973110a006c03c83dd078e014400f809700761d240ba81df187d01ce00d807907ba01440f881910772582cb7d81bd025a1ccc16181f480bf006c03c83dd078e01440528073265e4c9c02f8c430ff2062c12e85ba80f33f8400d407380364c8c052405180360144034c3d3014901461dd801f0e8e006c034969700a101a62c9801e80a3006c00f803b0c225ab461e401b803607c402883c30ff1014600d809b02920eec00f86a70d921d8472d401b82920f34034801b0ff201cc00f814900f20c040284079803e0ffc00d87f90292007c0438d25264e25c4474807917d9021e03481510a22589468c407980d201ce33983ee803701cc00d85b10b5633c4b998d188037007c03483bb0ec21f5c4ba8d2d02920c04039801b0b322fb200dc3bb0a6a007c16f837503360efcb5e859906e64b9c6918cf1040e586c31e8a6f00365ada039c01f02925cd44b88807010e007c0a480690b6a0c0429a83ff03362fb2034c0690292007c03989c700f22fb41ff801e80f301a40a4801f00e6271c03c802d17d5021e2b483ba80f3020c00f407380d205245e7801f136e1fe40398c3f04ba1a9c4028b6480e7007c4db87f90526163c61b9267187901a60a4801f0fa20efc03980790076021411c80c90d5601a203cc0730292007c03c86a700d101e600f83bf007604b400340738292007c0f18e1080d326945b2405f8b5616c461f802d1879007e034960b00d2052403c820d00e607fc1e887630fae25c49308973111a25d496c801f113a20240b7805e80f301e415885a70b56075a034c1fd041a007c03981ff07a21d8ca0c8973111a09d470f805f8446039200fc079056201cc0ff87d10d92050c043808500be05240c8820d2df60b24b05872b05ae1ccc0348011002a2034128818f0a0e04ec3d290c10922035c0d291cf1f660a0c00f408780e607fc36483a9077e07f4aca82c9041901ce03c82b100e60b9cb8c80de80e71f4403c809502860834164808703fa0ac40a481a909ea086404285ab13fe01cc3fc40df834a080a04ac0952d5a052204ac0950ff2021c0fe87570775025604381fd00f20ac4b568149012a1d7c0ec818b041a084c2d684f4812b5ab40a48087035207f41c6820c810f01e41f783bf0fa219cc14b96950336001c02f814880f3021c3fc802d040616c404a81490ec201e40ff85bd041a1b5c373897512e625c496c891911d64984acc81fd05be0efc1ba92e721de081c0ce85e301be0b24543805f07e205dcb488f250c9251cc0ee40df8eaa146406f812d03f2181206fc2df0ee60dd4096835b13164bba04ac0792d5a07fa043c20d010e07f412e807903fe054cb56814903524dfc1c683610ebe15acacf81d927ea1c8c01f4087877e083403c81ff04ba5ab40a4827307b2021c164805f0efe507c1fe840106c207940a983c90ad604ac565407980f202a43fc40878d9e1b540ec80fb042501e61e8802d040601e40c8813d05ba052203cc079005a080c2d881f1065e0f443b182130daa0254baa4079865e00b410185b12f6a021c3648079028207f203cc32f06c60b641e887610f6253744068971027600b40f882030b62146404a8961033a087409e81db01be01e42ec413d830206441ca8148812b0f0c3fc851912f222d44b88973111a25d49bc81ff07a21d8c1b281d50f62084c24680ef0136060404a814103fa005413a833b12c204f40ce915b03b2089ca5d895915420a242014141877625c49308975123225cc0ff83d10ec60efcb04814905ba017c033936d2bb6067413894aa812b07fc3b187f90a320f4410980ef030225c44b99145028207f41dd8095248e0524033819c828345140ff87630f6225840ce8e9b28f239d2072c0d103b1017e1c0803b035203940f981ff02823c3c0ec805f041905060ff94dd12ea24641f8814083e700ec07281ff29ba25c44b9876305ba0e040d483bb0c7a2b040ce85e30e96019cb1a81d78ff2010410140e5870206a401d83a925ce081c10f83f1033a03940bbc3bb1442243c4a08141ac9e0832072c38103521d541e687d1007618f407294dd260a07fc3b0837504fa1fe2072c3bb070206a401d863d0fa225cc07282030326050401687f90286019c4e181fe81cb0eec3a585e3070206a43e887b100760ea42bb851707de109407281ff05ba1d8c9e140e58bee1b2409587550aee4d549738375026a081c10f83f1033a178c0bb863d0c7e09f40ec80e5072e187410687cf042505de2bb8a21122a492c1e1972d01c904fe083819e812b07fc3b182790776145c3d99123224e025416b874f1c360a2c0ce84c303b100861d5803b075216f42c880f9008a0d5c04d80210c061b240c893df224e0f1c16b82e702e20d8ca63880d12f222d402d833f0149025604a810081231a7413d8277012102b60a18773047e39da007c00f048901de920819f058e01da040c27f0a020eea03bc19f2d8e0204b12807d00ee09143b686a728f628ac3948581015a24fc7554077833e140427d807681c706040774087825a07cc0fb40858286)))) (q (q (ReplayFast.packedGroup 6 0x25cc47585b10ec216f41ab8045010601ac03680650c41020e016826f058e180ca04801501b606041f686c90c3a16c4354897311d61d840f88083027615042af85d881070b1c301802d04de1b2430e8975123216c43b081f106ae011462d81db078e033417882c912ba593cb66815d049a0a22040c0f900e713d4178405d858e050c13f80010c06003c080805d00e601de07c82f105b60eac16494170f961d7c0b88151023501ce07f9703002a1634137405d822209fc16386030d92190c4b892610b560174137858d002a03fc178959901f101769208081246d003e000800f01620174b99826e80bb0004b0580f9001e02c41638603079a017413f9409002a122c35481f1058e180cb0580f90f6a01dcb7a8073023625d40c3972d022101deb0580f904e60bc2039c0150d521b24b7a971d0236055c3719247148e2b0202ec5770c060f3436485bd0fb225d448c83ef044a1b0c065805d05920bc202ec1570d4a3824047863d02365b643718616801f0004b0580f900ba003c137848d00e6006c09f822504fe055c27d85e30d4a302c178407384de123407c81710c0653742d9876312ea2464039822502ae178c352811305e101ce00a938105e1003e000960b099200b4920800f04fe006c00f85ad0219017626480012c160174137802d248219cc007801b003e0e94086405d8002582c07c848d006a180c1e697ad12ea0dd416f960b01f25af40ab85e30d4a5d741784035877e04fc1f1837525ce02b49664001807601cc00080952f66257c925805d2c1600d403b826f02c65eb203bc00100760254bd9895f249600d47db94dd00ba01cc2c9807703e2020c1e18c6281070efc1ba8a19023e167400a4077807601740418076806b0174041809704ca00d204bc0730106028c055405d80ba020c03980ab012e028e0008595002a2e9c353861301fe32fa04bc073010602d402ec03b012a5ecc4af924b0002132403994dd1f6e0174034880b2eb25eb458780a918c5017601d97b312d622d44af928d2496259c48c92d90d961324353806922b2202c05e97592f5a1c6c3ae80970702269402e80a717623d7c0c081f10ad625240a98f790e521cdc39f959f037613bc01f40978d9600ec353808705924544b6682c12f260ff427c84fd09aa09640b38717290609c4b198a34812b025c00080950b1e1d1c05183bf04fe04c4073874500765b14112818101d604bc65b40a38d4e1d243a38bd90c262d5204bc09501fe039a04ac74700e609ba000c0730002025c0518083007602540428073000202ac35397b312ce257c96c924b29ba01a4982880b017a0ee43b080a7016e4c940a8822316d202843c440b793aa26945d440a3812a01cc0418001015600ec04b8d512f66257c92594dd18965ab4150409580e6020c00080ab012a07c42de803b0d4e2e5403489351956582c1e18bf50e92028a04ac07301060004055809700d216f401d86a7012a02f405196ad01f6029e5d98935194101a60348162814700ecbd9896b116a259c48c86c90d4e456440587610b6e2ea448382c92d9a5e4c42a83fd02ce02da04ac03b2f66257c92594dd03e23d6c5b49419012a1d840c38daa812f1d1c137409580761a9c30880bd18e901761e6839080030a74000829501cd000614e8095000207c407085dc80030a7404a85bd000207c404b85dc80030b24366803b0d4e09cc2c083cb00ba21e4457893f01ea0b0415f84010de21bbc076816708ea07aca4188550002200204bc0830555025603981630d920a740f8803b0d4e039ca048095058a0b2404387c304e24d0c43f83bf040e2d4c3a48f3905b6451c4b28181110a1c647714095a812058c01d86a7012a24d42c98ca8812b07c42de808707861b2401d86a70f86265c4cd8b931ebe1d8431d816d014e028c48c88b502c1021e05285ee8107021c04196c700e600ec04a809712be4a3409f8c0d19960b6c3078bb0812f51840838c0c812b041c14e408780e60ef2041d6c700e60efc09887f307de0ef411280e904fe164c6df8aef14aa048a03cc3bf01961b0c2d082250eaa1ee437086332cfa38d42e984c11e464adc02b850707ce153203bc3bf010901ce9208015005a060a02fc48d08750096b5680b2803f006c20a801b140e005401686150491006e012801f00360054163800f07c60b1c03e8f990d8a017c1568337053e0b4c1e5920480bf142403e805f00e61224284807d0d5201dc19e82850bca302a03bd7eb0b5215847a5920705e21ed424486a904e626ac40d88d70549017e24486a905760adc15482eb0f6a09cc2f284430e7a5a1492888d7127a247c26e934b05665f92012c01f0036009403b805f05760adc17782c7055a09fc36582a9101e0b24175964514160774033894080bf006c03e801500be01ce18f82c7066e03e42b097ea80bf007c0128077003601f400a86a9058e01cc169848900f215842d4805f05e101e600a8597022101ce00a86a91e8e01cc199833d0912302a039c0152fd6165c058405f9e96302a028c0510b5e168c16382ac80a30adc2d282c7066500961f7801f804a006e1e2962507dd005600d801f0bee067c00d801f0bee017c3fc96c70292083416486cd00a207f40d482db26fe3d141d0853300290146028801b003e17dc02f87f907260fba02fc01f00a20ac400d85f700be0b1c10985a9001e) (q (ReplayFast.packedGroup 6 0x400780250052014400d82ed065a0efc28b8085006200fc8e382eb0ebe023c50582251582005431e82ca807f0cb428b86c90f620edc15693410b2212344ba8971002a4c74112857d075e282a018c3bf065a1b243d8868b0d36121c34f86930692282c2f186a5011e0bac0a583b7268225d44b8892f263a0e1c2be4029805a146c82c82ed0ee20fca012c0090036003c00082f3009e5ab4012802d036e0aec01880850c9e05a415b4025809e5ab436480510012003c000802505fe0cb43ab82db075607c417e877f02a615ac1a393f507421d049994025809e5ab400780090002016c0328025073a00a43ab82db0756083c19e40298002016c0078009009e5ab40328025073a1b240288313061e0c7c19b80350b2212344ba8973002a090496c8811123223ac0c0961f0752017c01484fd00d21d84084815d06d61882014c6c9005252ec33884db0cee328431e84390bde5a041e99626804b016c0078517009e5ab4028801b000200fc19b85b3091a0094bd6859112e225e400a931d116a15f40c080631da2587a031c15306c215ac0318144807f145c3a786c9079a0b6c1d587210ebe01ac1a28153007d01ae0a9877f03e21b241d080cd03b615ac9fa8740807f0a7c2b5959f0b664fd4391803f06c2382a032c2f3057610441db82db041e0aa202dc00f28120182027c04f0012003c00082ef005a0d3402d829500c3164400a405b85de07c41a9875707860d2a027c2f30d920144004800f000253743b183d106c60b64aca897512e625e440683a90756246444288b5009e0c0c201805b002a03fc920841105fe5024b0f851701c60082028c0510592002400d800f0002021c14382a9068207c43ab806080a30b24004801b00020a1c364805112e6021c20c82a926061d8403240518592002400082a900a20efc164800f000200b41a38591002a0dd40464065859207c4000806187860cf2028c2c90012000402882a901520cf2028d60b05920b14004801b001e00041df808705520ba41f281f100ce06cc08781c5018a0df4078404d941600b40e94045855a00b4125403585fe187418f4009803600d400080090702007c00792410b1602aa01ac0090b7a003c00083cd006a01141db97ab12e249842c5804d0cee1aa435289bb002a074c112821a809b003c00483cd0b7a00d40008045076e5eac4ba804d0b16246412d8350809b162c1254045a81200d42de83ee806b00d40074043a4820052004c01b0b7a050c04382c90022141c0c780430322582cb5696fb0772065412a81390e561ccc15a8009092206e2021c001001e162c17f8035a48200762cb80148037003c00096c70036490400e82ff020e022a00ec00f00025b1c00d92410eda1ee436180cb008a007427d804300c2014413983cb0b16074c2f186a507060d44605821b128224fc49e8487006a0efc2d092610a4e0d3454384a900ce247406682fb05fa060437095c9009a3d9422a800280c3007400096c700364904007858b04b5010e022801d00025b1c00d800f248204fc1128753043a010c164812280875b1c00d9241008601762c5821a80875b1c00d9241008601462c58346808713ecb63801b248256643f687cb11460d8448c86710b1618f41a6841b057201f200ec0450d960004b63801b248204fc1908327065a0aa4164805d0086089410e82ed08220b6cacc87ed003a0e84451836106da0dac06788110572520c15b805100bf13e402f404380025b1c00d9241027e0aa41398045065a1234365876d079e282c2f186a52e3a0184451893d2b32593c176863d00f2010a02ec0012d8e006c920800f027e0aa41e5827305920114196848d0a2e1b2c1e7821905da00d411282ef14160b742f186a50e965c7492894c1116621e420183350141011600780012d8e006c92082c70496145c06586c30eda0f3c14f825704e60f2c0228755006a08941df85a105c2068425485e30d4a1d2c15186e11226572404f833307b619d422a82e503f6030c03d8262808b0f2c36682c72d8e006c09f82ad01960cc404482db04321f2c1d081e505c2033410083e32d8601f41698fbe80430cc41cd833701120f3416d8160803b0aec3e582ee801f003c0008101008a008405886cb00ba0444035827f00ca03e43da83ab05b60074301801f248201f4137848d00da1d9408d82f12b3209cc11e88a32e3a0d84745815680db02c4080804500ba0444035827f01f2007400f8603248209bc24683ed00fa16a4178810101f20b6c1d584fb0d9601141649599047a1f2c10c88a311420d840b381e925b2204448c82bd1d16028426d8671023608a4ac6401d85b60eac2d484fb0d961d847db8e6b041e0f344ba897112f2576c408891924c222d401489bb03ce0b3400e40658002008403280b080d70404058805d022200b413785af020e180c032808080bb017407c8065ad8e180c07f96ad05e200540b88dc12701017636583ab05b6017430182f105921f2c10c83a10a6605c202ec2db07561b2c02283cd00ba09fc2d6975909ea05b4735897112f2204448c9261116a26ec0f386770d0205e202ec2db075600b413785b3041e0bc2010c001001e0404163860300ba008408880770936064489387710ad60592010c001058e180c02e802d04de16c4007810128120054010806524e20bc2032c2c70c0600b413786c90c3a) (ReplayFast.packedGroup 6 0x3a009c035001600040aa83bf003e00b41be8a1900263a9201ac00b0002009401a81a707dd00d600081ef03da072a017c001077e024401e40078002001c006812d0012163c0274007800e00040a38133006a04b4004858f005e00e62c5811a805f00040968009026618f409381290f32051c01a800f0b1e1e6c01c802f062e05ec00485a726d225d49bc894f128610e4007858f0bde2d041a98001044600242d3936912ea4de401d82d70b1a463c00a8211063e088419b403b8e9a00242d3936912e61d7c01c8cef022a144c1ac831e805f000431e812d0012169c9b4897512e249844b9875f028e04cc3cd811702520f34017937b2b320b6c0e2857b19dd00be0009379129e088c4a184390ebe0d040c48b410d5a08cc00a80cb00fe0ea4a0b82d7231e08440178330806b01a40078035006f0bec10d82ff0ebe0eac1c68346806b00dc01a932700ea19dc4b88c0f1ed6333201bc03b1b921aac05340358ebe1b3c01d915900ea4f92016c37d026e0efc1914011ad2e003a006c035002200340248008801b00b40064011a482003600680090002004412f8060801b162c0084007800e0efc000800f023a005c0048037002a032c2d083bd00a2003409a84a2801b04741df80cb0b42070c0e081c9001a128c75482af143100de00b800709420fba011c0311012056c17d40178002026a003c02d0002005cb12811d077e064c003804b0362168419c4007826a04dc1df8023119e15d400381bf08f60f2405f8071006d005e1df8017067100ce1cf804d006501162de803f008a172c9054019803202ea028c0190165011e00c8046809f0064055404d8032014a025c0190709012600c8414808b0064541403f8032082a01cc019076900d600c860280670064133401180320922005c019004e4904019800b002207b40bf81730ade082c007910100320f94b7b40118002009c01980d90486082400881cf2685004600080270066036411b400b801231a40008027006603640f681ef0022002c55483e70486463c0a98eff054e251c0d64033804e00a6004865d000207b4121800103a245aa013c3ef004b0004010c009032616143458693032e31a412381d104d60f9a00dc01907c90026004801b04fe1674021400980360024b4b82ba8013006450382a907a61b5c00d800104e6002417782dd265e4b94018897512e60bac96c888d01a2088c0134009803209fc1398381140e0f4c00082910822002417688a30eae0e3415b875f05d6071c068926708aa08ec156814f24e6006450380152bc205acbdb8a0a803f0474090818502be072c04c401b8032007c1c08b7d003600040108a0705520094175802905de00c611582dd0dae09cc99392e512ea25cc96c888d004d00a600c8a0705d60aa4139838116fa4c9c4b8926100120dd416f918f0c0a034a012c019065a00040998a0703160edc068822310120bbc0e681e107ce0ab436b83812f5a01944ba82ed25b21d541ba92f50d7e0b143ca402180320d74082803b134a0b4435786ab0f82220c00a80cb04fe164c0198dbf181a01240a38753043a10b416d820707ce28fc1828361024a1afc0e1401b8036007e00780e880370064000801b0702007c5be8019004204144d280250d5e0054a04820b0602024a012c6d7134a09cc35592e50472066c0644021856e102415487610dce09cc22f897105da49849b6819b05dd007e1c08001082200ec0cd82b708120aa417788090446034411582ea803709fc00c8dc70b26281a003c79d00021e7c085826903a2006c3cb878b000e001400a8ce50206131c2c283ee800f001c00dc78b000205fc23f857504be0a04b67400780021e7c085826903a21e5c3c5817f000a00546728103017e0a3c0d781ab098e224400d800707de01c422981b6800716f400180010f3a036479b401ba77a003a001c5bd0002000c00d80cb16b659d441f80390651006e00085bd0032006c079801e8007286400192bd05c6015c00d801f82fa597a00dc57508fe0012001c119026e233c1218575128e3c9c25e81d103465d1c025869b0f06000a00cc001033d00460f7800b039601ba007c00101365b1cb5680f707dd002617689bb05750006004801b00020084503800f2c160efc00f80352c3d003e007801b004200240008a07005a02ac28b83b500a20994008823100321d3c0128267003e08d416d9409000e094c146802d076a03f443897f504da18f43ef8260804b08c407f96ad014a130c1678e7104c100860048001004a0084b0580ff05da00b40574021804a1b240288009001e0004014803105da0de41c58317045e00b41e685150ec2086c98285b112ea25cc4bc80af1022246447588b52812008424680ef00be0604b0f83a908020ff44f08621049a28241a0403180520144004801b001e000401883cd007e050c15b80110ec24c144b980450b2200541128a0b0a0e063c033857525de0bba022c00900020adc3b0930512ea2464028801b028600441969241002a1aa49a58cc9008a18f4bcf8de3186a141c79b403f879a00b402782fd007e1d8498289751a5a25cc1df86a9199218f4560804d25b6019c10392e70699013e2c8803f802a5b1401ac18d023d00c636482bb063e00b428a82ff006a16c42c88971002a4c74b6294090302596c19b40298012000401480a9057500a60548009079a))) (q (ReplayFast.packedGroup 4 0x6d441f401b800a007a00cd409001e0064000800f0336006a00cc005007e00340048035024613d402e8100801f003c002c0430306001408880192d2a00640058047001a00242d58761000a00cc013897512e64b644468001006603e40b882dd05e2083c0b7880902b6046a00cd697001a00242d58005007a03e2002c00b005600dc2908005005a515400e4005800200dc3988729000a002c01587bb02d600a400c842d0d1a2aa41278020806f474c00e4027964a0022002c027000a007600e8008800b474c0008493001600ac2908005005b278cb2894a2805300040a3816b0a4259e4a514027800208e2010c5210a46466c0a780c103750036000800d001202e41de400b80020084005402581720022005c00b003f0ef4004400b804e002c2af8028802700e417d400b802600940068009001600b402496ad02a2007c2d38036809300b40058013004a0024006801f0b4e086c1a6800f05fe170c02c401f800248f42b7801e805b00b4012800905fa162c088403d80e6040201dc21b09ea0d1a01ac2ff0b1603e2016c00d00d20004012800b005a00542478121001a00242d5876100261f5c4b9897111d6498401a85190a7e10e427240358002086c0aa819904e209e44dd82fe805b0094004800d0b1a004c10d802d05fe1d5c137402d804a) (q (ReplayFast.packedGroup 3 0xbc1b880548013000400683b7001200cc01a800f02e20bc4018880902b6004a007c001001200cc0068035076e162c1a68023068d0016006801b079a003c0048015000a162c0804005802a006400780050036002400683b7003900560068019001e00141db803b00350016000801b00160064003800f000600340c580150436001417d83fb068d00560008003031600341f580090b4e4d044ba92d9004204041a08591002a08b49e081588043002400685a7003b162c039401b8012003c01a8019ac4a000a007c01f00020092002c1b70756086a001c00507de003c0068163000a5024004801b003203540228aa90006) (ReplayFast.packedGroup 2 0x2e004400180050082007c00080050eaa000c005800903160034339837505be001c35f83250c0a463a006c009000a002c00184272812000411c83bf0ee2126c04e879d2d9e28640a64009800a000c3b883a3000a000c005800700125adc063856f0ada)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40582 : (runProg 6 (evenMask 217) (s40582,get4 s40582 0) p40582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5975 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6539 := (m.poolC false [29, 33] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h79 h86 h87 h96 h104 h106 h111 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40582 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3318,Z6964,(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z4322,(R Z7775 u64 64),(R u65 Z845 65)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5380 u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2583,Z5914,Z2583,Z2583⟩⟩,⟨⟨(R u68 Z166 68),Z3550,Z7150,(R u68 Z166 68)⟩,⟨(R u86 Z1103 86),Z4508,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u68 Z1860 68),Z5492,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),Z6298,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3739,Z7453,(R u68 Z371 68)⟩,⟨Z1311,Z4642,Z1311,Z1311⟩,⟨Z2044,(R Z5665 u106 106),Z2044,Z2044⟩,⟨(R Z2906 u104 104),Z6533,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z599,Z3942,(R Z7637 u104 104),Z599⟩,⟨Z1447,(R Z5234 u87 87),Z1447,Z1447⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5763 u106 106),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u124 Z3083 124),(R Z6758 u104 104),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3373,Z7014,(R u65 Z23 65)⟩,⟨Z914,Z4373,(R Z7817 u64 64),Z914⟩,⟨Z1734,Z5410,Z1734,Z1734⟩,⟨Z2634,(R Z6018 u111 111),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z202 65),Z3593,(R Z7251 u104 104),(R u65 Z202 65)⟩,⟨(R u86 Z1123 86),Z4545,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1924,Z5527,Z1924,Z1924⟩,⟨(R u117 Z2752 117),Z6358,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3787,Z7492,(R u65 Z431 65)⟩,⟨Z1334,Z4674,Z1334,Z1334⟩,⟨(R u121 Z2126 121),Z5686,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2929 57),(R Z6568 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4214 u87 87) u106 106),(R Z7666 u64 64),(R u79 Z640 79)⟩,⟨Z1496,(R (R Z5271 u87 87) u106 106),Z1496,Z1496⟩,⟨(R u46 (R Z2372 u14 14) 46),(R Z5785 u106 106),(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨(R u124 Z3099 124),Z6804,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3420,Z7070,(R u4 (R u1 Z39 1) 4)⟩,⟨Z967,Z4400,Z967,Z967⟩,⟨Z1777,Z5448,Z1777,Z1777⟩,⟨Z2669,Z6130,Z2669,Z2669⟩⟩,⟨⟨(R u78 Z263 78),Z3639,(R Z7352 u64 64),(R u78 Z263 78)⟩,⟨Z1154,(R Z4567 u106 106),Z1154,Z1154⟩,⟨(R Z1973 u104 104),Z5551,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6414,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3828,Z7539,(R Z515 u15 15)⟩,⟨Z1370,Z4718,Z1370,Z1370⟩,⟨Z2212,(R Z5713 u106 106),Z2212,Z2212⟩,⟨(R u121 Z2945 121),Z6646,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4256,(R Z7699 u104 104),(R (R u78 Z703 78) u110 110)⟩,⟨(R u86 Z1544 86),(R Z5297 u87 87),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u46 Z2456 46),Z5818,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨(R u46 Z3175 46),(R Z6855 u64 64),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3488,(R Z7112 u104 104),(R u4 Z149 4)⟩,⟨(R u68 Z1006 68),Z4479,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1817,(R Z5472 u106 106),Z1817,Z1817⟩,⟨(R u124 Z2701 124),Z6194,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u79 Z322 79),Z3696,Z7425,(R u79 Z322 79)⟩,⟨(R u121 Z1268 121),Z4600,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2016,Z5575,Z2016,Z2016⟩,⟨(R u117 Z2843 117),(R Z6469 u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3874,Z7586,(R u4 Z557 4)⟩,⟨Z1394,(R Z5207 u87 87),Z1394,Z1394⟩,⟨Z2243,Z5737,Z2243,Z2243⟩,⟨(R u57 Z3011 57),(R Z6710 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z4288,Z7743,(R (R u79 Z756 79) u111 111)⟩,⟨(R u79 Z1595 79),Z5338,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R Z2506 u104 104) u110 110),Z5842,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨(R Z3258 u111 111),Z6899,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3333,Z6972,(R u1 Z9 1)⟩,⟨Z873,Z4336,(R (R Z7786 u64 64) u104 104),Z873⟩,⟨(R u1 Z1663 1),Z5388,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2600,Z5962,Z2600,Z2600⟩⟩,⟨⟨(R u68 Z170 68),Z3570,(R Z7172 u64 64),(R u68 Z170 68)⟩,⟨(R u86 Z1108 86),Z4512,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u53 Z1874 53),Z5497,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2739 117),Z6310,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z387,Z3753,(R Z7462 u104 104),Z387⟩,⟨Z1315,Z4647,Z1315,Z1315⟩,⟨Z2050,(R Z5670 u106 106),Z2050,Z2050⟩,⟨(R Z2910 u104 104),Z6539,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4190 u87 87),Z7643,(R (R Z623 u14 14) u15 15)⟩,⟨Z1461,(R Z5250 u87 87),Z1461,Z1461⟩,⟨(R Z2347 u111 111),(R Z5768 u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u124 Z3087 124),Z6781,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3380,(R (R Z7026 u64 64) u104 104),(R u65 Z27 65)⟩,⟨Z930,Z4380,(R Z7824 u111 111),Z930⟩,⟨Z1739,Z5417,Z1739,Z1739⟩,⟨Z2647,Z6042,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z213 65),Z3603,(R Z7264 u64 64),(R u65 Z213 65)⟩,⟨(R u86 Z1127 86),Z4550,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u46 Z1929 46),(R Z5532 u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u53 Z2756 53),Z6370,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z456,Z3794,Z7502,Z456⟩,⟨Z1338,Z4688,Z1338,Z1338⟩,⟨(R u46 Z2147 46),Z5691,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2933 121),(R Z6598 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4224 u87 87),(R (R Z7675 u104 104) u111 111),(R u78 Z681 78)⟩,⟨Z1500,(R Z5277 u87 87),Z1500,Z1500⟩,⟨Z2406,Z5794,Z2406,Z2406⟩,⟨(R u124 Z3103 124),(R Z6823 u104 104),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3427,Z7077,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),Z4413,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1789,Z5453,Z1789,Z1789⟩,⟨Z2678,(R Z6145 u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u86 Z270 86),Z3647,(R (R Z7385 u104 104) u111 111),(R u86 Z270 86)⟩,⟨(R u32 Z1191 32),(R Z4573 u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1977,Z5558,Z1977,Z1977⟩,⟨(R u53 Z2808 53),(R Z6425 u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u79 Z525 79),Z3833,(R (R Z7556 u64 64) u104 104),(R u79 Z525 79)⟩,⟨Z1376,Z4731,Z1376,Z1376⟩,⟨Z2223,Z5718,Z2223,Z2223⟩,⟨(R u57 Z2953 57),(R Z6654 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z734 79),Z4266,(R Z7712 u104 104),(R u79 Z734 79)⟩,⟨(R u32 Z1554 32),(R Z5308 u87 87),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2463,Z5823,Z2463,Z2463⟩,⟨Z3206,(R Z6862 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3495,(R Z7122 u104 104),(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),Z4484,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),Z5476,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2707 124),Z6214,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z339 4),Z3716,(R Z7433 u64 64),(R u4 Z339 4)⟩,⟨(R u121 Z1276 121),Z4616,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2026 u104 104),Z5583,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z2859,(R Z6490 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z564 4),Z3878,(R Z7596 u64 64),(R u4 Z564 4)⟩,⟨(R u32 Z1400 32),(R Z5214 u87 87),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2268 u60 60),Z5745,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 Z3015 57),Z6724,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u32 Z778 32),Z4294,(R Z7751 u111 111),(R u32 Z778 32)⟩,⟨(R u32 Z1608 32),Z5354,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5848,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3263 u111 111),(R Z6916 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3341,(R Z6991 u64 64),(R u1 Z14 1)⟩,⟨Z888,Z4350,(R Z7796 u64 64),Z888⟩,⟨(R u65 Z1698 65),Z5393,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2607,Z5978,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z174 68),Z3579,(R Z7201 u64 64),(R u68 Z174 68)⟩,⟨(R u86 Z1115 86),Z4520,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u117 Z1903 117),Z5505,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2743 117),(R Z6326 u104 104),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3762,(R (R Z7476 u104 104) u111 111),(R u65 Z415 65)⟩,⟨Z1320,Z4656,Z1320,Z1320⟩,⟨Z2056,Z5675,Z2056,Z2056⟩,⟨(R u57 Z2917 57),Z6549,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4200 u87 87),Z7647,(R u79 (R u78 Z628 78) 79)⟩,⟨Z1470,(R (R Z5258 u87 87) u106 106),Z1470,Z1470⟩,⟨(R u46 Z2353 46),(R Z5773 u106 106),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u124 Z3091 124),(R Z6792 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3386,(R (R Z7035 u64 64) u111 111),(R u65 Z31 65)⟩,⟨Z941,Z4386,(R (R Z7834 u104 104) u111 111),Z941⟩,⟨Z1761,Z5425,Z1761,Z1761⟩,⟨Z2659,(R Z6078 u104 104),Z2659,Z2659⟩⟩,⟨⟨Z225,Z3616,(R Z7277 u64 64),Z225⟩,⟨Z1134,(R Z4557 u106 106),Z1134,Z1134⟩,⟨Z1937,Z5540,Z1937,Z1937⟩,⟨(R u117 Z2780 117),(R Z6379 u104 104),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z465 u14 14),Z3801,Z7514,(R Z465 u14 14)⟩,⟨Z1347,Z4702,Z1347,Z1347⟩,⟨(R u46 Z2154 46),Z5696,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2937 121),Z6610,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4234 u87 87),(R Z7681 u64 64),(R u78 Z689 78)⟩,⟨(R u32 Z1513 32),(R Z5285 u87 87),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2413,Z5801,Z2413,Z2413⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6837,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3445,Z7085,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),Z4418,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1802,Z5460,Z1802,Z1802⟩,⟨(R Z2692 u60 60),Z6163,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z297,Z3675,(R Z7397 u64 64),Z297⟩,⟨(R u86 Z1221 86),(R Z4582 u106 106),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z1984,Z5562,Z1984,Z1984⟩,⟨(R u53 Z2818 53),(R Z6448 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z535,Z3840,Z7568,Z535⟩,⟨Z1386,(R Z5196 u87 87),Z1386,Z1386⟩,⟨Z2235,Z5725,Z2235,Z2235⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z6670 u64 64) u104 104),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4273 u106 106),(R (R Z7731 u64 64) u111 111),(R u79 Z742 79)⟩,⟨(R u32 Z1560 32),Z5321,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2472,Z5828,Z2472,Z2472⟩,⟨Z3211,(R Z6872 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3503,Z7132,(R u4 Z158 4)⟩,⟨Z1023,Z4490,Z1023,Z1023⟩,⟨(R u4 Z1834 4),Z5481,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),(R Z6232 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3725,(R Z7438 u104 104),(R u4 Z346 4)⟩,⟨Z1282,Z4622,Z1282,Z1282⟩,⟨Z2031,Z5656,Z2031,Z2031⟩,⟨(R Z2883 u64 64),Z6498,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z3882,(R Z7615 u111 111),(R u68 Z580 68)⟩,⟨Z1422,(R Z5220 u87 87),Z1422,Z1422⟩,⟨(R u124 Z2285 124),(R Z5754 u106 106),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6734,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4306,(R (R Z7758 u64 64) u104 104),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u32 Z1614 32),Z5361,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5855,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u124 Z3295 124),Z6938,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3355,(R Z7008 u64 64),(R u1 Z18 1)⟩,⟨Z899,Z4362,(R (R Z7805 u104 104) u111 111),Z899⟩,⟨Z1712,Z5401,Z1712,Z1712⟩,⟨Z2611,Z5999,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z182 1),Z3586,(R Z7237 u64 64),(R u1 Z182 1)⟩,⟨(R u86 Z1119 86),Z4532,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u117 Z1911 117),Z5523,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2748 117),(R Z6346 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3778,(R Z7486 u111 111),(R u65 Z424 65)⟩,⟨Z1328,Z4667,Z1328,Z1328⟩,⟨(R u57 Z2095 57),Z5680,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2921 57),Z6562,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4210 u87 87),(R Z7659 u64 64),(R u78 Z635 78)⟩,⟨Z1476,(R Z5264 u87 87),Z1476,Z1476⟩,⟨(R u46 Z2360 46),(R Z5779 u106 106),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u124 Z3095 124),Z6797,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨Z35,Z3413,(R Z7047 u104 104),Z35⟩,⟨Z952,Z4392,(R (R Z7842 u64 64) u104 104),Z952⟩,⟨Z1765,(R Z5444 u106 106),Z1765,Z1765⟩,⟨Z2663,Z6114,Z2663,Z2663⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3632,(R (R Z7291 u64 64) u111 111),(R (R Z253 u14 14) u22 22)⟩,⟨Z1143,(R Z4562 u106 106),Z1143,Z1143⟩,⟨Z1947,(R Z5546 u106 106),Z1947,Z1947⟩,⟨(R u117 Z2784 117),(R Z6400 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3809,Z7531,(R Z490 u106 106)⟩,⟨Z1363,Z4713,Z1363,Z1363⟩,⟨Z2196,Z5704,Z2196,Z2196⟩,⟨(R u121 Z2941 121),(R Z6628 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4248 u87 87),(R Z7691 u104 104),(R u78 Z699 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5291 u87 87),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R Z2425 u15 15),Z5810,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6842 u104 104),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3471,Z7093,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z990 4),(R Z4473 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1813,(R Z5467 u106 106),Z1813,Z1813⟩,⟨(R u124 Z2697 124),Z6178,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R Z306 u15 15),Z3689,(R Z7417 u104 104),(R Z306 u15 15)⟩,⟨(R u57 Z1239 57),(R Z4586 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1995,Z5568,Z1995,Z1995⟩,⟨(R u53 Z2822 53),Z6455,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3861,Z7579,(R u4 Z548 4)⟩,⟨Z1390,(R Z5200 u87 87),Z1390,Z1390⟩,⟨Z2239,Z5731,Z2239,Z2239⟩,⟨(R u121 Z2979 121),(R Z6686 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z752 79),Z4280,(R Z7735 u104 104),(R u79 Z752 79)⟩,⟨Z1568,(R Z5330 u106 106),Z1568,Z1568⟩,⟨(R (R (R Z2502 u104 104) u110 110) u111 111),Z5837,(R (R (R Z2502 u104 104) u110 110) u111 111),(R (R (R Z2502 u104 104) u110 110) u111 111)⟩,⟨(R Z3235 u64 64),(R Z6883 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3538,Z7143,(R u68 Z162 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4498,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u68 Z1848 68),Z5486,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),Z6253,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3730,Z7444,(R u4 Z353 4)⟩,⟨Z1300,Z4629,Z1300,Z1300⟩,⟨Z2036,Z5661,Z2036,Z2036⟩,⟨Z2892,(R Z6522 u111 111),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z587 68),Z3886,(R Z7624 u111 111),(R u68 Z587 68)⟩,⟨(R u124 Z1430 124),(R Z5226 u87 87),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u46 Z2299 46),(R Z5759 u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 Z3038 121),Z6746,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z811,Z4312,(R Z7768 u64 64),Z811⟩,⟨(R u32 Z1623 32),Z5371,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2579,Z5862,Z2579,Z2579⟩,⟨(R u124 Z3302 124),Z6951,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3319,(R Z6965 u104 104),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z4328,(R Z7781 u64 64),(R u65 Z851 65)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5381 u106 106),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2584,Z5923,Z2584,Z2584⟩⟩,⟨⟨(R u68 Z167 68),Z3563,(R Z7151 u64 64),(R u68 Z167 68)⟩,⟨(R u86 Z1104 86),Z4509,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u68 Z1864 68),Z5493,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2736 53),Z6302,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3741,(R Z7455 u104 104),(R u68 Z372 68)⟩,⟨Z1312,Z4644,Z1312,Z1312⟩,⟨Z2045,(R Z5666 u106 106),Z2045,Z2045⟩,⟨Z2907,Z6534,Z2907,Z2907⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3958,(R Z7640 u111 111),(R (R Z620 u14 14) u15 15)⟩,⟨Z1450,(R Z5247 u87 87),Z1450,Z1450⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z5764 u106 106),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u124 Z3084 124),(R Z6763 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3375,(R Z7015 u64 64),(R u65 Z24 65)⟩,⟨Z917,Z4374,(R (R Z7820 u104 104) u111 111),Z917⟩,⟨Z1735,Z5411,Z1735,Z1735⟩,⟨Z2635,Z6022,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z206 65),Z3594,Z7252,(R u65 Z206 65)⟩,⟨(R u86 Z1124 86),Z4546,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1925,Z5528,Z1925,Z1925⟩,⟨Z2753,Z6361,Z2753,Z2753⟩⟩,⟨⟨Z436,Z3789,Z7493,Z436⟩,⟨Z1335,Z4676,Z1335,Z1335⟩,⟨(R u121 Z2128 121),Z5687,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2930 121),Z6570,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4216 u87 87) u106 106),(R Z7667 u104 104),(R u79 Z641 79)⟩,⟨Z1497,(R (R Z5273 u87 87) u106 106),Z1497,Z1497⟩,⟨Z2402,(R Z5788 u106 106),Z2402,Z2402⟩,⟨(R u124 Z3100 124),(R Z6805 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3422,Z7071,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z968 u87 87),Z4402,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1782,Z5449,Z1782,Z1782⟩,⟨Z2670,Z6138,Z2670,Z2670⟩⟩,⟨⟨(R u86 Z264 86),Z3641,Z7353,(R u86 Z264 86)⟩,⟨Z1155,(R Z4569 u106 106),Z1155,Z1155⟩,⟨(R (R Z1974 u104 104) u110 110),Z5552,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6416,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z517,Z3829,(R Z7540 u104 104),Z517⟩,⟨Z1372,Z4720,Z1372,Z1372⟩,⟨Z2215,(R Z5715 u106 106),Z2215,Z2215⟩,⟨Z2946,(R Z6650 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4257,(R Z7704 u64 64),(R (R u78 Z704 78) u110 110)⟩,⟨(R u78 Z1545 78),(R Z5301 u87 87),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u46 Z2458 46),Z5819,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨(R Z3180 u64 64),Z6856,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3489,Z7113,(R u4 Z150 4)⟩,⟨(R u68 Z1008 68),Z4480,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1818,Z5473,Z1818,Z1818⟩,⟨(R u124 Z2703 124),Z6202,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R Z330 u87 87),Z3707,(R Z7428 u104 104),(R Z330 u87 87)⟩,⟨(R u121 Z1270 121),Z4608,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2022,Z5576,Z2022,Z2022⟩,⟨(R u117 Z2844 117),(R Z6470 u104 104),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3875,(R Z7587 u64 64),(R u4 Z560 4)⟩,⟨(R u32 Z1395 32),(R Z5208 u87 87),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2264,Z5738,Z2264,Z2264⟩,⟨(R u57 Z3012 57),Z6716,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4290,(R Z7747 u64 64),(R (R u79 Z757 79) u111 111)⟩,⟨(R u79 Z1598 79),Z5339,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5843,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3259,(R Z6900 u64 64),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3335,(R Z6976 u104 104),(R u1 Z11 1)⟩,⟨Z879,Z4340,(R Z7788 u111 111),Z879⟩,⟨(R u65 Z1689 65),Z5389,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2601,Z5966,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z171 68),Z3574,(R Z7182 u104 104),(R u68 Z171 68)⟩,⟨(R u86 Z1110 86),(R Z4513 u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u53 Z1879 53),Z5498,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2740 117),Z6318,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3754,(R Z7467 u64 64),(R u1 Z389 1)⟩,⟨Z1316,Z4648,Z1316,Z1316⟩,⟨Z2052,(R Z5671 u106 106),Z2052,Z2052⟩,⟨(R Z2911 u104 104),Z6541,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4194 u87 87),Z7644,(R Z624 u14 14)⟩,⟨Z1464,(R Z5251 u87 87),Z1464,Z1464⟩,⟨(R u46 Z2349 46),(R Z5769 u106 106),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u124 Z3088 124),Z6785,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3382,(R Z7028 u111 111),(R u65 Z28 65)⟩,⟨Z935,(R Z4381 u106 106),(R Z7830 u111 111),Z935⟩,⟨Z1744,Z5419,Z1744,Z1744⟩,⟨Z2648,Z6061,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z214 65),Z3613,(R Z7266 u104 104),(R u65 Z214 65)⟩,⟨(R u86 Z1128 86),Z4552,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1931,Z5534,Z1931,Z1931⟩,⟨(R u53 Z2758 53),Z6374,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3795,Z7504,(R Z461 u14 14)⟩,⟨Z1339,Z4690,Z1339,Z1339⟩,⟨(R u46 Z2148 46),Z5692,(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R u121 Z2934 121),(R Z6600 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4226 u87 87),(R Z7676 u104 104),(R u78 Z683 78)⟩,⟨(R u32 Z1501 32),(R Z5281 u87 87),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2407,Z5795,Z2407,Z2407⟩,⟨(R u124 Z3104 124),(R Z6828 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨Z88,Z3430,Z7080,Z88⟩,⟨(R u4 Z976 4),Z4414,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1790,Z5456,Z1790,Z1790⟩,⟨Z2679,(R Z6146 u104 104),Z2679,Z2679⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3649,(R (R Z7387 u64 64) u104 104),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u32 Z1200 32),(R Z4574 u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1979,Z5559,Z1979,Z1979⟩,⟨(R u53 Z2809 53),(R Z6426 u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u79 Z526 79),Z3835,(R Z7558 u111 111),(R u79 Z526 79)⟩,⟨Z1377,Z4732,Z1377,Z1377⟩,⟨Z2224,Z5721,Z2224,Z2224⟩,⟨(R u57 Z2954 57),(R (R Z6661 u104 104) u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4268,(R (R Z7720 u104 104) u111 111),(R u79 Z736 79)⟩,⟨(R u32 Z1555 32),(R Z5309 u87 87),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 Z2465 46),Z5824,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R Z3207 u110 110),(R Z6863 u104 104),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3498,Z7128,(R u4 Z155 4)⟩,⟨(R u68 Z1015 68),Z4486,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),Z5477,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2709 124),(R Z6222 u111 111),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u4 Z340 4),Z3719,Z7434,(R u4 Z340 4)⟩,⟨(R u121 Z1277 121),Z4618,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5586,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2878,(R Z6492 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z566 4),Z3879,Z7597,(R u4 Z566 4)⟩,⟨(R u32 Z1405 32),(R Z5215 u87 87),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u124 Z2274 124),Z5748,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3024 u60 60),(R Z6725 u104 104),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4296,(R Z7753 u64 64),(R (R Z780 u14 14) u15 15)⟩,⟨(R u32 Z1609 32),Z5355,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5849,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u124 Z3291 124),(R Z6931 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3351,Z6992,(R u1 Z15 1)⟩,⟨(R u86 Z891 86),Z4352,(R Z7797 u104 104),(R u86 Z891 86)⟩,⟨(R u65 Z1700 65),Z5395,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,Z5989,Z2608,Z2608⟩⟩,⟨⟨Z175,Z3581,Z7220,Z175⟩,⟨(R u86 Z1116 86),Z4524,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u117 Z1905 117),Z5508,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2744 117),Z6330,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3763,(R Z7477 u104 104),(R u65 Z418 65)⟩,⟨Z1322,Z4660,Z1322,Z1322⟩,⟨Z2083,Z5676,Z2083,Z2083⟩,⟨(R u57 Z2918 57),Z6550,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4206 u87 87),(R Z7649 u111 111),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1471,(R Z5259 u87 87),Z1471,Z1471⟩,⟨(R u46 Z2354 46),(R Z5775 u106 106),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u124 Z3092 124),Z6793,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3388,(R Z7036 u64 64),(R u65 Z32 65)⟩,⟨Z943,Z4388,(R (R Z7836 u64 64) u104 104),Z943⟩,⟨(R Z1762 u106 106),Z5429,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2660,(R Z6098 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z228,Z3617,(R (R Z7280 u104 104) u111 111),Z228⟩,⟨Z1135,(R Z4558 u106 106),Z1135,Z1135⟩,⟨(R u46 Z1938 46),(R Z5543 u106 106),(R u46 Z1938 46),(R u46 Z1938 46)⟩,⟨(R u117 Z2781 117),Z6382,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3803,Z7520,(R Z466 u14 14)⟩,⟨Z1349,Z4704,Z1349,Z1349⟩,⟨Z2160,Z5697,Z2160,Z2160⟩,⟨(R u121 Z2938 121),(R Z6618 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4238 u87 87),(R (R Z7686 u64 64) u111 111),(R u78 Z690 78)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z5287 u87 87),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2415,Z5803,Z2415,Z2415⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6838 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3446,Z7086,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),Z4420,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1803,Z5462,Z1803,Z1803⟩,⟨Z2693,(R Z6166 u64 64),Z2693,Z2693⟩⟩,⟨⟨(R Z302 u15 15),Z3683,Z7402,(R Z302 u15 15)⟩,⟨(R u86 Z1224 86),(R Z4583 u106 106),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z1985,Z5564,Z1985,Z1985⟩,⟨(R u53 Z2819 53),Z6450,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z538 79),Z3841,(R Z7575 u111 111),(R u79 Z538 79)⟩,⟨Z1387,(R Z5197 u87 87),Z1387,Z1387⟩,⟨(R Z2236 u111 111),Z5727,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z6672 u64 64) u104 104),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4274 u106 106),(R Z7732 u64 64),(R u79 Z743 79)⟩,⟨(R u32 Z1562 32),Z5325,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2479 u64 64),Z5830,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R Z3232 u64 64),(R (R Z6873 u64 64) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3505,Z7135,(R u68 Z159 68)⟩,⟨(R u53 Z1038 53),Z4493,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1836 4),Z5482,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),Z6234,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3726,(R Z7441 u111 111),(R u4 Z347 4)⟩,⟨Z1288,Z4623,Z1288,Z1288⟩,⟨Z2032,Z5657,Z2032,Z2032⟩,⟨(R Z2884 u64 64),Z6502,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z3883,(R Z7617 u64 64),(R u68 Z581 68)⟩,⟨Z1423,(R Z5221 u87 87),Z1423,Z1423⟩,⟨(R u124 Z2287 124),(R Z5755 u106 106),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6736,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u79 Z791 79),Z4307,(R Z7760 u111 111),(R u79 Z791 79)⟩,⟨(R u32 Z1617 32),Z5362,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2560,Z5856,Z2560,Z2560⟩,⟨(R u124 Z3296 124),(R Z6940 u104 104),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,Z7009,(R u65 Z20 65)⟩,⟨(R u86 Z901 86),Z4364,(R Z7806 u104 104),(R u86 Z901 86)⟩,⟨Z1720,Z5402,Z1720,Z1720⟩,⟨Z2613,Z6002,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z186 1),Z3587,(R Z7242 u104 104),(R u1 Z186 1)⟩,⟨(R u86 Z1120 86),Z4536,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u117 Z1913 117),Z5524,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2749 117),(R Z6348 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3780,(R (R Z7487 u64 64) u111 111),(R u65 Z427 65)⟩,⟨Z1329,Z4668,Z1329,Z1329⟩,⟨(R u121 Z2121 121),Z5681,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2922 57),(R Z6565 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4211 u87 87),Z7660,(R u79 Z637 79)⟩,⟨Z1479,(R Z5266 u87 87),Z1479,Z1479⟩,⟨(R u46 Z2362 46),(R Z5781 u106 106),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u124 Z3096 124),Z6798,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3415,Z7048,(R u4 (R u1 Z36 1) 4)⟩,⟨Z958,Z4394,(R Z7846 u111 111),Z958⟩,⟨Z1770,Z5445,Z1770,Z1770⟩,⟨Z2665,Z6122,Z2665,Z2665⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3633,Z7333,(R (R Z254 u14 14) u22 22)⟩,⟨Z1146,(R Z4564 u106 106),Z1146,Z1146⟩,⟨Z1957,(R Z5547 u106 106),Z1957,Z1957⟩,⟨(R u117 Z2785 117),Z6406,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z493,Z3823,(R Z7533 u104 104),Z493⟩,⟨Z1364,Z4714,Z1364,Z1364⟩,⟨Z2198,Z5707,Z2198,Z2198⟩,⟨(R u121 Z2942 121),(R Z6630 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4250 u87 87),(R Z7694 u111 111),(R (R u78 Z700 78) u110 110)⟩,⟨(R u86 Z1535 86),(R Z5293 u87 87),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2426 u15 15),Z5812,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6847 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3472,(R Z7094 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z999 68),(R Z4474 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1814,(R Z5468 u106 106),Z1814,Z1814⟩,⟨Z2698,Z6182,Z2698,Z2698⟩⟩,⟨⟨(R Z307 u15 15),Z3690,(R Z7422 u64 64),(R Z307 u15 15)⟩,⟨(R u57 Z1242 57),(R Z4588 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1998,Z5570,Z1998,Z1998⟩,⟨(R u117 Z2833 117),Z6456,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3866,Z7580,(R u4 Z551 4)⟩,⟨Z1391,(R Z5202 u87 87),Z1391,Z1391⟩,⟨(R Z2240 u111 111),Z5732,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2981 121),(R Z6688 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4281,Z7736,(R (R u79 Z753 79) u111 111)⟩,⟨Z1571,Z5332,Z1571,Z1571⟩,⟨(R (R Z2503 u110 110) u111 111),Z5838,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3237,Z6887,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3539,(R Z7144 u64 64),(R u68 Z163 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4505,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u68 Z1853 68),Z5487,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),Z6262,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3732,Z7448,(R u68 Z361 68)⟩,⟨Z1302,Z4634,Z1302,Z1302⟩,⟨Z2038,Z5662,Z2038,Z2038⟩,⟨Z2894,Z6526,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z589 68),Z3910,(R (R Z7631 u64 64) u111 111),(R u68 Z589 68)⟩,⟨(R u124 Z1435 124),(R Z5227 u87 87),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u46 Z2302 46),(R Z5760 u106 106),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u121 Z3039 121),(R Z6747 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4314,(R Z7770 u104 104),(R u1 Z814 1)⟩,⟨(R u32 Z1627 32),(R Z5374 u106 106),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2580,Z5864,Z2580,Z2580⟩,⟨(R u124 Z3307 124),(R Z6953 u104 104),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3321,(R Z6968 u111 111),(R u1 Z7 1)⟩,⟨Z859,(R Z4329 u106 106),(R Z7782 u104 104),Z859⟩,⟨(R (R u32 Z1632 32) u64 64),Z5382,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2585,Z5954,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z168 68),Z3566,(R (R Z7162 u64 64) u104 104),(R u68 Z168 68)⟩,⟨(R u86 Z1105 86),Z4510,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z1865 u104 104),Z5494,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 Z2737 117),Z6306,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3749,(R Z7458 u111 111),(R u68 Z377 68)⟩,⟨Z1313,Z4645,Z1313,Z1313⟩,⟨Z2046,(R Z5667 u106 106),Z2046,Z2046⟩,⟨(R Z2908 u104 104),Z6537,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3966,Z7641,(R (R Z621 u14 14) u15 15)⟩,⟨Z1453,(R (R Z5248 u87 87) u106 106),Z1453,Z1453⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z5766 u106 106),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u124 Z3085 124),(R Z6773 u104 104),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3376,(R Z7021 u64 64),(R u65 Z25 65)⟩,⟨Z924,Z4376,(R Z7821 u104 104),Z924⟩,⟨Z1736,Z5413,Z1736,Z1736⟩,⟨Z2639,(R Z6026 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z208 65),Z3595,(R Z7254 u111 111),(R u65 Z208 65)⟩,⟨(R u86 Z1125 86),Z4547,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u46 Z1926 46),Z5530,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u53 Z2754 53),Z6362,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z440,Z3792,(R Z7495 u104 104),Z440⟩,⟨Z1336,Z4685,Z1336,Z1336⟩,⟨(R Z2131 u106 106),Z5688,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2931 121),(R Z6577 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4218 u87 87),(R Z7672 u64 64),(R u78 Z679 78)⟩,⟨Z1498,(R (R Z5275 u87 87) u106 106),Z1498,Z1498⟩,⟨Z2403,Z5789,Z2403,Z2403⟩,⟨(R u124 Z3101 124),Z6819,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3424,Z7074,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z969 u87 87),Z4406,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1787,Z5450,Z1787,Z1787⟩,⟨Z2672,Z6139,Z2672,Z2672⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3642,(R Z7361 u64 64),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1182,(R Z4570 u106 106),Z1182,Z1182⟩,⟨(R Z1975 u110 110),Z5555,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2806,Z6418,Z2806,Z2806⟩⟩,⟨⟨(R Z518 u15 15),Z3830,Z7544,(R Z518 u15 15)⟩,⟨Z1373,Z4729,Z1373,Z1373⟩,⟨Z2217,(R Z5716 u106 106),Z2217,Z2217⟩,⟨(R u57 Z2951 57),(R Z6652 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4258,(R Z7706 u104 104),(R u79 Z732 79)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5302 u87 87),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2459,Z5821,Z2459,Z2459⟩,⟨Z3197,(R Z6857 u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3491,(R Z7115 u111 111),(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),Z4481,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),Z5474,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2704,Z6206,Z2704,Z2704⟩⟩,⟨⟨Z334,Z3710,(R Z7431 u111 111),Z334⟩,⟨(R u121 Z1271 121),Z4613,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5579,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u117 Z2846 117),Z6474,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3876,Z7588,(R u4 Z561 4)⟩,⟨Z1396,(R Z5210 u87 87),Z1396,Z1396⟩,⟨(R Z2266 u60 60),Z5739,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z3013 57),Z6717,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z758,Z4291,(R Z7748 u104 104),Z758⟩,⟨(R (R Z1601 u87 87) u96 96),Z5352,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5845,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3260 u111 111),Z6907,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3337,(R Z6981 u64 64),(R u1 Z12 1)⟩,⟨(R Z885 u22 22),Z4344,(R Z7790 u64 64),(R Z885 u22 22)⟩,⟨(R u65 Z1692 65),Z5390,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,Z5970,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z172 68),Z3575,Z7191,(R u68 Z172 68)⟩,⟨(R u86 Z1113 86),(R Z4514 u106 106),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u53 Z1885 53),Z5502,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2741 117),Z6319,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3756,(R Z7468 u104 104),(R u1 Z392 1)⟩,⟨Z1317,Z4650,Z1317,Z1317⟩,⟨Z2053,Z5673,Z2053,Z2053⟩,⟨(R u57 Z2914 57),(R Z6545 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4196 u87 87),Z7645,(R u79 (R u78 Z626 78) 79)⟩,⟨Z1468,(R Z5256 u87 87),Z1468,Z1468⟩,⟨(R u46 Z2350 46),(R Z5770 u106 106),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u124 Z3089 124),(R Z6787 u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3384,(R Z7030 u64 64),(R u65 Z29 65)⟩,⟨Z938,(R Z4382 u106 106),(R (R Z7831 u64 64) u111 111),Z938⟩,⟨Z1750,Z5422,Z1750,Z1750⟩,⟨Z2649,Z6070,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z218 65),Z3614,(R Z7272 u104 104),(R u65 Z218 65)⟩,⟨Z1130,(R Z4553 u106 106),Z1130,Z1130⟩,⟨(R u46 Z1935 46),Z5535,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2759 53),(R Z6377 u104 104),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3799,(R Z7506 u104 104),(R Z462 u14 14)⟩,⟨Z1340,Z4692,Z1340,Z1340⟩,⟨(R u46 Z2149 46),Z5693,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2935 121),Z6602,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4228 u87 87),(R (R Z7677 u64 64) u104 104),(R u78 Z684 78)⟩,⟨(R u32 Z1504 32),(R Z5283 u87 87),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2409,Z5798,Z2409,Z2409⟩,⟨Z3105,Z6831,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3441,(R Z7081 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),Z4415,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1797,Z5457,Z1797,Z1797⟩,⟨(R Z2690 u60 60),Z6150,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z281,Z3651,(R Z7389 u111 111),Z281⟩,⟨(R u32 Z1202 32),(R Z4576 u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1981,Z5560,Z1981,Z1981⟩,⟨(R u53 Z2810 53),Z6442,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 Z531 79),Z3837,Z7559,(R u79 Z531 79)⟩,⟨Z1381,(R Z5193 u87 87),Z1381,Z1381⟩,⟨Z2225,Z5723,Z2225,Z2225⟩,⟨(R u57 Z2955 57),(R (R Z6662 u104 104) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z737 79),Z4270,(R Z7721 u104 104),(R u79 Z737 79)⟩,⟨(R u32 Z1557 32),(R Z5312 u87 87),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2467 46),Z5826,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R Z3208 u110 110),(R Z6868 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3500,Z7129,(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),Z4488,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1831 4),Z5479,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2710 124),Z6226,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u4 Z341 4),Z3721,Z7435,(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),Z4620,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5653 u106 106),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z2880 u64 64),Z6493,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z3880,(R Z7604 u64 64),(R u68 Z574 68)⟩,⟨(R u32 Z1406 32),(R Z5216 u87 87),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u124 Z2276 124),Z5752,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6728 u111 111),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4298,(R Z7754 u104 104),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u32 Z1611 32),Z5356,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5852,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3292,Z6932,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3352,(R Z6995 u104 104),(R u1 Z16 1)⟩,⟨(R u86 Z895 86),Z4354,(R Z7800 u111 111),(R u86 Z895 86)⟩,⟨(R u65 Z1703 65),Z5396,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2609,Z5994,Z2609,Z2609⟩⟩,⟨⟨(R u1 Z176 1),Z3582,Z7228,(R u1 Z176 1)⟩,⟨(R u86 Z1117 86),Z4526,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u117 Z1907 117),Z5521,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2745 117),(R Z6338 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3775,(R (R Z7478 u64 64) u104 104),(R u65 Z421 65)⟩,⟨Z1325,Z4665,Z1325,Z1325⟩,⟨(R u57 Z2086 57),Z5678,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2919 57),(R Z6557 u111 111),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4208 u87 87),Z7650,(R u78 Z631 78)⟩,⟨Z1473,(R Z5260 u87 87),Z1473,Z1473⟩,⟨(R u46 Z2356 46),(R Z5777 u106 106),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u124 Z3093 124),Z6794,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3390,Z7038,(R u65 Z33 65)⟩,⟨Z945,Z4389,(R (R Z7840 u104 104) u111 111),Z945⟩,⟨(R Z1763 u106 106),Z5430,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2661,(R Z6100 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3619,(R (R Z7282 u64 64) u104 104),(R (R Z249 u14 14) u22 22)⟩,⟨Z1136,(R Z4560 u106 106),Z1136,Z1136⟩,⟨(R u46 Z1939 46),(R Z5544 u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2782 117),Z6394,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3806,(R Z7521 u64 64),(R u78 Z472 78)⟩,⟨Z1350,Z4706,Z1350,Z1350⟩,⟨Z2189,Z5700,Z2189,Z2189⟩,⟨(R u121 Z2939 121),Z6622,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4245 u87 87),(R Z7687 u64 64),(R u78 Z692 78)⟩,⟨(R u86 Z1531 86),(R Z5288 u87 87),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2418,Z5807,Z2418,Z2418⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6839,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3469,Z7087,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z987 4),Z4470,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,(R Z5465 u106 106),Z1805,Z1805⟩,⟨(R u124 Z2694 124),(R Z6168 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z303 u15 15),Z3684,Z7403,(R Z303 u15 15)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z4584 u106 106),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z1986,Z5565,Z1986,Z1986⟩,⟨(R u53 Z2820 53),Z6453,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z543,Z3854,Z7576,Z543⟩,⟨Z1388,(R (R Z5198 u87 87) u106 106),Z1388,Z1388⟩,⟨(R Z2237 u111 111),Z5728,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6678 u111 111),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4275 u106 106),Z7733,(R u79 Z745 79)⟩,⟨Z1564,Z5326,Z1564,Z1564⟩,⟨Z2499,Z5833,Z2499,Z2499⟩,⟨(R Z3233 u64 64),Z6876,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3506,(R Z7136 u64 64),(R u68 Z160 68)⟩,⟨(R u53 Z1039 53),Z4496,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1837 4),Z5483,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2723 53),Z6246,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3727,Z7442,(R u4 Z351 4)⟩,⟨Z1296,Z4624,Z1296,Z1296⟩,⟨Z2033,Z5658,Z2033,Z2033⟩,⟨(R Z2885 u64 64),(R Z6509 u104 104),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z3884,(R (R Z7620 u104 104) u111 111),(R u68 Z583 68)⟩,⟨(R u124 Z1424 124),(R Z5223 u87 87),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2290 u106 106),(R Z5756 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3036 121),Z6740,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z797 78),Z4308,(R Z7762 u64 64),(R u78 Z797 78)⟩,⟨(R u32 Z1618 32),Z5365,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2573,Z5858,Z2573,Z2573⟩,⟨Z3298,Z6944,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R Z7010 u104 104),(R u65 Z21 65)⟩,⟨(R u86 Z903 86),Z4366,(R (R Z7807 u64 64) u104 104),(R u86 Z903 86)⟩,⟨Z1726,Z5406,Z1726,Z1726⟩,⟨Z2622,(R Z6006 u104 104),Z2622,Z2622⟩⟩,⟨⟨(R u1 Z187 1),Z3589,Z7248,(R u1 Z187 1)⟩,⟨(R u86 Z1121 86),Z4538,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u117 Z1914 117),Z5525,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2750 117),Z6350,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3784,(R Z7488 u64 64),(R u65 Z428 65)⟩,⟨Z1330,Z4670,Z1330,Z1330⟩,⟨(R u121 Z2123 121),Z5683,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2927 57),(R Z6566 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4212 u87 87),(R Z7661 u104 104),(R u79 Z638 79)⟩,⟨Z1485,(R (R Z5269 u87 87) u106 106),Z1485,Z1485⟩,⟨(R u46 Z2365 46),(R Z5782 u106 106),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u124 Z3097 124),Z6799,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3417,(R Z7052 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u87 87),Z4396,(R (R Z7847 u64 64) u111 111),(R Z964 u87 87)⟩,⟨Z1771,Z5446,Z1771,Z1771⟩,⟨Z2666,Z6126,Z2666,Z2666⟩⟩,⟨⟨(R u86 Z257 86),Z3635,(R Z7337 u104 104),(R u86 Z257 86)⟩,⟨Z1151,(R Z4565 u106 106),Z1151,Z1151⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5549 u106 106),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6409,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z503,Z3826,Z7534,Z503⟩,⟨Z1368,Z4715,Z1368,Z1368⟩,⟨Z2207,(R Z5709 u106 106),Z2207,Z2207⟩,⟨(R u121 Z2943 121),Z6634,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4252 u87 87),(R Z7696 u64 64),(R (R u78 Z701 78) u110 110)⟩,⟨(R u78 Z1536 78),(R Z5294 u87 87),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2454,Z5816,Z2454,Z2454⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6848,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3473,Z7108,(R u4 Z145 4)⟩,⟨(R u68 Z1002 68),(R Z4476 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1815,(R Z5469 u106 106),Z1815,Z1815⟩,⟨Z2699,Z6190,Z2699,Z2699⟩⟩,⟨⟨(R u79 Z309 79),Z3691,Z7423,(R u79 Z309 79)⟩,⟨(R u57 Z1248 57),Z4592,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2000,Z5571,Z2000,Z2000⟩,⟨(R u117 Z2834 117),Z6462,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3868,(R Z7582 u104 104),(R u4 Z554 4)⟩,⟨Z1392,(R Z5203 u87 87),Z1392,Z1392⟩,⟨(R Z2241 u111 111),Z5734,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z2999,(R Z6702 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z4282,Z7739,(R (R u79 Z754 79) u111 111)⟩,⟨(R u79 Z1591 79),Z5333,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u111 111),Z5839,(R (R (R Z2504 u104 104) u110 110) u111 111),(R (R (R Z2504 u104 104) u110 110) u111 111)⟩,⟨Z3244,Z6889,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3540,(R Z7146 u104 104),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),Z4506,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),Z5488,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),(R Z6270 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3735,(R Z7450 u111 111),(R u68 Z365 68)⟩,⟨Z1305,Z4636,Z1305,Z1305⟩,⟨Z2040,(R Z5663 u106 106),Z2040,Z2040⟩,⟨Z2900,(R Z6530 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z590 68),Z3926,Z7633,(R u68 Z590 68)⟩,⟨(R u124 Z1436 124),(R Z5228 u87 87),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2321,(R Z5761 u106 106),Z2321,Z2321⟩,⟨(R u121 Z3040 121),Z6750,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4316,Z7771,(R u65 Z840 65)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5375 u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2581,Z5868,Z2581,Z2581⟩,⟨(R Z3314 u96 96),(R Z6958 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3331,(R Z6970 u64 64),(R u1 Z8 1)⟩,⟨Z864,(R Z4330 u106 106),(R (R Z7784 u104 104) u111 111),Z864⟩,⟨Z1659,Z5383,Z1659,Z1659⟩,⟨Z2599,Z5958,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z169 68),Z3568,(R (R Z7171 u64 64) u111 111),(R u68 Z169 68)⟩,⟨(R u86 Z1107 86),Z4511,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1871,Z5495,Z1871,Z1871⟩,⟨(R u117 Z2738 117),Z6309,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z384 u104 104),Z3750,(R Z7460 u64 64),(R Z384 u104 104)⟩,⟨Z1314,Z4646,Z1314,Z1314⟩,⟨Z2047,(R Z5668 u106 106),Z2047,Z2047⟩,⟨(R Z2909 u104 104),Z6538,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3967,(R Z7642 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨Z1455,(R Z5249 u87 87),Z1455,Z1455⟩,⟨(R Z2346 u110 110),(R Z5767 u106 106),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u124 Z3086 124),Z6779,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3378,(R (R Z7024 u104 104) u111 111),(R u65 Z26 65)⟩,⟨Z926,Z4378,(R (R Z7822 u64 64) u104 104),Z926⟩,⟨Z1738,Z5414,Z1738,Z1738⟩,⟨Z2646,(R Z6028 u64 64),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z212 65),Z3596,(R Z7256 u64 64),(R u65 Z212 65)⟩,⟨(R u86 Z1126 86),Z4548,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1928,Z5531,Z1928,Z1928⟩,⟨(R u53 Z2755 53),Z6366,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z450,Z3793,(R Z7500 u64 64),Z450⟩,⟨Z1337,Z4686,Z1337,Z1337⟩,⟨Z2145,Z5689,Z2145,Z2145⟩,⟨(R u121 Z2932 121),(R Z6578 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4222 u87 87),(R Z7673 u104 104),(R u78 Z680 78)⟩,⟨Z1499,(R (R Z5276 u87 87) u106 106),Z1499,Z1499⟩,⟨Z2404,Z5792,Z2404,Z2404⟩,⟨(R u124 Z3102 124),Z6821,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3425,(R Z7076 u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,Z4408,Z970,Z970⟩,⟨Z1788,Z5452,Z1788,Z1788⟩,⟨Z2673,Z6142,Z2673,Z2673⟩⟩,⟨⟨(R u78 Z269 78),Z3645,(R Z7369 u64 64),(R u78 Z269 78)⟩,⟨(R u32 Z1190 32),(R Z4572 u106 106),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5557,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u53 Z2807 53),Z6422,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z522,Z3832,(R Z7545 u64 64),Z522⟩,⟨Z1375,Z4730,Z1375,Z1375⟩,⟨Z2219,Z5717,Z2219,Z2219⟩,⟨(R u57 Z2952 57),(R Z6653 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4265,(R Z7711 u64 64),(R u79 Z733 79)⟩,⟨Z1553,(R Z5305 u87 87),Z1553,Z1553⟩,⟨Z2461,Z5822,Z2461,Z2461⟩,⟨(R Z3205 u110 110),(R Z6860 u111 111),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3493,(R Z7117 u64 64),(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),Z4482,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),Z5475,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2706 124),(R Z6210 u104 104),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z335 4),Z3712,Z7432,(R u4 Z335 4)⟩,⟨(R u121 Z1274 121),Z4614,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5582,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2857 u87 87),Z6486,(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u4 Z563 4),Z3877,Z7595,(R u4 Z563 4)⟩,⟨(R u32 Z1399 32),(R (R Z5212 u87 87) u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2267 u60 60),Z5741,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z3014 57),Z6723,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u32 Z777 32),Z4292,Z7749,(R u32 Z777 32)⟩,⟨(R u32 Z1607 32),(R Z5353 u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5846,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R Z3261 u111 111),(R Z6914 u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3339,(R Z6986 u104 104),(R u1 Z13 1)⟩,⟨(R Z887 u22 22),Z4346,(R (R Z7795 u64 64) u111 111),(R Z887 u22 22)⟩,⟨(R u65 Z1694 65),Z5391,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,Z5975,Z2605,Z2605⟩⟩,⟨⟨(R u68 Z173 68),Z3577,Z7197,(R u68 Z173 68)⟩,⟨(R u86 Z1114 86),(R Z4516 u106 106),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u117 Z1900 117),Z5504,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2742 117),Z6322,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3757,(R Z7473 u64 64),(R u1 Z398 1)⟩,⟨Z1319,Z4652,Z1319,Z1319⟩,⟨Z2055,Z5674,Z2055,Z2055⟩,⟨(R u57 Z2916 57),(R Z6546 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4198 u87 87),(R Z7646 u104 104),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1469,(R Z5257 u87 87),Z1469,Z1469⟩,⟨(R u46 Z2351 46),(R Z5772 u106 106),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u124 Z3090 124),Z6791,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3385,(R Z7034 u111 111),(R u65 Z30 65)⟩,⟨Z940,(R Z4384 u106 106),(R Z7832 u64 64),Z940⟩,⟨(R Z1760 u106 106),Z5423,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2658,(R Z6077 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z219 65),Z3615,(R Z7275 u111 111),(R u65 Z219 65)⟩,⟨Z1132,(R Z4556 u106 106),Z1132,Z1132⟩,⟨Z1936,Z5538,Z1936,Z1936⟩,⟨(R u53 Z2761 53),(R Z6378 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z464,Z3800,(R Z7511 u64 64),Z464⟩,⟨Z1341,Z4701,Z1341,Z1341⟩,⟨Z2151,Z5694,Z2151,Z2151⟩,⟨(R u121 Z2936 121),(R Z6606 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4230 u87 87),(R Z7679 u111 111),(R u78 Z686 78)⟩,⟨Z1507,(R Z5284 u87 87),Z1507,Z1507⟩,⟨Z2412,Z5800,Z2412,Z2412⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6833 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3443,Z7082,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),Z4416,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1799,Z5458,Z1799,Z1799⟩,⟨(R Z2691 u60 60),Z6162,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z291,Z3674,(R (R Z7396 u64 64) u111 111),Z291⟩,⟨(R Z1205 u22 22),(R Z4581 u106 106),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z1982,Z5561,Z1982,Z1982⟩,⟨(R u53 Z2817 53),(R Z6446 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z532 79),Z3839,Z7567,(R u79 Z532 79)⟩,⟨Z1384,(R Z5194 u87 87),Z1384,Z1384⟩,⟨Z2230,Z5724,Z2230,Z2230⟩,⟨(R u57 Z2956 57),(R Z6666 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z739 79),Z4272,(R (R Z7722 u64 64) u104 104),(R u79 Z739 79)⟩,⟨(R u32 Z1558 32),Z5315,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u46 Z2469 46),Z5827,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R Z3209 u110 110),(R (R Z6871 u104 104) u111 111),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3501,(R Z7131 u104 104),(R u4 Z157 4)⟩,⟨Z1018,Z4489,Z1018,Z1018⟩,⟨(R u4 Z1833 4),Z5480,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2715,(R Z6230 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z345 4),Z3722,Z7436,(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),Z4621,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2029 u111 111),Z5655,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2881 u64 64),Z6494,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z3881,(R Z7611 u64 64),(R u68 Z577 68)⟩,⟨(R Z1418 u60 60),(R Z5218 u87 87),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2278 124),(R Z5753 u106 106),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6730 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4305,(R (R Z7756 u104 104) u111 111),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u32 Z1612 32),Z5359,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5853,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3293,Z6934,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3353,(R Z7000 u64 64),(R u1 Z17 1)⟩,⟨(R u86 Z897 86),Z4361,Z7801,(R u86 Z897 86)⟩,⟨Z1706,Z5399,Z1706,Z1706⟩,⟨Z2610,Z5998,Z2610,Z2610⟩⟩,⟨⟨(R u1 Z180 1),Z3585,(R Z7232 u104 104),(R u1 Z180 1)⟩,⟨(R u86 Z1118 86),Z4528,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u117 Z1909 117),(R Z5522 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2747 117),Z6342,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3776,(R Z7482 u64 64),(R u65 Z422 65)⟩,⟨Z1326,Z4666,Z1326,Z1326⟩,⟨(R u57 Z2089 57),Z5679,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2920 57),Z6561,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4209 u87 87),(R Z7651 u64 64),(R u78 Z633 78)⟩,⟨Z1474,(R Z5261 u87 87),Z1474,Z1474⟩,⟨(R u46 Z2359 46),(R Z5778 u106 106),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u124 Z3094 124),Z6796,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,Z7042,(R u65 Z34 65)⟩,⟨Z947,Z4390,(R (R (R Z7841 u64 64) u104 104) u111 111),Z947⟩,⟨(R Z1764 u106 106),Z5443,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2662,Z6110,Z2662,Z2662⟩⟩,⟨⟨(R Z250 u14 14),Z3620,(R Z7284 u111 111),(R Z250 u14 14)⟩,⟨Z1137,(R Z4561 u106 106),Z1137,Z1137⟩,⟨(R u46 Z1942 46),(R Z5545 u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6398 u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3808,(R Z7530 u64 64),(R u78 Z478 78)⟩,⟨Z1358,Z4708,Z1358,Z1358⟩,⟨Z2194,Z5703,Z2194,Z2194⟩,⟨(R u121 Z2940 121),(R Z6626 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4246 u87 87),Z7688,(R u78 Z695 78)⟩,⟨(R u78 Z1532 78),(R Z5290 u87 87),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2423 u15 15),Z5809,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6840,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3470,Z7088,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z989 4),Z4472,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1808,(R Z5466 u106 106),Z1808,Z1808⟩,⟨Z2696,Z6174,Z2696,Z2696⟩⟩,⟨⟨Z304,Z3686,(R Z7410 u64 64),Z304⟩,⟨Z1235,(R Z4585 u106 106),Z1235,Z1235⟩,⟨Z1990,Z5567,Z1990,Z1990⟩,⟨(R u53 Z2821 53),Z6454,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z546,Z3856,(R Z7577 u64 64),Z546⟩,⟨Z1389,(R Z5199 u87 87),Z1389,Z1389⟩,⟨(R Z2238 u111 111),Z5730,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2977 121),Z6682,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4276 u106 106),Z7734,(R u79 Z748 79)⟩,⟨Z1566,Z5328,Z1566,Z1566⟩,⟨(R (R (R Z2501 u104 104) u110 110) u111 111),Z5834,(R (R (R Z2501 u104 104) u110 110) u111 111),(R (R (R Z2501 u104 104) u110 110) u111 111)⟩,⟨(R Z3234 u64 64),(R (R Z6882 u64 64) u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3536,Z7137,(R u68 Z161 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4497,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u4 Z1838 4),Z5484,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),Z6250,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3729,(R Z7443 u64 64),(R u4 Z352 4)⟩,⟨Z1299,Z4625,Z1299,Z1299⟩,⟨Z2034,Z5659,Z2034,Z2034⟩,⟨Z2890,(R Z6510 u104 104),Z2890,Z2890⟩⟩,⟨⟨(R u68 Z586 68),Z3885,(R (R Z7622 u64 64) u104 104),(R u68 Z586 68)⟩,⟨(R u124 Z1429 124),(R (R Z5225 u87 87) u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2295,(R Z5757 u106 106),Z2295,Z2295⟩,⟨(R u121 Z3037 121),(R Z6742 u104 104),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z799 78),Z4310,(R (R Z7767 u64 64) u111 111),(R u78 Z799 78)⟩,⟨(R u32 Z1620 32),Z5366,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2576,Z5859,Z2576,Z2576⟩,⟨(R u124 Z3301 124),(R Z6945 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R Z7013 u111 111),(R u65 Z22 65)⟩,⟨(R u86 Z908 86),Z4368,(R Z7809 u111 111),(R u86 Z908 86)⟩,⟨Z1729,Z5407,Z1729,Z1729⟩,⟨Z2623,Z6010,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z193 1),Z3591,Z7250,(R u1 Z193 1)⟩,⟨(R u86 Z1122 86),Z4540,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u117 Z1917 117),Z5526,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2751 117),Z6354,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3786,Z7490,(R u65 Z430 65)⟩,⟨Z1331,Z4671,Z1331,Z1331⟩,⟨(R u121 Z2125 121),Z5685,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2928 57),(R Z6567 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4213 u87 87) u106 106),Z7662,(R u79 Z639 79)⟩,⟨Z1495,(R (R Z5270 u87 87) u106 106),Z1495,Z1495⟩,⟨(R u46 (R Z2371 u14 14) 46),(R Z5784 u106 106),(R u46 (R Z2371 u14 14) 46),(R u46 (R Z2371 u14 14) 46)⟩,⟨(R u124 Z3098 124),(R Z6800 u104 104),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3418,Z7056,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z966 u87 87),Z4398,(R (R Z7852 u64 64) u111 111),(R Z966 u87 87)⟩,⟨Z1773,Z5447,Z1773,Z1773⟩,⟨Z2667,Z6129,Z2667,Z2667⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3637,(R Z7342 u64 64),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1153,(R Z4566 u106 106),Z1153,Z1153⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5550 u106 106),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u117 Z2787 117),Z6410,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3827,(R Z7538 u64 64),(R Z514 u15 15)⟩,⟨Z1369,Z4716,Z1369,Z1369⟩,⟨Z2210,(R Z5710 u106 106),Z2210,Z2210⟩,⟨(R u121 Z2944 121),(R Z6642 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4254,Z7697,(R (R u78 Z702 78) u110 110)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z5296 u87 87),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u46 Z2455 46),Z5817,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3158,Z6851,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3475,Z7110,(R u4 Z147 4)⟩,⟨(R u68 Z1004 68),Z4477,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1816,(R Z5471 u106 106),Z1816,Z1816⟩,⟨(R u124 Z2700 124),Z6193,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u79 Z316 79),Z3692,Z7424,(R u79 Z316 79)⟩,⟨(R u121 Z1265 121),Z4596,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2001,Z5573,Z2001,Z2001⟩,⟨(R u117 Z2835 117),Z6466,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3873,(R Z7585 u111 111),(R u4 Z555 4)⟩,⟨Z1393,(R Z5206 u87 87),Z1393,Z1393⟩,⟨Z2242,Z5736,Z2242,Z2242⟩,⟨(R u57 Z3010 57),(R (R Z6708 u64 64) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z4286,(R Z7740 u64 64),(R (R u79 Z755 79) u111 111)⟩,⟨Z1592,Z5334,Z1592,Z1592⟩,⟨(R (R Z2505 u104 104) u111 111),Z5841,(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,⟨Z3246,Z6893,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3543,Z7147,(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),Z4507,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1859 68),Z5490,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),Z6294,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3737,(R Z7452 u64 64),(R u68 Z366 68)⟩,⟨Z1310,Z4641,Z1310,Z1310⟩,⟨Z2042,(R Z5664 u106 106),Z2042,Z2042⟩,⟨Z2903,(R Z6532 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z592 68),(R Z3934 u106 106),Z7634,(R u68 Z592 68)⟩,⟨(R Z1441 u96 96),(R Z5233 u87 87),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2339,(R Z5762 u106 106),Z2339,Z2339⟩,⟨(R u121 Z3041 121),Z6756,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4321,Z7774,(R u65 Z843 65)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5378 u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2582,Z5871,Z2582,Z2582⟩,⟨Z3317,Z6961,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40582 ok40582)
