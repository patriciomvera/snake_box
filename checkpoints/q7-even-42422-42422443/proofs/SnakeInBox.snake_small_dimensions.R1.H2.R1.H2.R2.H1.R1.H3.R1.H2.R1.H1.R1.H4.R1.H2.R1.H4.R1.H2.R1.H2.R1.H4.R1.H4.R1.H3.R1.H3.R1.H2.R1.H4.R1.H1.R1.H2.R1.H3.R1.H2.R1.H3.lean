import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s35923 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17114718431) (lf 846777889042399264) (lf 90117)) (node (lf 125905692598437) (lf 963882479503720524) (lf 125905692598437) (lf 125905692598437)) (node (lf 14161584323) (lf 1144050657277182010) (lf 14161584323) (lf 14161584323)) (node (lf 15101321435) (lf 1022435873809694758) (lf 15101321435) (lf 15101321435))) (node (node (lf 1384601) (lf 3260709) (lf 990895283255083046) (lf 1384601)) (node (lf 33538393350157) (lf 139653010219104) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107521035) (lf 1144037465016500310) (lf 6107521035) (lf 6107521035)) (node (lf 108203214782563297027211302) (lf 138003474858054) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812127763) (lf 3408215) (lf 990910678028714046) (lf 1812127763)) (node (lf 16174686381) (lf 8412697176895033917484) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192721) (lf 1022439170599796748) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859787) (lf 792711602964267022) (lf 1859787) (lf 1859787))) (node (node (lf 12550627475) (lf 126452897726469) (lf 12550627475) (lf 12550627475)) (node (lf 12416622745) (lf 8486421107193269551156) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631447) (lf 1022431474957811738) (lf 122609976631447) (lf 122609976631447)) (node (lf 679987) (lf 8191093041535610290198) (lf 679987) (lf 679987)))) (node (node (node (lf 1335431) (lf 3416479) (lf 120959432949792) (lf 1335431)) (node (lf 783718705347707014) (lf 123154362794068) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 125907840311491) (lf 9150593979034708475980) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018385) (lf 1022420481854636088) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7453250302387237781643) (lf 3244337) (lf 7969930285327948841008) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 1117019159478976517) (lf 103915460010125) (lf 103915460010125)) (node (lf 12248998395249496195084) (lf 9150612001129799385178) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129454243913) (lf 1044959922616074328) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10182981044251920580612) (lf 3318163) (lf 1044956074325377112) (lf 10182981044251920580612)) (node (lf 31339638579221) (lf 1144050656337657900) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178579089) (lf 1022435872199081998) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177957) (lf 990896381156114446) (lf 16175177957) (lf 16175177957))) (node (node (lf 120958896783500) (lf 1116987273641295879) (lf 120958896783500) (lf 120958896783500)) (node (lf 105015911276715) (lf 1144031965176578100) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769431) (lf 138001057775648) (lf 66526963769431) (lf 66526963769431)) (node (lf 1728691) (lf 7305757412386998288406) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1613957) (lf 3162383) (lf 7969786163542802956324) (lf 1613957)) (node (lf 11342766245) (lf 1026938371845161046) (lf 11342766245) (lf 11342766245)) (node (lf 127008023060679) (lf 1080981565829988436) (lf 127008023060679) (lf 127008023060679)) (node (lf 1013431976714764496) (lf 1022425979681292348) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1215997189231337478) (lf 3440955) (lf 7674728341350577111096) (lf 1215997189231337478)) (node (lf 91277957943850287122169870) (lf 8855220876281263800364) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960629901) (lf 1144046261780742240) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835915977) (lf 936825693675978764) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2214797335) (lf 3539303) (lf 2214797335) (lf 2214797335)) (node (lf 103916265447589) (lf 1080959575597416494) (lf 103916265447589) (lf 103916265447589)) (node (lf 981902380672499858) (lf 1022435872601735188) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1958119) (lf 828743699054985236) (lf 1958119) (lf 1958119))) (node (node (lf 122058542629006) (lf 139649654046725) (lf 122058542629006) (lf 122058542629006)) (node (lf 1548475) (lf 9150666023434607001652) (lf 1548475) (lf 1548475)) (node (lf 136903762043081) (lf 124809065988128) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783975) (lf 999920073622405142) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 335889) (lf 3326231) (lf 8191327236412815376420) (lf 335889)) (node (lf 3959775243) (lf 1080983766262743130) (lf 3959775243) (lf 3959775243)) (node (lf 7047159881) (lf 139653278367828) (lf 7047159881) (lf 7047159881)) (node (lf 13134568224772871192612) (lf 972881979761164350) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 5435957261) (lf 3227975) (lf 990900782289698876) (lf 5435957261)) (node (lf 8781505959233624260750) (lf 7896125292435443646508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966939847) (lf 124803965255692) (lf 14966939847) (lf 14966939847)) (node (lf 892971) (lf 990900779068473356) (lf 892971) (lf 892971))) (node (node (lf 1269787) (lf 3473779) (lf 1269787) (lf 1269787)) (node (lf 3825524759) (lf 1144039661355434030) (lf 3825524759) (lf 3825524759)) (node (lf 47834326425623) (lf 1022431474689376278) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175194289) (lf 8560136008302017871892) (lf 16175194289) (lf 16175194289))) (node (node (lf 12013854883) (lf 1116991672695062580) (lf 12013854883) (lf 12013854883)) (node (lf 12819325103) (lf 8486484160886587736122) (lf 12819325103) (lf 12819325103)) (node (lf 122610379350171) (lf 1022425978070679588) (lf 122610379350171) (lf 122610379350171)) (node (lf 16712114393) (lf 999920073890840602) (lf 16712114393) (lf 16712114393))))) (node (node (node (node (lf 286727) (lf 2089201) (lf 999900278654697504) (lf 286727)) (node (lf 8412490009117514285188) (lf 1035940073541779532) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55530505150531) (lf 1035940071327039564) (lf 55530505150531) (lf 55530505150531)) (node (lf 1843423) (lf 1022439172344627238) (lf 1843423) (lf 1843423))) (node (node (lf 1138699) (lf 3260711) (lf 8191210143922015158310) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 1080989263820882020) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 8855473100950141190230) (lf 13758980235) (lf 13758980235)) (node (lf 128108608413863) (lf 1130522267685158992) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013707411) (lf 3227993) (lf 1044956072580546622) (lf 12013707411)) (node (lf 1466419) (lf 8855446056262632734764) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461164236816) (lf 1022399588314824718) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1663147) (lf 7305649321597894688782) (lf 1663147) (lf 1663147))) (node (node (lf 10403094669) (lf 810742494416699399) (lf 10403094669) (lf 10403094669)) (node (lf 16711622825) (lf 963869282075836468) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068439) (lf 124809334964250) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007267) (lf 8191102048734865047574) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1597579) (lf 3178761) (lf 1044943972181000224) (lf 1597579)) (node (lf 1035923583015338118) (lf 131948912214021) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026930679425286276) (lf 9150611993433217990732) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1585320401457315920) (lf 1022435875017654328) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81000834017446539126980612) (lf 3375413) (lf 8191327243009885143088) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 139653412601863) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082885) (lf 1144040763819868250) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642341) (lf 127558584336488) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12147925139) (lf 3440993) (lf 12147925139) (lf 12147925139)) (node (lf 33538930286629) (lf 9150395804158429397038) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107603027) (lf 124804502126612) (lf 6107603027) (lf 6107603027)) (node (lf 15906676909) (lf 990900779202691086) (lf 15906676909) (lf 15906676909))) (node (node (lf 12819062935) (lf 139649520558124) (lf 12819062935) (lf 12819062935)) (node (lf 9224227824150620029082) (lf 1144034164199866420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287332377) (lf 104460248924192) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443547829) (lf 8191201127926667378710) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 319495) (lf 3293455) (lf 7010591500505180471332) (lf 319495)) (node (lf 11879653541) (lf 1080981567239487574) (lf 11879653541) (lf 11879653541)) (node (lf 15503909063) (lf 1035947767908483156) (lf 15503909063) (lf 15503909063)) (node (lf 811075) (lf 972880880249536572) (lf 811075) (lf 811075))) (node (node (lf 1187983) (lf 3195197) (lf 990906279579484216) (lf 1187983)) (node (lf 105015240155303) (lf 8264952087519248678956) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132620) (lf 1144046262049177700) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789388457) (lf 990883186882166796) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3825410069) (lf 3342697) (lf 3825410069) (lf 3825410069)) (node (lf 6936804533563976614036) (lf 8855401021365870575662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1531272257522516036) (lf 1044959918052671508) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1958063) (lf 7674584206371291693076) (lf 1958063) (lf 1958063))) (node (node (lf 1297089471455625232) (lf 837768495663366196) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1548469) (lf 9150503897146556252218) (lf 1548469) (lf 1548469)) (node (lf 1117015867454570648) (lf 16846127136) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 66528440295513) (lf 999883785980084250) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 79791760605869320014184452) (lf 3178785) (lf 7674638259462424887334) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 139652607197191) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 1117024657037197396) (lf 15638012103) (lf 15638012103)) (node (lf 134705812644005) (lf 1044959920871243838) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 9731956877) (lf 3440973) (lf 8560226102284798001212) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 1008900880974118956) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14966907023) (lf 1022413881831981068) (lf 14966907023) (lf 14966907023)) (node (lf 811051) (lf 999920072951316492) (lf 811051) (lf 811051))) (node (node (lf 1270064574753816586) (lf 3424633) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 11437512784544570687510) (lf 9150666020136072118318) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 103367511432038939215151126) (lf 138003474464790) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175177905) (lf 999920073488187412) (lf 16175177905) (lf 16175177905))) (node (node (lf 29140078338083) (lf 139650057429044) (lf 29140078338083) (lf 29140078338083)) (node (lf 1564857) (lf 8486511182484352008250) (lf 1564857) (lf 1564857)) (node (lf 9224362949183415074970) (lf 1022439172210409508) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16712016057) (lf 846766893925957664) (lf 16712016057) (lf 16712016057))))) (node (node (node (node (lf 548875) (lf 2040033) (lf 120958896013344) (lf 548875)) (node (lf 1368103) (lf 139651668025420) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 8412679180088710447180) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114587355) (lf 1022420481317765168) (lf 17114587355) (lf 17114587355))) (node (node (lf 5033271307) (lf 3457325) (lf 8191327237512327004198) (lf 5033271307)) (node (lf 97318390292621) (lf 1117018059967332359) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504387) (lf 1144046261109653590) (lf 14698504387) (lf 14698504387)) (node (lf 8781695141208057757862) (lf 1022439175163199568) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14161207443) (lf 3359067) (lf 8560262135479863541828) (lf 14161207443)) (node (lf 417827) (lf 8855464070661142249516) (lf 417827) (lf 417827)) (node (lf 14027432081) (lf 1022408384407977998) (lf 14027432081) (lf 14027432081)) (node (lf 925805) (lf 7969786151448175050766) (lf 925805) (lf 925805))) (node (node (lf 14832328845) (lf 94566926155820) (lf 14832328845) (lf 14832328845)) (node (lf 34638710399003) (lf 1035926877187506228) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061571222) (lf 137999715434528) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023651) (lf 8191147084731138834454) (lf 2023651) (lf 2023651)))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 122060555403296) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 17046339589) (lf 3825541159) (lf 3825541159)) (node (lf 12027664485213765386246) (lf 1144040762880344140) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 123710025212121) (lf 1022439173552586808) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 112711552835723) (lf 3408183) (lf 7674692312553558081592) (lf 112711552835723)) (node (lf 1433647) (lf 139654083944560) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 8486529217773582450784) (lf 121510062301381) (lf 121510062301381)) (node (lf 66528037642281) (lf 6493893502061884063756) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5838659603) (lf 3391845) (lf 5838659603) (lf 5838659603)) (node (lf 11363464596172608782372) (lf 8855274920576303972398) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5839151171) (lf 1022413882368851988) (lf 5839151171) (lf 5839151171)) (node (lf 7584211047) (lf 999920073085534222) (lf 7584211047) (lf 7584211047))) (node (node (lf 14966841499) (lf 963865986695086126) (lf 14966841499) (lf 14966841499)) (node (lf 1548349) (lf 1144037462734798900) (lf 1548349) (lf 1548349)) (node (lf 66526963769369) (lf 124807723647008) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147479) (lf 8191210135125922136086) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1368199) (lf 3227925) (lf 7010609514903689986084) (lf 1368199)) (node (lf 15637815465) (lf 139652338728965) (lf 15637815465) (lf 15637815465)) (node (lf 5436416071) (lf 1026943867054456916) (lf 5436416071) (lf 5436416071)) (node (lf 1859779) (lf 124809335242812) (lf 1859779) (lf 1859779))) (node (node (lf 1433743) (lf 3547567) (lf 8191327247407931654200) (lf 1433743)) (node (lf 131403519221903) (lf 7527109346167288709164) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966989003) (lf 1144050660229972070) (lf 14966989003) (lf 14966989003)) (node (lf 9150666052579048063144) (lf 990888684440387596) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5973155865) (lf 3285391) (lf 5973155865) (lf 5973155865)) (node (lf 9002857884217955877012) (lf 1144034163797213230) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1022408384944848918) (lf 1761367) (lf 1761367)) (node (lf 62129454063665) (lf 7010591491709087449108) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1297089471455625232) (lf 981883683739484212) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4228341807) (lf 1116994970223018042) (lf 4228341807) (lf 4228341807)) (node (lf 1794139) (lf 138004279394336) (lf 1794139) (lf 1794139)) (node (lf 1693419988264353848) (lf 7674692296060883664922) (lf 1693419988264353848) (lf 1693419988264353848)))) (node (node (node (lf 1646727) (lf 3293473) (lf 8560081975002093977638) (lf 1646727)) (node (lf 12550758563) (lf 1035951068658057312) (lf 12550758563) (lf 12550758563)) (node (lf 14564335817) (lf 8412697199984778100822) (lf 14564335817) (lf 14564335817)) (node (lf 9003074085041039229092) (lf 124809335308356) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14026940557) (lf 3244369) (lf 1044956072446328892) (lf 14026940557)) (node (lf 11216124826914660876304) (lf 8043744281021662281772) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 999913480043151502) (lf 1022421578413490188) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1941731) (lf 6124994650483552600078) (lf 1941731) (lf 1941731))) (node (node (lf 1269899) (lf 3375485) (lf 1269899) (lf 1269899)) (node (lf 3825639465) (lf 8043618184630142189620) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748119) (lf 124804904779802) (lf 119311441748119) (lf 119311441748119)) (node (lf 132506789224625) (lf 792716001010778134) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 55528894341157) (lf 1035930175722176519) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548465) (lf 8855464078357723643962) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 1130504672680280102) (lf 14832853197) (lf 14832853197)) (node (lf 2089211) (lf 828753594659684384) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 972881979022753824) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 117656804573268) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 1144031966787190860) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827031) (lf 1022435874480783408) (lf 1827031) (lf 1827031))) (node (node (lf 11476770955) (lf 3457327) (lf 7969840213335401267248) (lf 11476770955)) (node (lf 130304007577765) (lf 139653278654564) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921869) (lf 8855446081551400173658) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454243941) (lf 124809335472216) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1220629) (lf 3490139) (lf 8560262142076933308496) (lf 1220629)) (node (lf 12550824099) (lf 9150620983040286703660) (lf 12550824099) (lf 12550824099)) (node (lf 16174948497) (lf 1022420479036063758) (lf 16174948497) (lf 16174948497)) (node (lf 7315693645) (lf 990893082621181966) (lf 7315693645) (lf 7315693645))) (node (node (lf 14832607373) (lf 1035922481221517356) (lf 14832607373) (lf 14832607373)) (node (lf 11584834534455804051482) (lf 8265105214304626065460) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1777753) (lf 124806381305888) (lf 1777753) (lf 1777753)) (node (lf 2056403) (lf 990893083158052886) (lf 2056403) (lf 2056403)))) (node (node (node (lf 565253) (lf 3244301) (lf 8560036937906308562980) (lf 565253)) (node (lf 7046766629) (lf 981902372551442437) (lf 7046766629) (lf 7046766629)) (node (lf 12027736550504384708614) (lf 981902372551442516) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123709890961617) (lf 1022421581634715708) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7527046280383705464964) (lf 3277113) (lf 8560136028093227171896) (lf 7527046280383705464964)) (node (lf 34637904994319) (lf 139654620815480) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323533) (lf 8855473106447699329120) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789404901) (lf 6936651388628737638412) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14429642899) (lf 3359079) (lf 14429642899) (lf 14429642899)) (node (lf 101716973740197) (lf 963865983540953134) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134467) (lf 1022421578950361108) (lf 14430134467) (lf 14430134467)) (node (lf 17114734831) (lf 6936651393026784149524) (lf 17114734831) (lf 17114734831))) (node (node (lf 14966841487) (lf 1035923578652311557) (lf 14966841487) (lf 14966841487)) (node (lf 4094074925) (lf 1144039661758087220) (lf 4094074925) (lf 4094074925)) (node (lf 103972048106303450790821912) (lf 114355853721632) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 974935) (lf 8191246163922941165590) (lf 974935) (lf 974935)))) (node (node (node (lf 204807) (lf 3162391) (lf 8560136017098110894116) (lf 204807)) (node (lf 3154485291) (lf 1008926172224684122) (lf 3154485291) (lf 3154485291)) (node (lf 5973286981) (lf 139653009899604) (lf 5973286981) (lf 5973286981)) (node (lf 59930430971941) (lf 1044938474623098940) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 3288473615) (lf 3293509) (lf 7969849227131725791292) (lf 3288473615)) (node (lf 8781505959783715651750) (lf 8412553061706957799468) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027382927) (lf 1022398488668962828) (lf 14027382927) (lf 14027382927)) (node (lf 9150666052578913616040) (lf 990895281510252556) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12416393365) (lf 3482023) (lf 12416393365) (lf 12416393365)) (node (lf 3825623063) (lf 1144037462332145710) (lf 3825623063) (lf 3825623063)) (node (lf 65427317923927) (lf 1022420479572934678) (lf 65427317923927) (lf 65427317923927)) (node (lf 13577312605488242360368) (lf 7010609506107596963860) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11208532131) (lf 1035926879268028468) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 8855401027962940342330) (lf 17114325179) (lf 17114325179)) (node (lf 1558297154224275530) (lf 846766896543399972) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 16712130777) (lf 990900780007997466) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1646725) (lf 3457315) (lf 990893084231794726) (lf 1646725)) (node (lf 26941055131685) (lf 1117015861950873696) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 8412724221582542372950) (lf 1663051) (lf 1663051)) (node (lf 65427989127239) (lf 1044959921273897028) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1543675923) (lf 3391829) (lf 7969930293024530235454) (lf 1543675923)) (node (lf 11879702673) (lf 8855401020266358947884) (lf 11879702673) (lf 11879702673)) (node (lf 1071978770662473870) (lf 1130517865075179532) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1958115) (lf 990874390923231246) (lf 1958115) (lf 1958115))) (node (node (lf 14698111123) (lf 3473789) (lf 14698111123) (lf 14698111123)) (node (lf 8120639513) (lf 9150422829054728552500) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415303) (lf 1022413882771505178) (lf 135804250415303) (lf 135804250415303)) (node (lf 974931) (lf 120956345647126) (lf 974931) (lf 974931))) (node (node (lf 99517413499043) (lf 139650460065850) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 9150620990736868098106) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 1022424878693253158) (lf 53332690034775) (lf 53332690034775)) (node (lf 25502253116) (lf 936845484885409824) (lf 25502253116) (lf 25502253116)))))) (node (node (node (node (node (lf 155653) (lf 17114587327) (lf 936849882931986464) (lf 155653)) (node (lf 125906229469349) (lf 1008918475777507404) (lf 125906229469349) (lf 125906229469349)) (node (lf 14161600707) (lf 963882476215369804) (lf 14161600707) (lf 14161600707)) (node (lf 15101321435) (lf 1130522264866586662) (lf 15101321435) (lf 15101321435))) (node (node (lf 1646745) (lf 3309861) (lf 7674701309857208188966) (lf 1646745)) (node (lf 33538124849165) (lf 1035953265466703877) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679563) (lf 8486529212276024311894) (lf 1679563) (lf 1679563)) (node (lf 131407277777063) (lf 1022439174492110918) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3422773267) (lf 3424599) (lf 8191327250706466537534) (lf 3422773267)) (node (lf 16174686377) (lf 1144034163662995500) (lf 16174686377) (lf 16174686377)) (node (lf 12396644407632368042000) (lf 1130525561656688652) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1859755) (lf 936826793187606542) (lf 1859755) (lf 1859755))) (node (node (lf 14698111123) (lf 17046757381) (lf 14698111123) (lf 14698111123)) (node (lf 16711622837) (lf 8855355988668131672116) (lf 16711622837) (lf 16711622837)) (node (lf 118211661586583) (lf 1130517866014703642) (lf 118211661586583) (lf 118211661586583)) (node (lf 1666396739890462770) (lf 6936723451720333836310) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 1597575) (lf 3514795) (lf 1044942872669356064) (lf 1597575)) (node (lf 8486285992611741450374) (lf 125353251864660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840344261) (lf 1144037464345411660) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690018337) (lf 1022424879901212728) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1155085) (lf 3260721) (lf 990906279042613296) (lf 1155085)) (node (lf 130303739076749) (lf 1117019160351539302) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124497688531386380) (lf 1144039664308224090) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129454243881) (lf 122060555444318) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 83418980840614172431630340) (lf 3342687) (lf 8560289168072744091736) (lf 83418980840614172431630340)) (node (lf 33538661834789) (lf 8412526041208705155118) (lf 33538661834789) (lf 33538661834789)) (node (lf 8855446076609772716176) (lf 124809334865934) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177933) (lf 7305793436785970806798) (lf 16175177933) (lf 16175177933))) (node (node (lf 990895282450497676) (lf 139649519812613) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105015911276699) (lf 8265123228703135580212) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287348761) (lf 103360737280032) (lf 53332287348761) (lf 53332287348761)) (node (lf 9224480056518695862450) (lf 7674692293861860409366) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1105927) (lf 3211535) (lf 990888686051000356) (lf 1105927)) (node (lf 11879653543) (lf 1035945568885194757) (lf 11879653543) (lf 11879653543)) (node (lf 14430036163) (lf 1117010363385823316) (lf 14430036163) (lf 14430036163)) (node (lf 1859683) (lf 936852083230507068) (lf 1859683) (lf 1859683))) (node (node (lf 1215997189164187654) (lf 3473723) (lf 990899682509619256) (lf 1215997189164187654)) (node (lf 91277957943849737030778894) (lf 1144009974406823980) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898132676) (lf 1144050659827318880) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835915945) (lf 120955674558476) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3825410071) (lf 3228009) (lf 3825410071) (lf 3825410071)) (node (lf 101716973625493) (lf 1116988373153251374) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369477) (lf 124809334915092) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040911023) (lf 846758097832902676) (lf 16040911023) (lf 16040911023))) (node (node (lf 122058542596238) (lf 139649654759470) (lf 122058542596238) (lf 122058542596238)) (node (lf 12685107381) (lf 1144046258827952180) (lf 12685107381) (lf 12685107381)) (node (lf 136903762043033) (lf 138003205521440) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114783959) (lf 8560289131788860375062) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 598033) (lf 3162395) (lf 999920074561929252) (lf 598033)) (node (lf 11745468587) (lf 1080983766396960858) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 1080990361923141716) (lf 13490512069) (lf 13490512069)) (node (lf 130307766132933) (lf 1022435875420307518) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3288604689) (lf 3260743) (lf 7969930291925018607676) (lf 3288604689)) (node (lf 1450033) (lf 1144026467081486380) (lf 1450033) (lf 1450033)) (node (lf 13624729743) (lf 137998104789004) (lf 13624729743) (lf 13624729743)) (node (lf 909411) (lf 7969930265536739541004) (lf 909411) (lf 909411))) (node (node (lf 50031738707987) (lf 3252619) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228177943) (lf 8855473078959908634670) (lf 4228177943) (lf 4228177943)) (node (lf 65427317907527) (lf 1130517865746268182) (lf 65427317907527) (lf 65427317907527)) (node (lf 132507057856721) (lf 990896381558767636) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013887651) (lf 139650056749061) (lf 12013887651) (lf 12013887651)) (node (lf 17114325179) (lf 8855419042361449857082) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675210) (lf 1022431475628900388) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712114361) (lf 1044956070164627482) (lf 16712114361) (lf 16712114361))))) (node (node (node (node (lf 548871) (lf 2089185) (lf 855787287454646304) (lf 548871)) (node (lf 8412526037914533249156) (lf 1080976068271767559) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042021443) (lf 1117004865827668044) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967070935) (lf 1044959919260631078) (lf 14967070935) (lf 14967070935))) (node (node (lf 1006739467) (lf 3309863) (lf 8560145025396877279270) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 1080989262411497479) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663171) (lf 9150621006130030886998) (lf 1663171) (lf 1663171)) (node (lf 135805189808295) (lf 120960238510160) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161191059) (lf 3277145) (lf 7969930296323065118788) (lf 14161191059)) (node (lf 434227) (lf 9150593961442522431532) (lf 434227) (lf 434227)) (node (lf 14027432137) (lf 78071969611790) (lf 14027432137) (lf 14027432137)) (node (lf 9224444023323630321834) (lf 990882087504740366) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12684845205) (lf 837764097616855084) (lf 12684845205) (lf 12684845205)) (node (lf 16711622809) (lf 981883680853753908) (lf 16711622809) (lf 16711622809)) (node (lf 135804116066455) (lf 1130525562596212762) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007251) (lf 6789194535126662774806) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1335443) (lf 3211529) (lf 120960238354464) (lf 1335443)) (node (lf 1384489) (lf 131950321729620) (lf 1384489) (lf 1384489)) (node (lf 1026932878448541828) (lf 1144039663368699980) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1585320401457315872) (lf 120958627897400) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 9887797121270329483268) (lf 3424565) (lf 8560262124484747264048) (lf 9887797121270329483268)) (node (lf 8707709976289488486540) (lf 139653412872294) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 9150666044325327929434) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500738633) (lf 1044959923018727518) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12147957909) (lf 3490145) (lf 12147957909) (lf 12147957909)) (node (lf 33538930286613) (lf 1144013273075974190) (lf 33538930286613) (lf 33538930286613)) (node (lf 5704933443) (lf 137998641659924) (lf 5704933443) (lf 5704933443)) (node (lf 15906480301) (lf 8560181040999756775438) (lf 15906480301) (lf 15906480301))) (node (node (lf 14966546583) (lf 810743599364210734) (lf 14966546583) (lf 14966546583)) (node (lf 9224227824150619963546) (lf 8486511179185817124916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526426865737) (lf 124807320944672) (lf 66526426865737) (lf 66526426865737)) (node (lf 136355885383860) (lf 8560136009401529499670) (lf 136355885383860) (lf 136355885383860)))) (node (node (node (lf 581639) (lf 3326223) (lf 7674674287159932289060) (lf 581639)) (node (lf 12416524453) (lf 1080981567373705302) (lf 12416524453) (lf 12416524453)) (node (lf 8486466154191170060422) (lf 1080983764853276756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811043) (lf 1022435875286089788) (lf 811043) (lf 811043))) (node (node (lf 11745222795) (lf 3309885) (lf 8191291218610912624696) (lf 11745222795)) (node (lf 97318524477583) (lf 8855247897879028072492) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 1144050660095754340) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835899593) (lf 8191102043237306908684) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5972893717) (lf 3359083) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424759972) (lf 9150548926545760272430) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531272257522515988) (lf 124804636344342) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1974385) (lf 990882087907393556) (lf 1974385) (lf 1974385))) (node (node (lf 158336117121048) (lf 98964972666932) (lf 158336117121048) (lf 158336117121048)) (node (lf 1548461) (lf 1144026468021010490) (lf 1548461) (lf 1548461)) (node (lf 1117012018962432152) (lf 124809468690464) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 66527500640313) (lf 6936723453919357091866) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1187975) (lf 3211553) (lf 7969786164642314584102) (lf 1187975)) (node (lf 11745452195) (lf 139652607565914) (lf 11745452195) (lf 11745452195)) (node (lf 14027399365) (lf 139654083772500) (lf 14027399365) (lf 14027399365)) (node (lf 128108474179749) (lf 1022425980218163268) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11879456911) (lf 3457357) (lf 990910677894496316) (lf 11879456911)) (node (lf 91882494582086001678942224) (lf 1026915279752036396) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16040648847) (lf 1022418279878557708) (lf 16040648847) (lf 16040648847)) (node (lf 614443) (lf 1044956069225103372) (lf 614443) (lf 614443))) (node (node (lf 1270064576834265106) (lf 3449251) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 11437512781245633052694) (lf 1144046258425298990) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 103367511405016791359471638) (lf 1022439171270885398) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507057660081) (lf 6936669408524805292054) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 55528894275619) (lf 102263507550266) (lf 55528894275619) (lf 55528894275619)) (node (lf 1564849) (lf 8855446063959214129210) (lf 1564849) (lf 1564849)) (node (lf 9224371956382669815962) (lf 1044959919126413348) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16711884985) (lf 120957285204000) (lf 16711884985) (lf 16711884985))))) (node (node (node (node (lf 286739) (lf 1974497) (lf 999902477677985824) (lf 286739)) (node (lf 3154452519) (lf 139651667558407) (lf 3154452519) (lf 3154452519)) (node (lf 55531042086981) (lf 8486466156383682871372) (lf 55531042086981) (lf 55531042086981)) (node (lf 1827035) (lf 1022424879364341808) (lf 1827035) (lf 1827035))) (node (node (lf 1812062219) (lf 3522861) (lf 999920074696146982) (lf 1812062219)) (node (lf 95119232770189) (lf 139653278367749) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504331) (lf 1144050659156230230) (lf 14698504331) (lf 14698504331)) (node (lf 9076843046387410583718) (lf 1130525566220091472) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 12013756563) (lf 3391835) (lf 999920076709412932) (lf 12013756563)) (node (lf 12550840499) (lf 9150611975841031946284) (lf 12550840499) (lf 12550840499)) (node (lf 15101206729) (lf 1022413881966198798) (lf 15101206729) (lf 15101206729)) (node (lf 7584194637) (lf 990888684574605326) (lf 7584194637) (lf 7584194637))) (node (node (lf 14832607387) (lf 1026915281966759980) (lf 14832607387) (lf 14832607387)) (node (lf 33539064422427) (lf 1116991671688134708) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076770979996205891734) (lf 124805710135328) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023635) (lf 6936804516513626652694) (lf 2023635) (lf 2023635)))) (node (node (node (lf 106501) (lf 3326217) (lf 127558113624096) (lf 106501)) (node (lf 7046766631) (lf 17046741076) (lf 7046766631) (lf 7046766631)) (node (lf 12027736542807803314182) (lf 9150666036628746534988) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15101321437) (lf 1130525564609478712) (lf 15101321437) (lf 15101321437))) (node (node (lf 11611021453) (lf 3424567) (lf 7969840217733447778360) (lf 11611021453)) (node (lf 34637904994347) (lf 139654083772423) (lf 34637904994347) (lf 34637904994347)) (node (lf 130306155323589) (lf 8855464099248444571744) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807456308923179341512744) (lf 7674485122781442850828) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10256777027746147745798) (lf 3424613) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11363464596172608782356) (lf 9150422825756193669166) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 6107586627) (lf 1022418280415428628) (lf 6107586627) (lf 6107586627)) (node (lf 7584210991) (lf 1044956069359321102) (lf 7584210991) (lf 7584210991))) (node (node (lf 12819030159) (lf 963865983540641799) (lf 12819030159) (lf 12819030159)) (node (lf 33539064504365) (lf 8486529193584326639668) (lf 33539064504365) (lf 33539064504365)) (node (lf 103972048137830297584173128) (lf 138001863180320) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 991351) (lf 990899680227917846) (lf 991351) (lf 991351)))) (node (node (node (lf 1630343) (lf 3277077) (lf 7674692301558441803812) (lf 1630343)) (node (lf 15637881001) (lf 139652339114070) (lf 15637881001) (lf 15637881001)) (node (lf 5973286983) (lf 1035951066443415636) (lf 5973286983) (lf 5973286983)) (node (lf 1859747) (lf 999902478013808700) (lf 1859747) (lf 1859747))) (node (node (lf 1187857) (lf 3359043) (lf 999920075904106552) (lf 1187857)) (node (lf 96218744414351) (lf 837764094328520748) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027415695) (lf 1144050660901060720) (lf 14027415695) (lf 14027415695)) (node (lf 8855486620552901755048) (lf 990893082486964236) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10268893333) (lf 3375473) (lf 10268893333) (lf 10268893333)) (node (lf 9002857885867424645268) (lf 8486511175887282241582) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775721043) (lf 1022413882503069718) (lf 52232775721043) (lf 52232775721043)) (node (lf 13577312605488510992464) (lf 7674674278363839266836) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2617548835) (lf 1008905281503756340) (lf 2617548835) (lf 2617548835)) (node (lf 174826577149998) (lf 139650459664442) (lf 174826577149998) (lf 174826577149998)) (node (lf 52232909905947) (lf 1022408385884373028) (lf 52232909905947) (lf 52232909905947)) (node (lf 13872496543862660726840) (lf 7969840201240773361690) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1187973) (lf 3326241) (lf 6936804525309719674918) (lf 1187973)) (node (lf 12550758539) (lf 1080987064797626464) (lf 12550758539) (lf 12550758539)) (node (lf 15638077641) (lf 8486484176279750525014) (lf 15638077641) (lf 15638077641)) (node (lf 8707908163813707907236) (lf 138003474841668) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14027202705) (lf 3260753) (lf 7674728344649111994430) (lf 14027202705)) (node (lf 11879702701) (lf 8265105209906579554348) (lf 11879702701) (lf 11879702701)) (node (lf 1071971074081079438) (lf 1022424876948422668) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2056429) (lf 6936651389728249266190) (lf 2056429) (lf 2056429))) (node (node (lf 1532059) (lf 3391869) (lf 1532059) (lf 1532059)) (node (lf 3825639449) (lf 8264979113515059462196) (lf 3825639449) (lf 3825639449)) (node (lf 122610110881991) (lf 137999044313114) (lf 122610110881991) (lf 122610110881991)) (node (lf 16174948529) (lf 828744798566613014) (lf 16174948529) (lf 16174948529))) (node (node (lf 88253503491431971867082756) (lf 1080966174076698682) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1515697) (lf 9150611983537613340730) (lf 1515697) (lf 1515697)) (node (lf 15101305037) (lf 846767996055027750) (lf 15101305037) (lf 15101305037)) (node (lf 2056411) (lf 855775192826560544) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 120959030247456) (lf 1335429)) (node (lf 96218610196643) (lf 123151745449989) (lf 96218610196643) (lf 96218610196643)) (node (lf 97926681115943860034904068) (lf 1144034165810479180) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 17114587351) (lf 124809335144496) (lf 17114587351) (lf 17114587351))) (node (node (lf 13624254603) (lf 3522863) (lf 990895283926171696) (lf 13624254603)) (node (lf 103915728511117) (lf 1080990361923141637) (lf 103915728511117) (lf 103915728511117)) (node (lf 42336231399437) (lf 9150593986731289870426) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500755045) (lf 138003475005528) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46732801122323) (lf 3539291) (lf 999920077514719312) (lf 46732801122323)) (node (lf 12550824083) (lf 1144040760732860460) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 1022424877082640398) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315693613) (lf 7674692289463813898254) (lf 7315693613) (lf 7315693613))) (node (node (lf 103364428988556) (lf 1035922479140667399) (lf 103364428988556) (lf 103364428988556)) (node (lf 11584834534455803985946) (lf 8486466143189543338036) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332287348821) (lf 138000520839200) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056371) (lf 8191183113528157863958) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1155205) (lf 3260685) (lf 6789194542823244169252) (lf 1155205)) (node (lf 3825606697) (lf 981902372551442439) (lf 3825606697) (lf 3825606697)) (node (lf 13490512067) (lf 1008923970718318676) (lf 13490512067) (lf 13490512067)) (node (lf 15101305049) (lf 882808887701962812) (lf 15101305049) (lf 15101305049))) (node (node (lf 1171471) (lf 3309881) (lf 7674701319752812838968) (lf 1171471)) (node (lf 61027123601455) (lf 139654620708871) (lf 61027123601455) (lf 61027123601455)) (node (lf 130306960629957) (lf 9150621011627589025888) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835916005) (lf 990874390789013516) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 963853893275631750) (lf 3408231) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716973740181) (lf 981880382318870574) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 1022424877485293588) (lf 14430134419) (lf 14430134419)) (node (lf 1974511) (lf 7969669061156398088212) (lf 1974511) (lf 1974511))) (node (node (lf 104463940632718) (lf 1035923580733145134) (lf 104463940632718) (lf 104463940632718)) (node (lf 1423171021246464044) (lf 8855473082258443518004) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 103972048137830297584074776) (lf 124808529051680) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114800375) (lf 990906277297782806) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 335879) (lf 3211543) (lf 7674701308757696561188) (lf 335879)) (node (lf 3959791659) (lf 1008926172358901850) (lf 3959791659) (lf 3959791659)) (node (lf 7047028805) (lf 1035953265466703956) (lf 7047028805) (lf 7047028805)) (node (lf 57731139018789) (lf 1044959920737026108) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5435957263) (lf 3342661) (lf 990896384243122236) (lf 5435957263)) (node (lf 8781442908838841073806) (lf 8855274919476792344620) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040845521) (lf 1022399588180606988) (lf 16040845521) (lf 16040845521)) (node (lf 909421) (lf 7674701295563557027852) (lf 909421) (lf 909421))) (node (node (lf 14563877013) (lf 3359091) (lf 14563877013) (lf 14563877013)) (node (lf 4228325415) (lf 8486529190285791756334) (lf 4228325415) (lf 4228325415)) (node (lf 52232775720983) (lf 1130506870629826582) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312604388730732592) (lf 7674692292762348781588) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11476967587) (lf 1035926879402246196) (lf 11476967587) (lf 11476967587)) (node (lf 1564847) (lf 9150548933142830039098) (lf 1564847) (lf 1564847)) (node (lf 1558297154224275482) (lf 1022420480512458788) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 16712130745) (lf 990906277566218266) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1253521) (lf 3178789) (lf 8560118003799113007142) (lf 1253521)) (node (lf 24741897609229) (lf 139653009899525) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107537483) (lf 8486511197877514797142) (lf 6107537483) (lf 6107537483)) (node (lf 57731273252903) (lf 1022435875957178438) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812111379) (lf 3424597) (lf 990906279982137406) (lf 1812111379)) (node (lf 16174686383) (lf 9150548925446248644652) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 972854491970469900) (lf 1712209) (lf 1712209)) (node (lf 2056431) (lf 8191029986742780477454) (lf 2056431) (lf 2056431))) (node (node (lf 12550627467) (lf 3506557) (lf 12550627467) (lf 12550627467)) (node (lf 66524279119913) (lf 1144016572013559860) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311441649815) (lf 846761398985261082) (lf 119311441649815) (lf 119311441649815)) (node (lf 974899) (lf 999881586956828694) (lf 974899) (lf 974899))) (node (node (lf 125905692565667) (lf 139650459451399) (lf 125905692565667) (lf 125905692565667)) (node (lf 97322144410151951708749891) (lf 1144040761672384570) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1576312652513886294) (lf 1022425978204897318) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3113020) (lf 972874282441244704) (lf 3113020) (lf 3113020)))))) (node (node (node (node (node (lf 90119) (lf 9408965512754617893054) (lf 972878680487821344) (lf 90119)) (node (lf 125906229502117) (lf 1026932871938015239) (lf 125906229502117) (lf 125906229502117)) (node (lf 8338874188302428700867) (lf 1008918473160163404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321431) (lf 124809335062566) (lf 15101321431) (lf 15101321431))) (node (node (lf 1646761) (lf 3162407) (lf 7969849215037097885734) (lf 1646761)) (node (lf 90673421238059478307651620) (lf 1035953267547095140) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 8855464093750886432854) (lf 13758980291) (lf 13758980291)) (node (lf 135805324288199) (lf 1044959921408114758) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10134659219) (lf 3178841) (lf 8560262132181328658494) (lf 10134659219)) (node (lf 16174686353) (lf 8412724198492798189612) (lf 16174686353) (lf 16174686353)) (node (lf 12396716465226405969936) (lf 1044959917515800588) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056395) (lf 972855590743441422) (lf 2056395) (lf 2056395))) (node (node (lf 14698111115) (lf 783720902088310828) (lf 14698111115) (lf 14698111115)) (node (lf 136901614280873) (lf 9150503893848021368884) (lf 136901614280873) (lf 136901614280873)) (node (lf 135804653068487) (lf 972862188551864346) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023669) (lf 7674593214670058078230) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1204363) (lf 3547567) (lf 120959567183904) (lf 1204363)) (node (lf 1035920284480454790) (lf 126450682986501) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 918844288368394372) (lf 8486529206778466173004) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332689952801) (lf 1022431476971077688) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 9887652990688889487364) (lf 3309873) (lf 8191291214212866113584) (lf 9887652990688889487364)) (node (lf 6936768500368374268044) (lf 139653412601861) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124496039062568972) (lf 8855473103149164445786) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 66527500755017) (lf 124809469722718) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10182981059645284720644) (lf 3375457) (lf 1044957174105440350) (lf 10182981059645284720644)) (node (lf 33538661834773) (lf 8486313017503677579310) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728595) (lf 1022439170734014478) (lf 1728595) (lf 1728595)) (node (lf 16175177901) (lf 990899679691046926) (lf 16175177901) (lf 16175177901))) (node (node (lf 120958896734348) (lf 139649520541740) (lf 120958896734348) (lf 120958896734348)) (node (lf 102816351084699) (lf 8855419039062914973748) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426882073) (lf 124807186710560) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712114405) (lf 7969840199041750106134) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 122887) (lf 3244303) (lf 8560081973902582349860) (lf 122887)) (node (lf 12416524455) (lf 1035945570965700694) (lf 12416524455) (lf 12416524455)) (node (lf 15503777987) (lf 139652338729044) (lf 15503777987) (lf 15503777987)) (node (lf 827491) (lf 1022431477239513148) (lf 827491) (lf 827491))) (node (node (lf 96216999387275) (lf 3506491) (lf 8560172056890246201400) (lf 96216999387275)) (node (lf 97318524510375) (lf 810742496564248620) (lf 97318524510375) (lf 97318524510375)) (node (lf 8117504253868195217548) (lf 1144040764490956900) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803301) (lf 7674584201973245181964) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5972893719) (lf 3260777) (lf 5972893719) (lf 5972893719)) (node (lf 134702591025301) (lf 139649654358062) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972369429) (lf 138003474448404) (lf 48933972369429) (lf 48933972369429)) (node (lf 2089199) (lf 7010501419716539875348) (lf 2089199) (lf 2089199))) (node (node (lf 999903581216882830) (lf 139649654046727) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 12685107373) (lf 1144050656874528820) (lf 12685107373) (lf 12685107373)) (node (lf 1117015867454570696) (lf 14764761120) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16577781975) (lf 846761396367786010) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 598041) (lf 3195163) (lf 1044956070835716132) (lf 598041)) (node (lf 11611234467) (lf 1117012563281772634) (lf 11611234467) (lf 11611234467)) (node (lf 14027399367) (lf 1117019159478976596) (lf 14027399367) (lf 14027399367)) (node (lf 130307766132901) (lf 1130522266477199422) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5436088337) (lf 3293511) (lf 990906279847919676) (lf 5436088337)) (node (lf 62125695688749) (lf 963864884029325356) (lf 62125695688749) (lf 62125695688749)) (node (lf 14966939791) (lf 1022407284762116108) (lf 14966939791) (lf 14966939791)) (node (lf 909387) (lf 990906276626694156) (lf 909387) (lf 909387))) (node (node (lf 50031738707979) (lf 3375481) (lf 50031738707979) (lf 50031738707979)) (node (lf 7986470951) (lf 9150620984139798331438) (lf 7986470951) (lf 7986470951)) (node (lf 52232641372183) (lf 1022435872735952918) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507057856689) (lf 990910675210141716) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8338730055520019054755) (lf 139650057412660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564861) (lf 9150566947541339553850) (lf 1564861) (lf 1564861)) (node (lf 9224371956933029675162) (lf 1022435873675477028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238745) (lf 792723697592205344) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 155659) (lf 16712081633) (lf 936852081955274784) (lf 155659)) (node (lf 8412526040113556504708) (lf 1080976069815566412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 139651667624012) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202699612375) (lf 1022418282294476848) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1812045835) (lf 3375405) (lf 990906278371524646) (lf 1812045835)) (node (lf 97318390292645) (lf 1080989263955099748) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794251) (lf 1144040763551432790) (lf 1794251) (lf 1794251)) (node (lf 9076870068535266394310) (lf 124809335406672) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403111059) (lf 3293529) (lf 8560226106682844512324) (lf 10403111059)) (node (lf 3959857203) (lf 1144037462197927980) (lf 3959857203) (lf 3959857203)) (node (lf 15101206733) (lf 124804099473422) (lf 15101206733) (lf 15101206733)) (node (lf 1941613) (lf 990883187016384526) (lf 1941613) (lf 1941613))) (node (node (lf 14832328853) (lf 837764092583575559) (lf 14832328853) (lf 14832328853)) (node (lf 1116994424494424216) (lf 1008905279020630068) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076798002144061571270) (lf 1044959918455324698) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007219) (lf 6936768487716607623190) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1597587) (lf 3227913) (lf 120960775290912) (lf 1597587)) (node (lf 2751782949) (lf 131948912214023) (lf 2751782949) (lf 2751782949)) (node (lf 1026932878649892996) (lf 8855473095452583051340) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1585320401457250336) (lf 124809335210040) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 11610988683) (lf 3473717) (lf 999920075367235632) (lf 11610988683)) (node (lf 8707709974640019669132) (lf 1117024657909678192) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793849541) (lf 1144046261378089050) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500738601) (lf 1130531064717836382) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 810731505810817156) (lf 3514795) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638464533) (lf 7896044228741662457902) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704933395) (lf 1022407285298987028) (lf 5704933395) (lf 5704933395)) (node (lf 1080994217999302828) (lf 990906276760911886) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12819062927) (lf 837765197128482862) (lf 12819062927) (lf 12819062927)) (node (lf 9224218816401005428890) (lf 8855446060660679245876) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526426865689) (lf 138001460477984) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023543) (lf 7674701301061115166742) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1171591) (lf 3178773) (lf 990893084097576996) (lf 1171591)) (node (lf 15637749925) (lf 1117010364258517078) (lf 15637749925) (lf 15637749925)) (node (lf 1646665) (lf 1117012562409111636) (lf 1646665) (lf 1646665)) (node (lf 1876195) (lf 1130522266342981692) (lf 1876195) (lf 1876195))) (node (node (lf 1171595) (lf 3162431) (lf 8560226100085774745656) (lf 1171595)) (node (lf 131403519221927) (lf 9150395803058917769260) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898083468) (lf 9150666050922397696102) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835899561) (lf 7674638245168773726220) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3825475609) (lf 3391851) (lf 3825475609) (lf 3825475609)) (node (lf 9002857885867424759956) (lf 1144031964773924910) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1531270608053633044) (lf 137998775877654) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 62129856913489) (lf 7969786154746709934100) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 158336117121040) (lf 98961684070407) (lf 158336117121040) (lf 158336117121040)) (node (lf 12685058221) (lf 963872580610719802) (lf 12685058221) (lf 12685058221)) (node (lf 9150593986187843141784) (lf 138003608223776) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1693419988264484952) (lf 6936768489915630878746) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 1253511) (lf 3244321) (lf 990888686185218086) (lf 1253511)) (node (lf 12550791339) (lf 1035951066443415557) (lf 12550791339) (lf 12550791339)) (node (lf 14564270277) (lf 139654620708948) (lf 14564270277) (lf 14564270277)) (node (lf 130307497435301) (lf 1022431477776384068) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14026940559) (lf 3490125) (lf 8191327249606954909756) (lf 14026940559)) (node (lf 11216124826914795126800) (lf 1116987273641623596) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040845455) (lf 846753702403866636) (lf 16040845455) (lf 16040845455)) (node (lf 13355938164704931299370) (lf 990873291411587086) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1270064576834265098) (lf 3187075) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 11437512784544167936022) (lf 1144050656471875630) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 122610110882003) (lf 1130525562327777302) (lf 122610110882003) (lf 122610110882003)) (node (lf 16175145169) (lf 990876590483390486) (lf 16175145169) (lf 16175145169))) (node (node (lf 29140078370853) (lf 1026922978548154426) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685090993) (lf 9150593969139103825978) (lf 12685090993) (lf 12685090993)) (node (lf 123709890977997) (lf 1022413883576811558) (lf 123709890977997) (lf 123709890977997)) (node (lf 136904835801273) (lf 999889283538255904) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139654621692128) (lf 1044938474622779424) (lf 77978150488493595035746308)) (node (lf 6912548903) (lf 139651668041804) (lf 6912548903) (lf 6912548903)) (node (lf 97926090784102505085681668) (lf 8855401037858544992332) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587355) (lf 1022431476434206768) (lf 17114587355) (lf 17114587355))) (node (node (lf 9597722763) (lf 3359023) (lf 8560118009296671146032) (lf 9597722763)) (node (lf 103915728511141) (lf 139653278638180) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 8412724223781565628506) (lf 1679437) (lf 1679437)) (node (lf 9076870067985174806694) (lf 1044959922079203408) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161240211) (lf 3440987) (lf 999920076843630662) (lf 14161240211)) (node (lf 12148170915) (lf 1144039661221216300) (lf 12148170915) (lf 12148170915)) (node (lf 16174948553) (lf 1022418280012775438) (lf 16174948553) (lf 16174948553)) (node (lf 7584194605) (lf 7305739393590442262542) (lf 7584194605) (lf 7584194605))) (node (node (lf 14832279693) (lf 1026915279751708679) (lf 14832279693) (lf 14832279693)) (node (lf 34638576050203) (lf 139650057011252) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061472918) (lf 137999849668640) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023603) (lf 7674674279463350894614) (lf 2023603) (lf 2023603)))) (node (node (node (lf 172037) (lf 3178765) (lf 7969741127546529169444) (lf 172037)) (node (lf 3288670245) (lf 17046339591) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821732469624815622) (lf 1144046260438564940) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179345) (lf 1044959920468590648) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13758505101) (lf 3473719) (lf 990895284463042616) (lf 13758505101)) (node (lf 34637904994343) (lf 139654083960944) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724033677) (lf 9150612004428334268512) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751456828358694338600) (lf 990869992742436876) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10268893331) (lf 3457381) (lf 10268893331) (lf 10268893331)) (node (lf 11363464594523139899412) (lf 1144016571610906670) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6107586579) (lf 846758100450377748) (lf 6107586579) (lf 6107586579)) (node (lf 7449927727) (lf 675621310113693716) (lf 7449927727) (lf 7449927727))) (node (node (lf 14966513807) (lf 981880385204600878) (lf 14966513807) (lf 14966513807)) (node (lf 4094124085) (lf 8855464075059188760628) (lf 4094124085) (lf 4094124085)) (node (lf 103971162662587912732344344) (lf 108858295500832) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986798679) (lf 8191237156723686408214) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 57349) (lf 3293461) (lf 7969840206738331500580) (lf 57349)) (node (lf 8560118009301034123428) (lf 139652338728967) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047028807) (lf 1080987063388209236) (lf 7047028807) (lf 7047028807)) (node (lf 1876069) (lf 1022439173821022268) (lf 1876069) (lf 1876069))) (node (node (lf 1140973581) (lf 3178821) (lf 1044956072177893432) (lf 1140973581)) (node (lf 105015105872015) (lf 8043618180232095678508) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966988999) (lf 138001326563388) (lf 14966988999) (lf 14966988999)) (node (lf 9150634525732254580904) (lf 7674692288364302270476) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12416393367) (lf 3408241) (lf 12416393367) (lf 12416393367)) (node (lf 4228325427) (lf 8855446057362144362542) (lf 4228325427) (lf 4228325427)) (node (lf 48934106587207) (lf 1022418280549646358) (lf 48934106587207) (lf 48934106587207)) (node (lf 13577312605488510992432) (lf 990893083023835156) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2885984291) (lf 1026919680147488820) (lf 2885984291) (lf 2885984291)) (node (lf 12819325103) (lf 8265105217603160948794) (lf 12819325103) (lf 12819325103)) (node (lf 52232909840411) (lf 1022413883442593828) (lf 52232909840411) (lf 52232909840411)) (node (lf 1693419987324829752) (lf 990895282449776666) (lf 1693419987324829752) (lf 1693419987324829752)))) (node (node (node (lf 1253509) (lf 3359011) (lf 7674674288259443916838) (lf 1253509)) (node (lf 6862972516324592599178) (lf 1080987064931844192) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638143177) (lf 8855419057754612645974) (lf 15638143177) (lf 15638143177)) (node (lf 9003056068993060733092) (lf 1022439174357893188) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 936845489248256140) (lf 3342673) (lf 990899682912272446) (lf 936845489248256140)) (node (lf 132503030849709) (lf 8412679162496524402732) (lf 132503030849709) (lf 132503030849709)) (node (lf 1071978771065159822) (lf 1022425976460066828) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1941707) (lf 7305586271203111387150) (lf 1941707) (lf 1941707))) (node (node (lf 1794203) (lf 3416479) (lf 1794203) (lf 1794203)) (node (lf 8120639541) (lf 8412553066105004310580) (lf 8120639541) (lf 8120639541)) (node (lf 135804653084887) (lf 1022408385213284378) (lf 135804653084887) (lf 135804653084887)) (node (lf 8892402629997261095088) (lf 846759197344530454) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88255274378863047984037892) (lf 1116994971095728186) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 104466222612656) (lf 1144039662160740410) (lf 104466222612656) (lf 104466222612656)) (node (lf 123160135155916) (lf 1022420480646676518) (lf 123160135155916) (lf 123160135155916)) (node (lf 2056379) (lf 120957419438112) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1597573) (lf 3260675) (lf 999903577189629984) (lf 1597573)) (node (lf 127004935774371) (lf 123154228576340) (lf 127004935774371) (lf 127004935774371)) (node (lf 112713432342723) (lf 8486511192379956658252) (lf 112713432342723) (lf 112713432342723)) (node (lf 2089183) (lf 1044959919931719728) (lf 2089183) (lf 2089183))) (node (node (lf 10403045515) (lf 3178801) (lf 8560136023695180660784) (lf 10403045515)) (node (lf 130304812916909) (lf 1080990363332509798) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 1144037465284935770) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731273498697) (lf 1022439175700070488) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 46732801155093) (lf 3162463) (lf 1044956073788506192) (lf 46732801155093)) (node (lf 837768498751226002) (lf 9150666019036560490540) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 132505178579145) (lf 1022425976594284558) (lf 132505178579145) (lf 132505178579145)) (node (lf 893005) (lf 990895281644470286) (lf 893005) (lf 893005))) (node (node (lf 120956615032972) (lf 1080958476085460999) (lf 120956615032972) (lf 120956615032972)) (node (lf 11584825526706189451290) (lf 8855401024664405458996) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66526426882133) (lf 101161713991712) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859795) (lf 8560117995003019984918) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1220741) (lf 3293453) (lf 6936768495413189017636) (lf 1220741)) (node (lf 7046832169) (lf 1008923973335646294) (lf 7046832169) (lf 7046832169)) (node (lf 14430052551) (lf 1026938369496236116) (lf 14430052551) (lf 14430052551)) (node (lf 15101305041) (lf 1022424880169648188) (lf 15101305041) (lf 15101305041))) (node (node (lf 1215980696489771014) (lf 3359035) (lf 7969849224932702535736) (lf 1215980696489771014)) (node (lf 34637770711055) (lf 139654620831864) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793800333) (lf 1144040764222521440) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803303) (lf 8191029985643268849676) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1253401) (lf 3424615) (lf 1253401) (lf 1253401)) (node (lf 103915996995733) (lf 1008901980485746734) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698569923) (lf 1022431474555158548) (lf 14698569923) (lf 14698569923)) (node (lf 16175194287) (lf 8191029990041315360788) (lf 16175194287) (lf 16175194287))) (node (node (lf 122056126677134) (lf 1080959577006932014) (lf 122056126677134) (lf 122056126677134)) (node (lf 12685107381) (lf 9150620987438333214772) (lf 12685107381) (lf 12685107381)) (node (lf 103972048137830297449857048) (lf 138002668584992) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712130791) (lf 8191291199919214952470) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 598023) (lf 3227927) (lf 990906278237306916) (lf 598023)) (node (lf 3959808043) (lf 1035947767908483077) (lf 3959808043) (lf 3959808043)) (node (lf 5973352521) (lf 1080989262411497556) (lf 5973352521) (lf 5973352521)) (node (lf 13134568226422340206660) (lf 1022424880303865918) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 2214731789) (lf 3162439) (lf 7674728343549600366652) (lf 2214731789)) (node (lf 8781505959783715651726) (lf 9150422824656682041388) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14966988943) (lf 1022401787203895308) (lf 14966988943) (lf 14966988943)) (node (lf 893027) (lf 7969849200743446724620) (lf 893027) (lf 893027))) (node (node (lf 14564139161) (lf 3391859) (lf 14564139161) (lf 14564139161)) (node (lf 4228325399) (lf 8855464071760653877294) (lf 4228325399) (lf 4228325399)) (node (lf 65426915254343) (lf 1022424877619511318) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192074449) (lf 7969840197942238478356) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013838499) (lf 1080962875541815348) (lf 12013838499) (lf 12013838499)) (node (lf 17114325167) (lf 1144031965579231290) (lf 17114325167) (lf 17114325167)) (node (lf 1558297154224209946) (lf 1022421580024102948) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 136905775456473) (lf 990910675612794906) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1384593) (lf 3195173) (lf 7010609516003201613862) (lf 1384593)) (node (lf 33538393350181) (lf 139653010202720) (lf 33538393350181) (lf 33538393350181)) (node (lf 5167996939) (lf 8855446079352376918102) (lf 5167996939) (lf 5167996939)) (node (lf 108203214782563847118798918) (lf 1130522267014070342) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3422724115) (lf 3473749) (lf 8191291221909447508030) (lf 3422724115)) (node (lf 11879686313) (lf 1144031964639707180) (lf 11879686313) (lf 11879686313)) (node (lf 62128917192781) (lf 1022435872064864268) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958091) (lf 990876589946519566) (lf 1958091) (lf 1958091))) (node (node (lf 14698111115) (lf 3539325) (lf 14698111115) (lf 14698111115)) (node (lf 11511308765289616048152) (lf 7896125296833490157620) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804250415255) (lf 1022420479841370138) (lf 135804250415255) (lf 135804250415255)) (node (lf 811091) (lf 6936714444521079078934) (lf 811091) (lf 811091))) (node (node (lf 125906229436579) (lf 139650460082234) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 9150666026733141884986) (lf 13356277955) (lf 13356277955)) (node (lf 192420978090070) (lf 1022431475763118118) (lf 192420978090070) (lf 192420978090070)) (node (lf 25502253116) (lf 120958090608672) (lf 25502253116) (lf 25502253116)))))) (node (node (node (node (node (lf 155655) (lf 2089209) (lf 120958627545120) (lf 155655)) (node (lf 6641602578041397330052) (lf 1035940071326973957) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 1026932871938080844) (lf 1613893) (lf 1613893)) (node (lf 15101321431) (lf 138003474595878) (lf 15101321431) (lf 15101321431))) (node (node (lf 7379454317793767374980) (lf 3227943) (lf 990896382766727206) (lf 7379454317793767374980)) (node (lf 90673421184014633310388236) (lf 1035953267681312868) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698520779) (lf 1144039664039788630) (lf 14698520779) (lf 14698520779)) (node (lf 135805324288167) (lf 1022435876628267088) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10403094675) (lf 3211609) (lf 999920076306759742) (lf 10403094675)) (node (lf 8855234388183685070992) (lf 8486511174787770613804) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12396716473473078722576) (lf 1022398488803180558) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2056363) (lf 120955808776206) (lf 2056363) (lf 2056363))) (node (node (lf 14698373275) (lf 810742499852582956) (lf 14698373275) (lf 14698373275)) (node (lf 136901614280857) (lf 1144026467618357300) (lf 136901614280857) (lf 136901614280857)) (node (lf 122609976533143) (lf 1022435873004388378) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056437) (lf 990883187553255446) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1335435) (lf 3383707) (lf 999907975236206624) (lf 1335435)) (node (lf 1035923583082487942) (lf 126452763508820) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8412634141899923931268) (lf 8855464088253328293964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332287299617) (lf 1130517868027969592) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9887797105876965343236) (lf 3326257) (lf 990910677089189936) (lf 9887797105876965343236)) (node (lf 8707709976289488486564) (lf 139653412855910) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124497688531337228) (lf 9150621008329054142554) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 66527500754985) (lf 138003609256030) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10268876947) (lf 3408225) (lf 10268876947) (lf 10268876947)) (node (lf 29140480991253) (lf 8855247898978539700270) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 1044959917650018318) (lf 5839167571) (lf 5839167571)) (node (lf 15906676941) (lf 7969885230639977381902) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403111055) (lf 139649519812615) (lf 10403111055) (lf 10403111055)) (node (lf 9224227824150620029098) (lf 9150566944242804670516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526963769429) (lf 138001326243872) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712114357) (lf 990895282181341206) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 188423) (lf 3260687) (lf 6936804524210208047140) (lf 188423)) (node (lf 15637749927) (lf 1035945571099918422) (lf 15637749927) (lf 15637749927)) (node (lf 127008023044291) (lf 1008926169741606996) (lf 127008023044291) (lf 127008023044291)) (node (lf 843875) (lf 1130517868296405052) (lf 843875) (lf 843875))) (node (node (lf 11745239183) (lf 3522875) (lf 7969930289725995352120) (lf 11745239183)) (node (lf 97318524510351) (lf 8043591158634331406380) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707800064226900869260) (lf 9150666049822886068324) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789388489) (lf 7969732107153134878732) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2214797333) (lf 3309929) (lf 2214797333) (lf 2214797333)) (node (lf 103915996881045) (lf 8265105211006091182126) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 1130525562193559572) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718383) (lf 7231862348601457147924) (lf 17114718383) (lf 17114718383))) (node (node (lf 158331889188880) (lf 139649654775854) (lf 158331889188880) (lf 158331889188880)) (node (lf 12685058221) (lf 7896125300132025040954) (lf 12685058221) (lf 12685058221)) (node (lf 1008925627905540248) (lf 15235514400) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2039929) (lf 120956614082586) (lf 2039929) (lf 2039929)))) (node (node (node (lf 598057) (lf 3244315) (lf 6789194543922755797030) (lf 598057)) (node (lf 12550774955) (lf 139652607549530) (lf 12550774955) (lf 12550774955)) (node (lf 14564270279) (lf 139653412601940) (lf 14564270279) (lf 14564270279)) (node (lf 134705812644037) (lf 120959030550590) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 5436219409) (lf 3342663) (lf 8191291220809935880252) (lf 5436219409)) (node (lf 62125695688745) (lf 981879282807242796) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040845511) (lf 1022408384273760268) (lf 16040845511) (lf 16040845511)) (node (lf 811083) (lf 990910674673270796) (lf 811083) (lf 811083))) (node (node (lf 1270046982567772170) (lf 3408249) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 11437512784544570687526) (lf 1144040760867078190) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 103367511432038939215151174) (lf 124809334931478) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175177937) (lf 8191327227616722354196) (lf 16175177937) (lf 16175177937))) (node (node (lf 1351717) (lf 139650056749063) (lf 1351717) (lf 1351717)) (node (lf 12819308721) (lf 1144034164602519610) (lf 12819308721) (lf 12819308721)) (node (lf 9224371956933029609626) (lf 124809335046180) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712016089) (lf 828752495148040224) (lf 16712016089) (lf 16712016089))))) (node (node (node (node (lf 286731) (lf 2040049) (lf 972880879511109664) (lf 286731)) (node (lf 8412526040113757855876) (lf 139651667558405) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55530505183301) (lf 8265105227498765598796) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070935) (lf 846773493613166640) (lf 14967070935) (lf 14967070935))) (node (node (lf 2885787659) (lf 3440941) (lf 990910676418101286) (lf 2885787659)) (node (lf 103915728511147) (lf 1117018060839911524) (lf 103915728511147) (lf 103915728511147)) (node (lf 1663115) (lf 9150666042126304673878) (lf 1663115) (lf 1663115)) (node (lf 9076870068535266394278) (lf 138003474939984) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12013723795) (lf 3342681) (lf 8191327254005001420868) (lf 12013723795)) (node (lf 483379) (lf 8486529189186280128556) (lf 483379) (lf 483379)) (node (lf 16174948557) (lf 1022407284896333838) (lf 16174948557) (lf 16174948557)) (node (lf 7584194661) (lf 7674638246268285353998) (lf 7584194661) (lf 7584194661))) (node (node (lf 12684845197) (lf 918828887084204039) (lf 12684845197) (lf 12684845197)) (node (lf 1531963) (lf 1026919677798547508) (lf 1531963) (lf 1531963)) (node (lf 8191327264458147414166) (lf 124805575901216) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056439) (lf 990888685111476246) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597603) (lf 3260681) (lf 999917870841004064) (lf 1597603)) (node (lf 3288670247) (lf 136348368306260) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 9150621000632472748108) (lf 1630279) (lf 1630279)) (node (lf 1585320401054597152) (lf 138003474743352) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 13758472331) (lf 3522869) (lf 7010609525898806263864) (lf 13758472331)) (node (lf 8707709976289488437388) (lf 1117024658043895920) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849485) (lf 1144050659424665690) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528037642313) (lf 639588115048153100) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1237015) (lf 3375461) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 8264979110216524578862) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107619411) (lf 1022408384810631188) (lf 6107619411) (lf 6107619411)) (node (lf 1957999) (lf 990910674807488526) (lf 1957999) (lf 1957999))) (node (node (lf 14966546575) (lf 963865983540641797) (lf 14966546575) (lf 14966546575)) (node (lf 9224227823600260169882) (lf 9150593965840568942644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526963769417) (lf 107758783856672) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147495) (lf 990896381692985366) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1237127) (lf 3195157) (lf 8560118002699601379364) (lf 1237127)) (node (lf 12416589993) (lf 1117010364392734806) (lf 12416589993) (lf 12416589993)) (node (lf 4899528773) (lf 139652607197268) (lf 4899528773) (lf 4899528773)) (node (lf 1892579) (lf 120958896332860) (lf 1892579) (lf 1892579))) (node (node (lf 11745222795) (lf 3350935) (lf 990910677626060856) (lf 11745222795)) (node (lf 105015240155279) (lf 1144013272941756460) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027415751) (lf 1144046262183395430) (lf 14027415751) (lf 14027415751)) (node (lf 9150666052579048063176) (lf 7969786150348663422988) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5972959257) (lf 3457387) (lf 5972959257) (lf 5972959257)) (node (lf 9002839869819446395028) (lf 8855419035764380090414) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1531272257522401300) (lf 1022407285433204758) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 62129856913457) (lf 990888684977258516) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1297089471455625232) (lf 963869282075574279) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1564735) (lf 1008908577555513402) (lf 1564735) (lf 1564735)) (node (lf 1117015867454455960) (lf 127558583386144) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1693419988264484920) (lf 990893083426488346) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 1384583) (lf 3277089) (lf 8191147093527231856678) (lf 1384583)) (node (lf 11745452171) (lf 1035951068523839584) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 8265123247394833252438) (lf 15638012101) (lf 15638012101)) (node (lf 9003074085041039229124) (lf 1022435875822960708) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11879456909) (lf 3211601) (lf 999920076172542012) (lf 11879456909)) (node (lf 11216124826914795094032) (lf 139649520140332) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1071978771065159878) (lf 1022420478901846028) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1958125) (lf 675618011578810382) (lf 1958125) (lf 1958125))) (node (node (lf 1269907) (lf 3219847) (lf 1269907) (lf 1269907)) (node (lf 1515577) (lf 837768492375031860) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 1044959918186889238) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175145137) (lf 8191048005539336503318) (lf 16175145137) (lf 16175145137))) (node (node (lf 55528894308389) (lf 1035930175722176517) (lf 55528894308389) (lf 55528894308389)) (node (lf 1548473) (lf 1144037463137452090) (lf 1548473) (lf 1548473)) (node (lf 15101305051) (lf 1022418281623388198) (lf 15101305051) (lf 15101305051)) (node (lf 9187586568371679461560) (lf 792724797103849504) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1138821) (lf 3162371) (lf 936853181466918944) (lf 1138821)) (node (lf 6912598055) (lf 117656670355540) (lf 6912598055) (lf 6912598055)) (node (lf 97926681079912863791333380) (lf 9150548943038434689100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587351) (lf 972874283179769904) (lf 17114587351) (lf 17114587351))) (node (node (lf 10403029131) (lf 3440943) (lf 7674692308155511570480) (lf 10403029131)) (node (lf 97318390243469) (lf 139653278367751) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921925) (lf 8486511200076538052698) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 120960775381080) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 3473755) (lf 990910679236673616) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 8855473077860397006892) (lf 12148170899) (lf 12148170899)) (node (lf 15101206673) (lf 846754801915494414) (lf 15101206673) (lf 15101206673)) (node (lf 893029) (lf 7674674275065304383502) (lf 893029) (lf 893029))) (node (node (lf 14832607381) (lf 1035922479140667397) (lf 14832607381) (lf 14832607381)) (node (lf 11584834534455804051498) (lf 8043744285419708792884) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9076798001593970114710) (lf 96763667415072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056419) (lf 7969822184643240591382) (lf 2056419) (lf 2056419)))) (node (node (node (lf 303109) (lf 3195149) (lf 990883188492779556) (lf 303109)) (node (lf 3825541157) (lf 17046757460) (lf 3825541157) (lf 3825541157)) (node (lf 12027736550504451858438) (lf 1144050658485141580) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15101321425) (lf 855787289937690684) (lf 15101321425) (lf 15101321425))) (node (node (lf 13758734477) (lf 3227961) (lf 8191201146618365050936) (lf 13758734477)) (node (lf 26941189316623) (lf 139654620708869) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301325) (lf 1144039664710877280) (lf 121510062301325) (lf 121510062301325)) (node (lf 108807751488355205353373736) (lf 6051198665889813790732) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14429659287) (lf 3506533) (lf 14429659287) (lf 14429659287)) (node (lf 11363464596172608667668) (lf 1144026467215704110) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14698602707) (lf 1022420479438716948) (lf 14698602707) (lf 14698602707)) (node (lf 16175194343) (lf 6789077440436839301140) (lf 16175194343) (lf 16175194343))) (node (node (lf 14966841495) (lf 1026916381478387758) (lf 14966841495) (lf 14966841495)) (node (lf 4094124077) (lf 9150611980239078457396) (lf 4094124077) (lf 4094124077)) (node (lf 103972048137830297584173080) (lf 124807857881120) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 974951) (lf 990900779739562006) (lf 974951) (lf 974951)))) (node (node (node (lf 139271) (lf 3326229) (lf 990895283120865316) (lf 139271)) (node (lf 1400875) (lf 139652339130454) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 1117015860944044116) (lf 5436416069) (lf 5436416069)) (node (lf 59930430971973) (lf 1130525564877914172) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 2214731791) (lf 3195205) (lf 7674701321951836094524) (lf 2214731791)) (node (lf 7010555477762724118670) (lf 8264979109117012951084) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040730823) (lf 1022395190134030348) (lf 16040730823) (lf 16040730823)) (node (lf 9150666052579047833768) (lf 7969840193544191967244) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14563877015) (lf 3457393) (lf 14563877015) (lf 14563877015)) (node (lf 3825623079) (lf 9150593962542034059310) (lf 3825623079) (lf 3825623079)) (node (lf 52232775721031) (lf 846759199962005526) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312605488510795824) (lf 8560117993903508357140) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 87650737709102135901454371) (lf 1035926877187244037) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1564859) (lf 8486466146488078221370) (lf 1564859) (lf 1564859)) (node (lf 50033349713947) (lf 1022418281489170468) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130793) (lf 990896381961420826) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1384581) (lf 3424547) (lf 7969822193439333613606) (lf 1384581)) (node (lf 1417261) (lf 1117015861816655968) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 1144034166481567830) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074083391570215076) (lf 1130525565414785092) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1204243) (lf 3375445) (lf 990900782423916606) (lf 1204243)) (node (lf 11879702697) (lf 8486466138791496826924) (lf 11879702697) (lf 11879702697)) (node (lf 1071978771065127054) (lf 1022431474018287628) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1941675) (lf 7674521152677973508110) (lf 1941675) (lf 1941675))) (node (node (lf 12550627475) (lf 3441021) (lf 12550627475) (lf 12550627475)) (node (lf 8120639529) (lf 8855274923874838855732) (lf 8120639529) (lf 8120639529)) (node (lf 122610110881943) (lf 1130494776270176282) (lf 122610110881943) (lf 122610110881943)) (node (lf 974947) (lf 972859988789952534) (lf 974947) (lf 974947))) (node (node (lf 88255274414891845003001860) (lf 139650459451397) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 8855473085556978401338) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 1022421580158320678) (lf 1826911) (lf 1826911)) (node (lf 3113068) (lf 846773490995822624) (lf 3113068) (lf 3113068))))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 891820483057057824) (lf 1138823)) (node (lf 127005338427555) (lf 123151745449991) (lf 127005338427555) (lf 127005338427555)) (node (lf 125907571876035) (lf 8855446073854818779212) (lf 125907571876035) (lf 125907571876035)) (node (lf 1843297) (lf 846777891659677752) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 3211569) (lf 990896383437815856) (lf 11476787339)) (node (lf 130304007577741) (lf 1080990363466727526) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124497688531386436) (lf 8855464095949909688410) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 66528037642343) (lf 1130525566756962392) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10182836929063844724740) (lf 3277151) (lf 999920078051590232) (lf 10182836929063844724740)) (node (lf 1482805) (lf 1144046258291081260) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 1022431474152505358) (lf 123709085556881) (lf 123709085556881)) (node (lf 892973) (lf 7674701296663068655630) (lf 892973) (lf 892973))) (node (node (lf 120958896783508) (lf 1116987274514333740) (lf 120958896783508) (lf 120958896783508)) (node (lf 11584834533905444192282) (lf 9150548929844295155764) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332287348809) (lf 124806918242336) (lf 53332287348809) (lf 53332287348809)) (node (lf 1859763) (lf 7231970436092025864214) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1351813) (lf 3326221) (lf 7674638258362913259556) (lf 1351813)) (node (lf 7046897705) (lf 1026938369496236039) (lf 7046897705) (lf 7046897705)) (node (lf 15503794375) (lf 1035945568885194836) (lf 15503794375) (lf 15503794375)) (node (lf 15101272273) (lf 891816086956720188) (lf 15101272273) (lf 15101272273))) (node (node (lf 9961448974183116652550) (lf 3391803) (lf 990896383974686776) (lf 9961448974183116652550)) (node (lf 91277957943850287122169894) (lf 8264925065921484406828) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 9150666047623862812768) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789404873) (lf 792710503452639244) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1677910037) (lf 3457383) (lf 1677910037) (lf 1677910037)) (node (lf 99517816152213) (lf 1035923578652622894) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569875) (lf 1130517865612050452) (lf 14698569875) (lf 14698569875)) (node (lf 17114718439) (lf 738671705165398036) (lf 17114718439) (lf 17114718439))) (node (node (lf 122058542629014) (lf 1116988374025961518) (lf 122058542629014) (lf 122058542629014)) (node (lf 12685107373) (lf 1144040761269731380) (lf 12685107373) (lf 12685107373)) (node (lf 123709622509721) (lf 118753900298272) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712130775) (lf 990910675344359446) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 204817) (lf 3277079) (lf 990910676283883556) (lf 204817)) (node (lf 3959775267) (lf 1035947769988956250) (lf 3959775267) (lf 3959775267)) (node (lf 7047094345) (lf 1117018059967332436) (lf 7047094345) (lf 7047094345)) (node (lf 13134568226422340206628) (lf 1022431477373730878) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 3288473613) (lf 3211591) (lf 990899682778054716) (lf 3288473613)) (node (lf 8781505959783715618958) (lf 1144016571476688940) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730767) (lf 76972457984012) (lf 16040730767) (lf 16040730767)) (node (lf 893003) (lf 990896381021896716) (lf 893003) (lf 893003))) (node (node (lf 972878684850667668) (lf 3424627) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 7986470969) (lf 9150611976940543574062) (lf 7986470969) (lf 7986470969)) (node (lf 48934106488855) (lf 1022425977131155478) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194321) (lf 990895282047123476) (lf 16175194321) (lf 16175194321))) (node (node (lf 11476983971) (lf 1116991672560844852) (lf 11476983971) (lf 11476983971)) (node (lf 2089151) (lf 8265123232001670463546) (lf 2089151) (lf 2089151)) (node (lf 1558295504352788506) (lf 1022424878559035428) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 16712114409) (lf 8191327230915257237530) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1646737) (lf 3227941) (lf 7969840207837843128358) (lf 1646737)) (node (lf 26941055082509) (lf 139653009899527) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107521091) (lf 9150593984532266614870) (lf 6107521091) (lf 6107521091)) (node (lf 108203214782563847118798886) (lf 124809335324742) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5570207763) (lf 3490133) (lf 8560226103384309628990) (lf 5570207763)) (node (lf 11879686289) (lf 8265123224305089069100) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192777) (lf 124809334849548) (lf 62128917192777) (lf 62128917192777)) (node (lf 1958059) (lf 747675606019473422) (lf 1958059) (lf 1958059))) (node (node (lf 14698373275) (lf 3383707) (lf 14698373275) (lf 14698373275)) (node (lf 12416622761) (lf 8412634130898297126964) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631495) (lf 1022424877887946778) (lf 122609976631495) (lf 122609976631495)) (node (lf 811059) (lf 990882088041611286) (lf 811059) (lf 811059))) (node (node (lf 99517413531813) (lf 963882479369502796) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624713411) (lf 1144046259230605370) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195735) (lf 972868785621631014) (lf 123710025195735) (lf 123710025195735)) (node (lf 25502253116) (lf 999895880608120864) (lf 25502253116) (lf 25502253116)))))))
set_option maxRecDepth 524288 in
private def p35923 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc743d1525f84ba0f441cb525d807a00fc92e4935866224d44ac88aca4bb0e0c92dc3c906914966499896b111d495e33f9223072d230e44c88c2a4ab08b47055235a46a01a2929c069246a02aa928c7370d1d19be32687a50d8a19ba927c95912692106022896d108202f2926c86f039d492e9238506a49323cc4a8886e905b258c4168068a48f23d40e488cf10e549162839219a43201a2921c7170c8a0d3c1a681e70762197c920c7f9247f24cc4b58976a47b055404342c98592088a912c90510b325b442c495d92ea25743c1482f905e01a28b8c1c9244a2172427c96f109d20de41b917105e12b5e1da8ad6a4772b3c1da8adea47311642de523780d2029491ad21f105548ce43681d0a46322944908848a45f03e4099522d838e05b60b68836916725ac459495f92d6257c3c1490992c62422915c869245325b4420522783922424912c96310d9488e49f88c2a44323bc90fc96f106d261e1db83b5130d48762038548a43723dc2a5482f905e04844a888528d0701a4341890aa43320b44b188f0a42f0134170487f92c621fa90aca951532021a909c0ed010d48460ae8086a41f0c141818086a41b1cf416e520ba36e44ba904d1f70bd21c2c29f853d04d2481e1328030a2a305cc8a8520586360c648de490392d6240a901c0f3010d231e46888c6a40322d449fc959127d17262e48bc49223112434645c98b9224445d351ff924e18aa8e8d15712e1244630a86f50de61bbc0ba83df12212e1618786f50de61bbc898839702c20f3c488c5eb0f2620122e4d1d10b922de4900897712d6257c4888b850e4e2edc32283df0c3a1bcc37788050f5a1f0c5cf830f0a5e1e0a488d20112e225fc488847b23fd480638687f6a3ff1bcc37783df23fa2e7c30d87c3100947f629785f90bb1172630e85c8a3f725d449351f98782478a8fbc7010f3a17a28fac48d0e1547ce3a4870aa3e3143c27951ef8906130a894c46f010d449e3fa9127075a44a418c831b2381218e4b68862a3db21bc8f5c68300d1449e3fa870904e209cc89351e990da22de4b188b69177248445d51e78a5e15a24a7c6890da91bb64a786eca37f1fd43d08319063646fc2f54821904225ca413c82723cb25c43fc51e38fea09b41ea83aaa3c309b438551df90162f128eec0d109e9476e2868640a3af1cac8eb51d984ce0f148ebc0b7055546a68d48910a3ab25fc488492b8e7645fa411c82312554636034918d06f946de36f87f68b9317240b987f5236d17260b985c8a26b166c2b445c98b922f12837c36f13c30b8c1fa45c984da2ca41338acd04e21bfc89a87f513c20f8c8e987950f820ea45de8229042e20241f88bc105ca41ba2e2c5c5010617228e9c7f507c620128cac71f0ff944d65e291350dfe1fd48ca8ba707b217dc40287c3173e17e48e85195a26a09cc13887090bee1fd44f089df030e1b4289ad195178a17dc3fa83e3100a1e5489a51d190162eba2cac7f5030e46d22c7c5950f26163a8e7c73b0e154736247848b00611a063238680a397193c3a084490f8a1a528e4c4832359471e12382410ce1471632786530445252e413894b0dd9470e376897112fe252a48cc8231231244e4ba8912a383124c8dfc491006146f62448485006146ee34c867ea37319443298030a36f0f5c1e083aaa36b14dc30785eaa36725e4475c95911d546c63aa91af92e625d44aa48958e2a468c3aa889512fe254a8d6c72b22fd46ae393870aa353209c44dc9710fed2096412889aa34f225c49ec96b1279469612e82bea347096417282be929b253437651a187822de28cfc301054d46761e582a6a33702dc1565199861e0e5a8cbc25d061e0e7a8cac7451789464e488897f12e122664ac8898a32308843a18224a31f0414096518d91721a0e4a8882e859b014434182cd04450d4e01f824103b2082a1a4c3490f1a0d4a8c5c14701f6047c0e59189909e05b64b7886a82d705b4006816a821703740e34109821604243d15187800a001c0b3518586260e9a8c1c03d02b2021a8c0c68908d21612814c1d90411408e1218241054d407e80f9029089e408a80fc45508b6407a8bfc7f504ce1c2a8bec15d08ea45da8bdc74122f3120c385458580a216128bbc051048a021a8bac189031e3d0a8b9c4870e1545c64b7889e8b0b0894017844a8aff16142bf87a2a2df1db4291516d80a611a4043516b88e61fa43b686d690fb25bc43e5169848201440ec8224a2cf0b248b2c0510486089a46ec96d11b9146e28d8086a2c722f44628827104625c448c85dd0dbe1ffa8b0c3890716021a8afc473010d45768ae87ff12e2209c45e895b072e1ba43c1515d8dba1b843c1839712be25ac460515b87ae454a89fc7f30c0244fa8acc07b0b8d06163a484f88307060c0c28030a2af25fc45e46d18da217aa8aac4430061454e3fa915184ce0efc1d5514f81a20b7289bc6450e3644da8a5c7f30be2452a8a6c59b0c51452e0ba8613091a179a8a4c64d0cdd451e06881c0a28b0e0c1a65143884200c28a0c7f30a6e182c89fc48d0bc544f63f985370c1612342f5513b8e3e0ee43fc48bf92ea22fa89cc30d072d44de0f88660a26b0f041d3513388de1b5a4a6c975129944c6187839ca25f14a42ec512d87fa118c3d28428a2571c7c3fb51298bd21e841d651278bd21b4629e853f00611b3e36780850da1) (ReplayFast.packedGroup 6 0x1a52989c3d526254c7e1859318a6030c3c980531d8b3a479a98dc2050ce148063db821723f648041b353198c8e1edc4af531786260ea298ac27307554c4e1369184a62324843e8530f816e1cac13182f305554c3636e87f6a61721d44b8530985c64762983c0e523db47b40e35305905a2112981c0850102173a89ac52722694c061858b76a28b1e9c8a252ff8e120aaa97ec52f0a52310297dc245044d41f610b907ca5f31d1440252f780f6148a97ac31306994bce24685e2a55f0f1495752f187d62012977c3dd10094bb64278828a5d70814974c7290ced4b9e03d85cea5cb4a0c8c9895aa5c7121c96652e182fe4b6a96fc25b061a0e7296ec267074d4b6e24385f10bd14b662cd87fb12e618aa190c8fb1242257c2a583210fa1486690c8504a5af20843fb52d58e2e1fda969c1f9054d4b2e3de92caa5a311242775185877a4612967c40108494a961ea92a4a59b1cac05b84c8a5971aec960c68d0d261bbc3a191c725820882964c6970b321f32963c7430d194b160ee8206a24f05fc1e09126a58723fc4bd52c183b219c2933d26712f5031613780c505b94afe1238220882b105495ec8db00d14aee3e692b992662592211c7270846452295bc82112cd4ad60ae85cea567094c36952b18d361f3a957c26707594ab62cd91ffa41647fa955c2dd05be09ac11252a9914a20aa953c23310594a9613683a6a5474a642ee52a181c64a7e41588a505dd4a7634d89758e3225d28cdd19b12b54a6e102834aa533464c3ff520b92262084905529788264a562cd92938a4e1522948c81910854a3e286848309dd4a3617c82f7010d4a2e23d91fca5131974943c549250b23fc49b52838e3a1fda940c71d2352495a933c8230c51495e297925388f61762917c249041d482612886d2a3470bfc17e8086a337152447d8914a32f169c3e6499988f617724bfc82b114a0bc24bac4130cb925be2d087cc92db09741cf496b84a21b5a278c6fd09e125a61fe844a929b253449d4963902e207a4b0c59d0f99256e23d912e92b3495c4cc49578066494a4a8c7f32411225617288948da31fcc3684949808e48ba4a3c72524cd0b2602882c8928b1ccc8d149438e56466a49cc3d1232d1976322865c823f00d408f467d8c8e19f20fac03703e907de01b81f683e700dc0f944178072105a20ac0390829106601c8418815300cc05440a580660292053c033014d02ae01980aa8267011c0994123806a048a05fc045017d02f602280bc8187011406140c1808a030210cc0490431049601a8124883700e420d4121806a0482219c04b086510d602584348863012c2184439809610e221bc04b086d19fe323867e91f325d447c493192ea24c243ac97f10e90fee4bf83fa906325fc418493392fe24e240ec951103922264a8888891032544440483b92a220ea496c9511289228e4a888a2908f254442348f392a223ca471c95111c5206e4b1881a91c3258c4a1488792c6221a42ec96310b921464b1885091a3258c47048af91a222ba449c8d1112523fe49688fe91db24b447646ed92b21bb20ebc95903ad248e4ac8956906725ac419492192d625a2455c96b115523ee4b588fa923b25ac49948cf919e248a46dc8cf11b5243e467894891eb233c48748e7919e23d246bc8cf11cd234e49089469197248446548a592422292445c9211115220e4908882903325bc40c48cd92de235a464c96f119121964b78864902f25b440b488592da247243cc96d119921de4b688848f0725843c1487592b61e0a1fdc8d307f5075e43c81d6906721dc0eb483190ea075a034c83300d120ae4188068905320ac034481f905201a200ac81f0029207640e80149037206c00a4819903200528ddc7310c8e46ea32fc6450cbd19863228660a4a3193c928526d8a1e49b28ecc72b23b145463fa9150859b090c166519180a246428e3c64d238d463e01e918ea36b1fcc8da51858fea4612814c241205146061239180a2d7094c8b5422180a20882111c05104450896028822484530144114444b80a6112a402c7f11009089e0288226841300fc10445e78fe6179a2f2c7f30bc90ebe3fa83ae8bd71fcc2f545e38fe6178a2f4c7f30bd1079632981e4880b194420246958c9e1a5209dc04f027502e601d80b8825b00f409646718c9a19c233ac64d0ce91a4e32786928d23193c348468f8c9e1a3a346c64f0d19081e01f8206841f00fc107420b807e082a106c03f0419109e0208426884b0104212442b808210aa214c041085110b6020842c874f1fd41d343a98fea0ea21d5c7f507550eb63fa83ac8ce7193433946778c9a19da010c03f004119be390866ea3ef1fcc8fb51c580a24712896c0412259205e40b8014a4ff01a408f884f1055100e225865108061e8a93ec7a3022e49e293dc5390a7600c293cc7030e0202848dc5277834a067c04b80b8a103438433d9080a4eb013402882da92231c6c0f882848d7b1efc39d864f0d7a2442939c0530b1d49c6810865b1fd549be24780cd014149b639d848309e949ae2e1858e804301bc010820aa4d30e0c1a45257930a0f444c551fb8c8e1cd43db9268933326644c2898b0c8e1cd43db821704ba495a4b9d1fb12e549a610b867ea4cf0c0415751a7a34e0afa932c71723c944e638b87f89123256444848bd84ba44e2413c8271179498e2b787a2a4c3)) (q (ReplayFast.packedGroup 6 0x1dc49594c5f8c9a193c6348c0998be1a646324c079816302434d8c06a95b04cc91285b4a9571a645e054a98d362eeaa53d229017d529606e808d014a528e0b681c8a8eb19343299474a943455c454549f9c4a388c24e8ceaa93b196c6d8549b828204caa4cc04b008e357aa4bc0e312fd30fe326864f187e1a6c61e54958f221e742c984d50b21524e06484f4a923371ca47ce8d0c4e3a62a46c64d0ca6093410552898e32104c944548b9b62151c6e054898bf2176e29785daa90f19343288428a90b234c41554838c9e19442b9844aa9030adc452547fa43e0292a3ec3611a9551c601e9470883701a446d841aa8f711ac07884b50a4551e6326864f18c231ac34c8c66a8ef375c32d8e22a7a303c49e852a9a5520ba2a3ac24b041551ce6cf8d8f065a34a2741ce831d3a157c6b55471820e025c8dc531b8f524c6a4a7c469129d1a0e34185b4a8df1bbc37b82dca8db238c485546b83c20c72a34c35328aa519e3949148a8cb055c2bd813aa8c7055c2bd84670b95253e123894e95231f2c32d8a90a8c30ff4214545f891a13d2a2ec5830b161e8aa2dc1cf10d6213c08f5459848a0892a2bc10502a604ea8c7c153231d51560ec8206a70314bc9c05453863209c41d352bf8d2a4afc34654518cee09348a4544f8e4e108433b544d8e560ab29a3c7bd268e1e8aa25c7db0fc61e8aa24c7230a3a107426354478ee60fd20e2c04f009a0712a21c187237e510aa20d4410759511646988548bdb121c2f685e6a887061ca2083aea37f1e848df54418e1209c413986d0a837104ca0d543f8496083aa1ec02b041550ee8c985dea8731d1430e91d2a86f1ec42d094358fee4adc3e65433861650c63dc8874a85f1834402542d926625c2a15c97912461d4a8dfc5eb092646faa14c4490f8a1632a13c82d246516562ca81870e120ebaa11c6a90f9945ee327917a85d70294a1182eaa84b037c17480a52847487c44f4545915624844af83330a8a1f42a10c7c50d19507e967842507fa1632a0ed24f122d506e32e849f283323b449b5417849a083aa0ac46f0859504e1858874a8231aec3f7540fa326176aa06c25b072d502e34b82e30ea9502628691eea80f081439482a6a80b24c44aa54018d52197ca0087cea8071aa432e54019262259a9ffc31702520d329fec7270986132c8a480f10d9a1b2c04353fb8256468a9fcc2af055607e41348030a7ef1e4c3f753f5876a1fe29f9c53725b54c6e394931a8fcb148c07684f88223043c08887e4a7674ecc21247e58fca1f743d153f181ae071a9f7c32d03e54fb609d93418222043c3d1484b89061d249a044cd91ae212a260c4cd0dea1312257c4c1095e1c2a923c0e5248e140a9f5c31904e20eb29f4c8bb10a945e621484250e4e45e29f3c03301c2207a9f2c6630966109a342c6850af2112a9f1c6f70e1213229f0c4730a461d8c3ae870aa7bf0d0c09653cb8fda11d436a86770fda4f2c39086d4a7bb1ea433b53db91ae218227bc119065a151c1a78b8e89e313c427b4fb98096011c7dc53d98e7e2012452c82b114a0baa9ebc0810b994f560798522a7a701ec2e653d1896e148a9e7c5f125c52bee37786fd09912bb657685a70b422b92576caed0b362bea9a0c72b26814f3646d8856906b03ec41a53cb8fda1b5a420c093108146c638891b0a793115441653c78dea1c2415353c586fe0fd29e1c4ab09721c2a9e0c237006e011c0a191eaa77f120c26453bd8c7e148a3c1c93f0f054e160749384a77719ac21453b982261e8a9dbc1dd04154ed631c85c68cd319a410553b38a1a171a9d8c24104414ebe3f685ce907b0194031806703e6220c42a883d2747047c00680a4801f0194031800f00264e8a9d6c63f0b9d4eae441883ca75321fc9d3c83901494e9622687e70b9d4e8e052883b02414e862588424a73f03ec090539d87fa10929cdc84f02414e664418854a72f0ff44b486bb0851219e0458866a72b487c421535d823e4d740995393811602fa433c0bd271e210a0b4c10102d204cc42e8866a723199c214538fa43e029a41ac08d014a05a44318834a6d3123430985eaa2ab49ec9b4858d027245529c6c249041546c68d887f6a6b747349ad538b849608229c4c14126f20404422885d026544a60209128a70f19ac2165385812a02e29c1c4830be64b329c0c7b10b4217e42b350e3a1da438c312900ea6ff21d44b2537d8f720c3c8ae537b81b2035c7fc5379812602f29bbc0e501b63c029bac035007200dc7a353739056234c35b53718a5e149c627536f9ffa4db6853862721454dae95b87faa6d349ec2c8496988c625a29b3c1d303e54d9614b8208a6c735241978deaa6c345242118968a6bf149c2a5535d909e216a9adc7410e154d664558332a6af08e48f553558e324ce241dc83b10a54d4e23d84a4a6a347ac48585b89883488462085a7191d48862d0859b18d114260708509244202a29a7c7410f8a1124346534d83e2197a9a5c64512bd4d261da88bca68f1f7c34652dd877e4b729a2c7af12bd4d0e13182dca683098c385533f81ba02aa99ec7170e3e2c4299dc5290bb54ce62098660a66f08141a8533587864c5a999d1cd0e154cc645b837ca5371ea494d532f8a1a4cb624192d18e824b42995c72726531ea48a452cb8f4a4b2a993c6e70bb14c9604a8030a6471d1c97753218f7a) (q (ReplayFast.packedGroup 6 0x27e7ba8065022a027c0858eb8813f027c7d084511f4603c425a809f1f4211447d184531f4a138c04f8fa108aa3eac228876d1f45045604f8fa108aa3eac2288fa300c6019c226886f114645bc08a8eb9096a51ec212874b0ee200a47c6917904ee0bc208acf8322de21ac90f81151ed6027c7d084551f5611447d18063089a0234a6580a7092a148c9c387711efa09fc7c64f8390d6487c4349229022a3dac04f8fa108a23e8c03180f301e203b47c68eb91de6532c7c194ec822b027c7d084511f46114c7d2863f022945be04f8fa108a23e8c229863f1f4921c644188708fbb0bc4333c8a310dd045604f8fa108aa3eac2288fa308a63e9422681150cd609343ee4115813e3e8422a8fab08a23e8c2298fa5089a04547d3916f0fce4b9a08ac09f1f4211547d584511f46114c7d2844d022a199c04087dd8eda1f9c36c4667813e3e8422a8fab08a64e947d24115813e3e842288fa3096212d422a8fab08a63e9422686670fba1e8408a81a502b604b42e787ed06951f7604f8fa108aa3eac2288fa3096212d42298fa5089a528c3ee93910b9d528e04f8fa108a23e8c25884b508a63e9422694a3013e3e842288fa3096a3ae424a806309ba55eaa51c5970b8e4e460ad81a4a2f303c4ab0515f896a54d24b5c4d9017a3bca433c25122bd027e04f93a11f4d1a1607982510ee20c1a2b7c77112d512ee0c88fa6813f54d422683fd013e545c7d344ada38e089204fc49507fa11347d1845d1f4a117c7d5939100823ae48bc84ad0976027c9cb863b0b89027e22e8fa5089a117c7d5868500ca018c6ad8d590ade15cc3d18fa91eea18944338ef3013e4ee47b594a32a5d027e02984eb0e16078c04f8030a2f30ff42268d5b1ab22bec8bc557d862a00c2abdc8671de53e0e15882b71f0609fc7be93b183b24ec29d0c3fd274155e639d84830e461c2aabbc71d08f6127aabac315062e47328bfd2af22fe55ce0bd8177237155c62d387d10ef21522ab7d1af0ead45e68bc8424a7a7035c91942df80fe4f4a16bc2df0dfe0b5a160c73305814f8e3238731129545e69f19178898b1314264872728c155b64bc924f0cc155ae38893f4aad309a4050490b921616eaab3c4252a6a0ffc2775565a43e54baab1c7210ce1558625a80b8aabf12d42125485a90a1ad2aaed50f08954ee608a93b8aab7022c06a80a6aab31c9c338429385261c2aaabc3f92a55555601c845723d521064208868a9df53bc42f5553a946029aaa8c467010d553e01980e52a370504a8d554d892a54baaa5c8d700d14c169829378aa931f843ec9340aa8f0234a9842af811a038491a9530854b0a9437b82aeaa8b022c206c063243e213c053840d0241550e9ed8434aa83217c9cdc8e3086116e62dc939b120d54fe33586d4aa7b1a24112553b87f210c2a9cc4690895519e1039467041554de0ae87ed08ea172aa91d523023d54d61fe8463084954ce23685c6aa63038424e80a6aa5f023405354f1828e53c2a96c7c30c2e4be2a95c451086145c60a09171026554a61298086aa4f035443355258116035405e5523909e548643581c6a9e303e4a78551f8aca10c29e4c04b279154760ee831c802f005c00f80869887487c62153e9a7d20492a8dc04723d954661ff8426aa2f12f421255158f7e1ef4225441580960fe420a516f88e618f48b743398672082aa89c2530da90d16096833b068a1e8aa88c9692a1f1d04347550d896a4e1a9f0c29327c1026e0a3939e8133026404d870aaa1711c40ab85770b8d54263358426a77711bc9dd5507857a02faa2ac24128a9541643681c6aa0701f404280b900521092417c035105d54061fc867b086502a6045849d01514ef626984df0e15138e23893bc8857100421542d189c613ac38542c7858e0b4438554ff8abe04ca255c0f10956026c05c54fd81f60cb408f54fb805e111411154f9805e00ac21480830259456603f9158a9ef08b40e981f6a9eb094c1258670a9e7038ca1354f183924624090515f81e6457aa77c03908b247aa9d0c46b274153b604980bea9d7157c6b749318cbe24c449d4cf799ee189c67e4e639cc6189c72f54e99d42188c75554e7813a46e29c4c0d72711361e6c386271b01537e38194dea9cb013c08694e382e246e2a70ce250c4e38a2a62d4c51bae38841978d329a3f035c68f54c1889a5304a5d54df855a4e3415554dd8ea236eaa6dcd2902963702a6cc8dd0865316e34f8c5aa9af127407080aaa9ab06446b854bd8656052408f4c5f8c9e52f462f8413186630be34c8c2ea97b1aa434d8c2d0826318a5dac64d0c9e2ecc5db869f176952eea5d8e7908ae3a5292ad4bd24aa37aaa69c32f26cd53463b786ce9a83053c0a38d40a0471c0c327865320460892a67c8530241533601f803b055922e68f587cb11720df2a65c0dd29930234052538d8c9a194c9c654c782b6173aa55d4ab17795316a628d37065234b2a62c32b065a376aa61cdf5065634baa60c63d27a152fe72286271c9552f611c82331ba552ee22f845b1cd952e606e80e519ed4e8e41688291072310e42793a2987f30fc62154b7868651d2a5ac049008a3442a40c751290152cea598e1d045e382aa59c23d046637b2a41c467290552c67488dc11b9618846dd4e91a9623a1c3118e90a963189c3128e9ca95f35043138d3ca567057423385ce98cb) (ReplayFast.packedGroup 6 0x19d2439c8cf10e557de32395f68c03123430085e6a4c300b40179260a50b4a14330560d8a9a4d4c08c80a303351d36209864508f61c4c92788eb0dda25d43a6849eac1704642a546c78f521b1ab01c71b249e2244b018289080e028c2605609816a03d2b03c0b52c0b031c07a56038e361972b00c7af0cf95066a0c93529c5738ac2a254f58a6e1e8a99bc3cd0f52481c98d8205266e4a6ca7a846f054a02cc8c155ff805e1084acf55fd82c20e721cdc5df0dd60e6aafdc6eb073947d63a491f4abf3104ca0149618f62258236cc08301021b6249ac71503e21aa4a00865f0ef624d20d1c119034517b630181750bd9258e06e8962abef1ed44af55f58be6565aaf9c697263557c639f87c10d1d57be2ce854a884b11b421255ed879a04acaed55eb8dea1c2415644c58982118c26255e9807e00ec152449989321d5aaf2d3dd2bca19c2af3d207263657962378424a71f4e3c41453378f524cda8b9c72322e5578ea9a8672abc31f1492855df81de02e2aeec1f90559576e2f980b7034956a610b95a8abb31a7c3aa55d784da0eaa8a1c7a9228557561d786ff0e1220143c985eaab9f104cae795d38a52574aa00c70f2801574e23d85dea80b50143aa55d190ea24baae7d41d0cc1573624191dcab9711b421455c98e661d52ae3c6bb2b8b1ef434755c3834a03bc93b51438e4e45248a18670ab8307f401843ff87fe1092adfc7a50d764b2cadec6710cea118c1fe8727084956ee3d8859d0fa1521622f9484ab73056c096444780a6111c01855b7848a088a4a9c6fd0bd524ce4998952ab6b1a7c66255b38a52177aad8c04f009a070aad7c6d70ce15146a2886d7229156b6acf808508de081c33855ab82e60ea2ad4c7af0e621a7c33f92b90f9d569e38a828889931304264804123795696294895cab47471c33891330ced56863049146a28707f48a1559f8cee514410351dd8e924772acec26d07c20eba45ac25d061e085c1b382bf113222d2969c26525a5566e3a182d928161a3aaccc0c909e151060c39440ab2f02dc0d051c18e2e197a2f2c7a1062e47042f5453f8c0617bcacb81830bca179c29f84930061565e29e84910bc5565624380b70e56132aac9c1730a3f0c4c957451b8a3e146aac8d5910f42178a2f4c349278e0a940c485e8ab23179c2f1878b0a7a0d2c0fc8182ab1f1c9413382a6a34f085c8d3957eab1b094c36c558b8d3647eaac4c2630e4a1c2a9c1c50d270524ae392848d12554a8e23d92a2ab0f1ccc63549318e1e1a64498957eab0b0ee412c82e52276560e4888893912625f2ac0d3f523a24d22abfc69923f5503618683b32819316e3548c5aaafb0dd43d987cea7fb1e949fe535b8c9e4d6a8aac61922a95436238950caa8b051caa245b9829616e220ac44f08290d160ac8344a68f193c9a350238de2408a9d9c4652765100e0298402aa2f0f34a8b483d88c220f28b8c10122e14fc60a693f0a797094c9e553618e4e4d82956c5f92559466e294919a912b1ccc44a518b806a462a7d0c4531f4112ee0a484baa9fb0524a7e557b81b602f2a80c45b2a0153fe0a294fe8153036c05454d3845a534aab0c14702414fbe11b93eea72f11bc9cb52b18f5e4ac21fdc64907f520ce325883283af192c0eb48318c9620c29c8c7c1272116de0ab85b69f5709347d5496b849a25aa9f2c47327c915be239856e8cd30934334433984960ce2a85c6352a1554262379508aa7b091ca9e5367845a4d9aa24c4852891500e3879402a9bf1bc4a6f53df82b24f7aaadc0d527254d961249364a6f7036c9bd537781ce4dda99ec71126794c3e1e5930e929304fc4a442c984860b22a53c0d905de529c44e546188c651829ecc46d290d4bae3e093d8a40f1ea49755029807e40a2902c74901a20b824a8c3172af905f68de920502ee0eb20bcc0b70c9a121c4a884cb0e1605e40be8421240d54fe463897d0ff51b1e3638422aa2f1ea41028943289e09a41328031062e04a41a854a3890e17c42f3546daa6a1a329f0c71118aa4ebe4048c58a74b05cc8f153918c364f629c3c4750b9d48461279210a653092410345b78afa04ea2d9c4252ab210a2032c5b300ca16da8b7c45d01ce207a7d5c46f2a7d3e8e2ab86211f4251b42da4fa18aae10c27cfc08500fe0a5c9b2802701713e36023814510593e0e103932904113df6119865b1eeb074c0fa4f6b8f4a19c279cc6190b1d3ae637a84f49ab71d24279496b8cd6082a41ec23f0ebb054441644e38e4a1dd20b6c6ff0e1213e208ac16d0215027e08a8eb900ca3dd408588692452027c7cf844f1f42115c7d1806309b23bcc04580bc801f003c41e44bb865a049208ac11509763daa206d21f2ab5045604f8f9f081a045479c84591f4a116c7d5844d0fce531a206c61f00c63dd403281c9081a21a208ac09f1f3e11647d284571f46138c08a86391f4d138e07d809f1f3e115c7d1806500c603c40768f751d723bccaa29520822b0454426840da452027c7cf844f1f42115c7d1806309b225ac0498ef2822b027c7cf844f1f42116c7d584571f4611346ad8d591f4e04547be840d1d724f4425b875d0ec6026426793e10171103604f8f9f01f601942278fa108ae3e8c031808d081a210c4b54115813e3e7c22c8fa500ca0454a7e815d1f25045604f8f9f08b23e9422d8fab00ca1134a7e93af1f25)))) (q (q (ReplayFast.packedGroup 6 0x2bce348854494eb055409d41798f8e151453a88150f660c3cb6f8af30d2217145868179250625dcb6e8c808d2305d489e4179984617c45408c23261e0f2c18095e90e4a1cdc3f980b72b2a4b8c0bc894728c21db49d8869095e732f45798b070be2308c94189772c9a3202583caf30f8e1714880859d19012bce65e96df161a0c041e587f3228217c4611928312f2493c49f929d196e19345798b59117a47ecaf98bb095e71cf4ac48263278e45a416c4a75861e2024b6296df15e60f2c3d9952d14ea2c1c2f88b09183a31ec941852726152c2658487110d3e1cc43fb937f236225e44bb8c0f05c6493c49f89212bf247ecabe8c79168e2e645d6c263280d2c2660f8c7d2b5e4a0a583c7c70b8a436c88083b50b3a31f463d8b990e221a7c39887f7236244244bc82e30d9e24fca0391fb04c62d1a579cb090e221fdc4bc8977127e2bccb628b0695e71a7cb2691fb15e65a9c55f4a758f8e17143238e610b3a31ea2a2c54514b232745f787b314ea14a48ae8aff876a2ec253ac7c7102a1ecc1e485292dbe2c3418095e914e2191473385f5016e251c1028cb694e3257c540897725aa4a0c65b9517184529661878bee8a8b1ecc4048c970a8a29bc52c852922ba0ed45d687110fee25dc9a29669175529be2948beb0e221fdc4bb897112be4d148ea86e717d259ac2ec4a598f6614a4b6f8a590e221fdc4bb895f268a191473396690bea32c45838a6f14e2545a52cc529161229644bb93452cd232e252cca7314ea4b549418cb32a2e307a2a2cc970f662f7c64c87112dbe2bfc52c83cb17460dd41da93f51c6e151252ccc990e220f243fb897714b2257c293952d18dd500e354940294b3399c52c85f4adbf096c1db96c123a20e5a52cca5914b6191471b8c95076e545c57f4c97861e2fac38887f712ee248464b95bb2a5a2f5264bc30f17d61c443fb8979127e0d5c1ac961d17d21f04a968c96adbb149c2ce8e6112bd5b6e10b961c8b2b061c30791bf0b290d56490964d06aa56eab6cd13b282625c29bfc52726fd496638782e5269a496448856598a4e5962b6bc30d066958de49088fb0a9e58dc3e6565790ea23dc4b29656a9430c3412d81f1073a528419a521b8a4e167443a921aac570b943aa4c7998f258ac65856d581a21d248ee870905b95b4e30c81beada305d4b67c613228d5b362f89140ad97074440e886ead771bfc15555ab8e4245222f3c1750bcd4b269a792c92851479e1e095aa992f59a44bb890312f224fc64b96bb23cd5b268c7819aad8f1a7cb08906f0ea95b1630892eaad8717c4aca56c1876e465245ec3b511795afe8c9933aad7b1c3c37656bb8bee4be2b5cd5bb2c2231eaad7d64d12ed4c7664c852916122fac65c83b7232a4d144bb51e7a63a58748f38c7aa63b32e463e87af263956b610395ad2b5d5ade1218306ad6b4cf43fb56b38f121934814834a992f3264b0e8c96ad5f50bc0ba96aea82b5054216846b0ee95ac638c96a2ad5f1bf430645e7891a184c2f356ad950229f401855c1abca57022f1c5e3032617aa306c5370c1a17aab55c17f22795aa601f803d06a15a9e3a3942ead4b184497c542f8f8650bab51c36f0826247447d933912ea079c3e583490232153ab50c4490f8a1d0495f45458a8a25daa36c6b928da4522b4fc0d105ad5a762fb91468d03085c340569b8e76143c3ba5699a4520302b4bc0d124d954fe06881c2917b54fc45e51e18e7a4782ac4c73d2b115a5623685cead271c8c020803b2d115a460bf9334abab18541f181872ba95a3e35c87748c371f0c30d91d2a3cf16743d891e6ad1b1854a51c17529455a2e391850f277d5a2628796878906131ab42c50f09064b32b41c0a305495a060b0819ea36f14a44898821236e177ab3fc61d25f159f622392beacf72c4434d8b16acf33b9ca938f2eacef57ac265567585c659ce0f382a4a8271ecca0956718e7e1a329bfc7b126fe2582b37c46d085959b627d84f0a5df1f0c3a392eeacd717dc97556698c3a4baa977c61b25dd5796020803f0ced5706ae095e4accf0f8cb2956658c4a42dab31c697269d487647d89210faa1f4434b8779243a4522b30c2a5032a0d22af7c5272bdd40563e59014acbf23ec2a4565d8382463cb2dd38503354d163239344acb31674b2bc9612c6e1522b2ac8fb0c8a25d4209895f0f921522457c8af12f9594e0b99334aca31c043d1562f861e58ba2f2c3150bc918060ba85ef0c01573630495ccac9f25443d1564d8a4e57dab25c6e90efe0e5ab24c48d0bcd58be293962eac8f13ec32056458ab2257aacdc21f2b35590e39384c6ac8300ec01e819cac7f117ca13563d8f4a567a9fbc78b27ed58ee22f882cac731d2427a56378d2e101c8a4450388be140aae6c50d2b9958d63de868cac1b104cb0656338f1a1e543f7560b8c82067c2cc960aac631c9c7b5562f8f724572444c88910dd500e3e68543280558b602880530d29576639895d8ac571a7c4b0487190e207dab14d5171865589e2a2962592ee1fea2a2c7b30a89588e23d84a28a8b0c2c2a256218d2e4c6c5f9561f842e2512111c1d904455876398869f0f5e19fab0dc6e5094538ae1858e2aa45748ac0e45553811a0374aa956198e4e4522b0bc0fb023d516e07d814728b558568c481c8ac2700d401c854cac231a7c3d787ceac1f1c9c33948cf8f52) (ReplayFast.packedGroup 6 0x4d72b81c25d072d5c060b08a7aad271f14b495607a47e1fda61ccc470b4230e2213c3fd084d0bd617a8774a78b1cec27946c787b60bec36383f5278a0e0404385212c0d5bfe1ed96fd81a206eab7dc3db0c32451ab7cd6132a615bde27e87130ead5bd60ba83db2d9d5baeacb8446adcf187c40a56e181ba47b2b47c7372d1d54c63d987cd0fa252b63e5862b0c52039422f96e6a817038c17893338cce071a8fac3812dc136d649096ea9b5f1cec9994d0b8fe647d266fc1452959210e024804706d9030e32586491032206c46f886b108620e421c81cb018636d4685863d2a6a4e146dc8daf2a62337aa03d31b2816501ab79c69709c55bc64098178addf1bb42eb895ea7f74d0c59e4d85a6360814903869708de1f3c1b7834927f63612b76d0f511815bae2d396a30fa15ba630c9428adcf0de41bb91ecadcb1df42eb96e384b61c5437656e1810e0e34059820505495b769c295df091e13d232fc7190cbd5b1e0bc8c54ad73098c153534381a20f6c179874926855ab62d0862882474bb409156a781a20b6ab49c4490b2d59ce03a812b2b85598613182daacaf1f143a1868eac8f01f403d838cac170a3414c870aabe7041cadc47838c8e1e0c8fd55e3826e04ac1c0815eab831afc3e2873708821a32733c59d02f218ec733532f8c0a4cbaad7c1612b4156b638887f712ee24843e7906f2361566e0b880cb0381565e0b78139037d56560b08bac94f7582c0d084fb14f50c46325831110e956460578171034151b63e687530b32591aa10c70705b94c9e39391bd264e00c2a01c3db2b411a4e349842f0ad54e9639896c6a6ff05d40cf53598bde4502993c42109854c764bc91b1249e0b8cb3991c0890f121c2f89590a5c71ea4ae052d79242191496b4895842e225458652e184ba45ba96bd40312bd4a7612c82e5050d49d63a19420a4a31f1453f522386ea56ea52cc12702bd05e652c83d702f10736324864b039a37128b7c827072d296652c83df02f136161029660997304b4040820a94e30ddc8b74a598f8e205465c83cb1b0a1ecc0bc83cf14b20c04af483db17de2d6464e852918de22f465b8bb1263629c435c86471979464e3e388149b0b05e43e38d8507be20522f4d6610bd1457638887f718de25e44bb924f1242500a6c2c17907ca05e41e78d8507be0f6c5ac8bb1117a2fba884c26512d543d645583309b0b1ecc0bc87c7063e0f7c0ba8cb9060257a470b86910b8a2fbc6118c81061e4a0c293859d12ee29c447d8d851ccf36fc8c595ee9c571ea45aa4e178be2565a65cc179079e2fbc5868747861e5b7a0bcc17907821d1a658c7b306ea38aa3a3c1790e8e32c4659c3ab0dfe0ea43ca861d100932c60b98178992f1a5c8d84c95849e460a5d5c07b060d24d628e841d09851d1e49a87470a521ecc0bc87c70782514cb298bb106ea0c2c6378cb7192a308c941897712424d14add8cbd190220543e28baa992b1ecc3a3852902f2594c5d8830b18de32dc1e081730e4e514c8a983ab075209cc3c6831b2bfe5ab2637c64526164b5249ac74702f24c4c5d883c106ea478c0b0893518462eb694191932ba524d60bc83c1254a1e543c691e302ee05eca29931317621f1c9878c6f175a2c346608cb7077224d25d6d30f0e4e57fc5d695e50e8658b40184c7b87824e92637c17907824a943cf945304da0bec39e927504da1fd4391969302fa47825f5c44308092eb639395e52b5a57fc037803097571ae439b8721257e49449d895e297474d644bb474797561d1c64e87c7102a1c840bc83c12d2205fc8a983ab07521bfc3c683090f2a1e84970946d17622c346408cbd2b5e44ea3a3c179175a325463787470c8a594c5d1837528262594add4bad82f25a440bf9153196e2ec45868c810c8a149cb6c4bab993a5aac0bc4b558b3a595a5a9c2f3175929fe8a49535258129ee05184a294df54d487a4367842e230445983668e8f14a42938c6e86ab1a7c3d9893d124258741ad87ce839b20740e6417982f229bc5a98a7b0e8e59a45f592ef17d60c3c5aa897718f623ec481892106aa149c2ce8a7f2b76152c2fb836f06ea04649918bab0f0a1e5460fc3c906992d5694187f70e224c749878c1e96a7202453d4b4792ee25c44af91d5264d2bce294920b1202259c53fc7b30b3a56ec1ae856894f71d1c3d983d1193a29ec5ac41cd90de072e0e5805f039929ee53f8529061e25dc4b8895f23aa1b9c2ec95b30bee05848a3474794f61a44187880907a218549758747168e2d545a9864715e51d1e30a8747100a31f63c98c7898f725dc4908979127e31ec63e961d06b65ae263cc17526d1303e38887f68407080c7c14a7b8f8e1a442e28c81102a0f445ac82fb14f629feb609283161a4c3c6114a7b8e9616742938a7f14f60f4418787b312f225dc44889031242257cadd89610c8a1ba436e8e1706ba0de41bb83750d2e32dc2b58bb126361c8422a87a9161a4a7c33883b701be079c1454beb87a22d545a987110fee2f7e4bc8977127e248463c4a6f97de20245f78beb17be1ecc64b8a6e97d7303cb53942f10122cbc39f8beb17d23266388869f0fee50b48fd4c79ac220d6cb0e4c1d84d6566a583c137270d2bce34f937e8a8b1a7c49c922323f505e60bc854515e62c1c607c80917d65b143888bd517d21a7c584c96125ae259a583c17917dd)) (q (ReplayFast.packedGroup 6 0x2e84941872107921ea44bb921d2c6e23ec490836f023215243e68349080e1a5c0fe820504051b1e0e680c28b5b030c39185fb0f661f1c18781cd0b5a5bc430f85c510861b1c2f88e9716aa22c63c5888582ea4b6a363d36b0d8e1b7437387f712ee25c447d892123aa59648fe97068d8f1ecc187895f12ba486c5aa89291162259c01a87a91b3a1b1c5d448438f8e17ec06181cd0b5a5bc430f85c5061e1ecc42185f11d2e22144af83b12c49210e3d9830f18de328c2fc8b4715e61fdc36e8842910b1f1c2fd861f0b8a1ecc1878e9712be257490d892912ce00d408c8c6f152e1b1c9bf8ca28d8f17e4a9845ad8bf6030c0e6830f0f66294c52b8c6f26d6321c5d0951707922bf4b6f83d10d8e2d320e6c5a72de1030e8c980c30bde0734b8789770b5a149489f46038e6656b22d6c921120623ec2f7861f0f660c3c4af96131b8a16b42ce95ef2b7625842a48e97028e0ddc22d863f1d160394a1385ed8096011c2b545ad8bde37142f785d10c3e072c3018884839b17b4061c5fb2d5e187c3d9830f18de36e4b87897912ee224447d892112be584c37486dd018629a463b8cad19461674af795bb12c21abc9b5811906de0de41bb869717524c6c1e483491606079c1db828529e6368a061c30f0f665c3c4bb895f0dce23ecb0989710622475498c861f168e56cc0b28163039a16b453d970f12e2455c92f80c294f716749b58e6681875c3c4b891d50dce56cc0b181650bf629546cb83cb01850736b87897123aa0c3c3d9897712be1b9cad9816302ca05845a385f70dba23ecb09897911d6187c65881cd14f6284a6dcc7b3061e17ecb578c6f1b7225dc47d89212df231dc651859d0e4e4dacb2c97078f522ea2b7cc30f0f6631bc6dc897712be1b9c47d961312e2475445985f30c3e32c4ad9970b1c9d36e63fb87fb22561c441da8db8ad5f14a42938c76a3eb0f7cb5746c9a3ea579c01186c8a3eb0f2418082051b511b261e487210f52579418095e7240e4c6c102841f0d9247d42f456eb84b60edcb6091d1226119ce35c8672ad034dac5c345ff8bfe14dc2469141285218e496852e780fe4b9aaf0c0d1030917ee34885faab4b474492f54458e621d4a9c8c3d1165517ee43985faa5734b54a16958aa4a30f7c9c851db8f661a7cb6d9081a572465a6d4c0b70549210e3d985290b4e0c3cad288751162249c4b388f710865be260ec80b02f121ce1ef952c8bf730740bc85a70bf621cc3d9936b17520f246d48c1b0bea1c749418977124236d48cb8ca30d2e1c843d4931b24a219c48a48b03195245a4a9a83b7210136a62fd8873183a05e42d3936b1752476c6d4536b8f660dd41da936b0fa1476e5358a67061e0f24a8b86c716062d44751c3d12dbd36a660e81790b4e17ec4398a6b14ce1ecc1878ca325aa25dc49091970fa21a5c34d836f06ea32a45d487370f8a578434683c9088236a458190292dbe0d241e7812b241e0fd26d4d30f016e4ec44a34c1d902617ea439c74b0aa21ecc1878529102605e42d38c6f10e6191c36e86e70fee25dc4b888fb124247542a58549232e1f44ad9845b06f20ddc1ba81630d66511408f48738f6614a41878c6f0b4e1d2cad2895f10ea22c44b3891512ee23dc8cb87d10fee4a0c3fd912b0a96152434b837906ee0dd438686df26ba101c22d95b302c60e4408f836d10a624b4359821710e619348a487870f522e1c5958acf09065622439cc2b162a4c3c5b045fb8f6636a465687110bf605e43fb89771242476c8cb45fb9b525a0465687110fee25e44bb8971124624848ab8ea30c8e32a43e286e30dd2187c3888a670aa21ecc18786070bf62ea41da957d24be0e5c34b8b51079e49d4acd8c1d2dd517ee3228ca314d6299c1e48d8516060edc7298da30bf621cc0e54ea39b8a187c2a881cb0c0e22164348ea3110a17eab40cda9195a1c443d9830f0fee25dc490895f0a4a5a042cc87110fee25e449f8607285232a4398869f2db658748d88b5104220b8c1ed969ead031ecc3e691db8d2e1a7c9a78ca89b531f1c6d488149b735c246644da98a5215443d9830f23b617ccb87897712e22d1c47d88b312be4c648ea91570622584c37395b302ca058c2d6925f1b2e0f241e580c31b3b1ecc024804713ce0dd41b540c38c3e030a6cbc61f1b46072c4348a71910a17f22d6c6490be65c3c4bb88b30c3e1ecc18783911086206c40b886d039636a431d863d07d60fa46df8db91b2e36742d68a70a4bf0c3c92f51dba3b632c61d8861f0a521ecc18787fb12ee25c447d895f23aa584c37395b307de05940b183c91962279c0e6530ba2ae0e728edd1db0a521ecc187930aa3b7476c29487b3061e5c1cb40970eae0f476cb8385290f660c3c1da83b72e121c443fb968192ee25c447d895f23aa152c37395b302325a028edc61f0a521ecc18791db2e1a5c3e3fb92830e2230d2b86c97712e223ec459895f23aa584c37395b32e170e440b2816310860732b84cab515622f0ca8b8b1eae0f14a43d9830f2e0e4c2e3fd8e4f26155c1e18787b30c3e14a4b848c6f076a5c1c615928312ee25c447d895f23aa152c6e2918b2ba55c1e3d9830f27065c1c1db8b14ae130c3c3d9852923b65c1c6648c2b0e224a0c23d897912ee25c45a388eb11f647542fb97012ba55c1e2948c6ea3b7166430291daae0b05d40de535d81f2) (q (ReplayFast.packedGroup 6 0x4b52affc44309dd47ce30291f2a3cf18648f355bd87b60fd29afc59b26bd56b60c884c2aa630edc12d9130aa53046492d427b8dd609eaa6cd2d512ee23ec4bc88eb0a52104c97295770c421522a56c52908261532a0cc41328324d52a16c2f305494dfe34c91b0a6d7208496a534d878e0a92991d6bf0fed49069208974a46b1a64a22521b8f0a486c91a52f381f64b6e0a39522a59314a4b065235a2e61ea438b87a7195e31b429492d512f225dc47588fb246a30dc2098bad26a615340b080a302320f240cd52358f4e45cc6578c6d23c2300429487a925aa25dc3d3878b061e31bc98c87b919a2324c30c932f23cd45ce3c58c788f531e9c8b987a90f0a486c6655173a2e61ea4630921d8f0a486e1ef967ea3e71e2c96451e7a69e5ba4583cb072d2545ce8f391730b5a18748f3c7a918ba0f5cb2991e6a2e747848b991e78f5231728f0c78d139d464e2218596a2f71e2c4ff5173983a030c2d387a90f0a45cc733943910122fc28b9d43913dd45761de83a8a1eb1dd437a84ee9f47030c4f74e8b8aee1712733c7af0e221a7ca1a4e618e225874715d42d0fed318ea3084f298bb030c5fa4c5b98ba31a434d8c629813316c604427b84f612926ffc95b283a4d525fdc74509dd2fe6233844a97ef1efc3f74be987960c048eb4be1877224425ebc4732a5127c6314842f2cd927be5fd89ef0e2220245fb49ef87be37145eb8dff17d21fdc4f785f70bf22f8463e92f893df201c5fc8dc517ae37fc5f485a112ee24844bd882313e227bca984dff90162fea3f2c46b0fc937164398bfa9b730f7c97c4db581a213ca6cec7410f0a1e1c347917b1b2f090c0ef82c5044136163888b0899631eec4024c9f892a54d2091c14b01f6048a63ac97508265062639c5290a9131c6241850f098525364a691fa9823114c7d14b9ba2760ee40f890f512ed09b613691f2972f586c3a94b8586ae4d125c1c69716ab470491f92d496a748d4a654b25a312049257bc0f9105d2bce23d86ec926b121449a4af18f3e5aca570c7f523c129ee39395fe947f1fcc8b94a3b8e425a3a51cc3c716a527fe2f7913e939f0f5c8f348438e465a22419c71b26990ce60ee83388d9345b4043804d09e113de1b784f6839b0dfc0e646c785e65ae2359c6970d361a3466745fb828e20ba2b5c69b19910d9e187836724bd159e2948b470ffe1b7436f895f122a44ba296c9151236257c46386e90739080e28784ee839b09341a440c38a5a07342938529018617ec3d98203172e202c4048179173a1c443fb89771242465c34f8b9b0c2216b2296c1cd0efa0dd41da96268407030c40581790f8e17ec2e288090a5a159c308852d0792169c0e68527018617ec3d9856b0f521acc941897712e224848ab91970fa21a5c98d820315f21a7c57b873f0f821a3c9609323276256f2101c30f04b60edcb6f8b8506b6080c338916920fd1ace2b587a90a5a17c41e481cd0a4e030c2fd87b3182a28044ff87110fee25dc4b8892122ae465c6c286970d3e2b84609825b076e2e14101456b8a5a17c41e481cd0a4e030c2fd87b3061e15ac941871d12ee24846da9197190a1a7c64185ad87be4baa2b5cc1522ba30422b3c0c31012202c0bc852d039a149430892f28a5b169c0e685270a52030c2fd87b3061e28ec51c8c750e2245743fb8c7112ee25ec4908823232e1a5c34f931b18e62bc4b6f9531079e59aa243c1df04510dde22292be84071f0439f868f0ce24ec41ee96a4839b1ecc0e684870dba1fdc4bb8903061e31bc47d96130a9615241bb85ed12421f3434b87d106f2116c08c897b10461924323936b018617ec3e3880b02f2171474b95310bee080c2968417092a17d432383df02ea4bac73081c107a20344592452d91aa236c46e88570ad5080e1b783c90692080c8b48dff06b60f7c73043778f661b743fb897712421f343e8837706f2116c203811912f6208c4b891d512f223ac32486e726d6030c2fd87c7101620240bc85c51d2e14b45ce89cf0ace13f431796e10945159e20b8b7d11b617c442b8b97023e058cad9452d8d2e0dbc32383c9069239241db852d0f524c6c8a4834d15f22bdc37787270f2a1a3c57093b109fa4c8c2fb86288a5b1a5c3238a3f19061cfc3e0868f27624c8c2fb94ac890f07349b587b3061e030c2fd895f12ba21d448a892912ee24044b388f70fee584c36f880b02f214b42f691fd2a6217dc404887511ee152c08c895d12ce1f441b7895f12ee1fdc388928307be56c42438ba52d1a2e0a243c95f12ee1fdc38687fb07624a0c6378349007e38ac388933d193e121c613452d92be25dc3fb871122564a0c6378809190a292c5248c1515f2545c5ce452ba9b221a2101c73f0f8259c4347842f2762159c2fb9322839b030c2d38c1c818717ec101852714a22954b57852b0a5a149406187b30f8e0c3c0e6936b17420f244428c1925061c744bc897712e2224449091570fa21f341bc96a30d2e321c39086c90f522bf4338963704b60edcb6f81e7023e0e741ad828b109a02344198816840716b4061874b0bf61ecc1878c6f0d8e4dac10188430c8e1b7432487f712ee23ec48189210a9615243e887cd08b60ddc35988d306f2239442a856b823e03e4219856a90871ecc2fd80c30b5a0c3c63786c726d6080c4af897725061fdc61596810e1a38aa101cc19190e) (ReplayFast.packedGroup 6 0x4afc1fe8030a65f0c6413883aea63b12542fa52d783e23772958c9cf0f2a50e4661527f87b2514c39482670fea4d6a8a8c3d722a1495e04b8030a43b1fcca7a521b8f6a191c18791e50a4a14bc64d8cc3091a18442f5816123e745ec3ff51e5861e21d48f251e7ac36330c2cd8c92a3c3040c01f803d069d47462889492a2f747441ce51738c4a43e289fc729266d4206428881b00b2047a6e2c3df2d49080e24182029b531ecc34d90812b1521fe11a82e9114221fc4168961801207ca4a9c4110d5619723d4c3cd1b5116964a988048207487408143bd8e5659da13cd1d12271040e1de8279181a16941e680b702061ea49878b4512c231acac3896fa63a4b524b0c3cd016e251c3d3c1e716a916961de8aef077a1ea4081921b0b4a31ac8f08bd3076e44e44bb89210f4e2d141e482fb12c11e9e3d483bd23c22f4c1db95a52271197e4bc92d48b4b0ef42d2825b04b22f4c9898b448b4b1ea490d8103077a1e9c32f8279181a25bc1db85a517a525be38b913912f2493c44889230cba569c3ad8407014621ee27d96868f4f0b8c1728b4507924c4c5e983b7227225dc49089608cbf0ef413c8c0d0f521c5c081921b0e4631ac32f8bd3076e44e44bc89771246248443d8b450f4e0b8c1e489618f661f3c1b795bc8f4f0ef490d8279181a1c8c63587a90cbe2f4c1db913912f2248c12d871702061e9c3c587550eb61cc427d8c672c0617cc62c943723ce311243dd5872c55197e1de921b04f230343918c6b0f52169698996891689125e5e983b715dd09e624b881304f1125e1de810324361e9c3c58c59250625dc49085ff188a479c63387af077a486c0818c59250625dc49085ff188a125c3d48979249e1e2c3d384950cbe079c2d286190bea1f343108627206117fe3d8896e8b4b45041e485f50c1644f42ff818d18ce0d241b792b0892f1ea41de928312f223ac38b878b092e588c63c8c4e892f1ea41de8103250625e4927865f04f2125c2d2887b0792425c3b6909c90f7028c0f383b105060a9457745a584f20ef408187a9250625e4927865f07e21dbc3b9830121d20a0c57744978146040c3d483bd250625e4927865f03ce0b8c24b42798f520ef438b810318d609e462c928309fa25e492788eb1246197c3ad8b9703ce0b8c051849784fe4d3457742798f520ef46358dc525aa25e44bb892104f21cc46338961188a561c5a287a924360ef43d8931317a60c3c63785ef26e109e61de87a924361c5c4918103249e1974207865f127e28d45188645063e1d543a980e7046a125c376827910f621f446e88290b4a3114aab89612c02319a2d2c7b10b4a1f326e2c3bd243631ac3d4878b227e4b544b891d512ee24844bc89230e2e040c6e28c450c0a258463387af0e6251b26e2cc4f08f631ac3d8937124ae177c2fb8161280651b4ac38b4492c3486c3d991f284f308d413c81d503e522c60ed82748d67581c32e46ad8986066426343bd8f52040c38b921b077a1fdc4bc924f2382079cb0d897712421f541b788fb0f9a1de4a94854a8d2759b44ba460392ee4a0a1dec81324361e341de80c3139e2ffa1dec7a90d5a1ea4b0687a90206247490d893d077a180cafc878d0f664b5c3e780c306ae58744e78dc5265e2f2a301c7a90e2e486cb0d87f712ee24843d99422877b486c35986930f66040c98983bd07ae180c5a646b38f52486c08189610d5b4dac4b342878b3a4a4a081d21b0f521aa40818287186a1a6c6678c6b0d2e5a04b5f41038f520a1c90d86b311625acc96a897123aa0c7c081847b0d2e4d3c62291fd10263162081c6ad0d561a5c29492832d0225dc47d961302064d3c52a48b18d5a1a6c355831f18622aa45528c670207104c294871725062eb44bc8977249e23ac47d96552aee4d4ca568549020603840a5927e8d670a1c3d4871724361a6c3c586b3186232a46338413116232f4b0d87f72ce225dc64688fb124255c4b58848d0c16178a458c7a924361a6c359917b19511ace35988b122f60a1cb59869724361ea49a7968118ed22c6359917b189d1ace3599173189d1ace14396b324361ea438b81790fee25dc490841311f655c41e496b086b31c24261428791621ea490d869b0d521a5c3c295ef050e333c6568cc125aa25dc48187410d664d3c217938119210a1e90d95ef11621ea434d8697050e313c65480c317ce4c4c1ac8b50850f1ea490d869b0d2e1e141438c6718b21cdc346842f2d710a1e90d87a90e2e1a6c34b961b0a521fdc4bc8977112223ec2a484070cb61c8c3c487870e76143cabc88430eea095c051829105c636741438b1a86b30d649a78c76ad734b544bb890327024d3c62255ef902657bc90d87a90d521a5c63596b916d60d64b5fd34f19215ae69898b08abdf1ea490d869b0d52204c6674b0981862ffa349c0c317b90d663d4871724360d6434b8b0886b30ac41e4852724361ec42ce87a90f0a4b54637897711f6240c49095ef2b7604641b7834906b24ec434952b7a56e1fe2b59d21d181a486c58396a381862f2a2d6c61d0b595a3e3d99196ad131aa439982e523612c1e1eb96528bff4d3ca1485ff160d5a062ce967188264a0c9619292abf357e4b36d23f250559ae14580df050958deb1b862d01c60374144563781ce0384144562781ca071c9248504ac37169c0bc524b829e0394925560d92ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa46d456038e061e7cb015391a7222dea632c64d0c9e11cc6324da98c9e194c12982250d2e1be4381879f0c9a1b3c36a921b08ea0fbc1f9881307d20e9c16c8da92dda467c0f38b551996317463056ed96422b7c0618aee9b53193432791c32c020edc5fa8b3513de30046d48bd2ad473034b518c36adcf0944ab856e18c9a194c99d56bf9bc6339424e8ddea477366413e8da4a2ff45fc91d519f8e061bc48cf517f87720edc5bd49e98df21c043cf86f116f627a48bf8acead7b33bc71e849d1c89490638b9240ad73270c4e39572ad6733846cc827f1b1d5ac64d489a52ae50d06104834105554ade95b87cead030adc6c9567792ee44eab38c4752ae159b612191c499d738346eb827f19d5595611b823b1ba9594611d80e305e1593e01f87030de20aac0ff80f1010d58e632786510af6112ab15cdd30cb637e2b14c71d0ff9588e89d93f515bd581e633869b18d9580eab983aca93b52746c75601a97e3692af7c79f23c21c0c32686f10ca61e241e4834b27fe4cdc8dc80ad0555567e326864f2b3d307e3cf8789183d575601b8237284d157638086f10ab9508e3298651284556d6399873116cd567e5dc95518d322efaa94c3c70411539e18683b50661537669885471c25514603f807d0da54da63279368a847060c8fb537d8bf2328a9b4d3690d521a6466853698c9a193cada8cca852b193432982952677092410452f99b9e53746cc52bb9bce196c7384b539b6233cc6bf80dd028e2d4a958c2ab25274ffc05691b8a5233784742865b1cd51ebe08694e68cff1ebc34d92bb0cfd49fe195832d20ad470e8e181a2a4b3096492c521b88e655c2909cbc517721a6c5df51f181ba47960a381c6a38705e462c51a988e2484a8aec179034545060b981ba9d731bbc75c501782f228726e2c7290d763daa669c46f2acd3336b0d87d0998f2e8c3ff4cbb8e3a1a7ca15928299571d1424184f899371cec029804d090647c239fc73f0f8258b2647c06d00e2172a63fc73b091a184c2774c33a5162f9a457c8af06692c7602780530b2d2abe6198b1d0bee0f5c5574c69a52202f2619cbff163b0f7c58e4bfd82ea46d25e0c621202d2c760ba85f726d21e4c97c45a5830e57543ca87a10b492abe5ff8ab51562510a556c0532aa117ae24184b507fa13ca2eed64707e905f60be96e7193505f60be8cab02ea05f465585dd091a17ac3c98dc48bbb05f43088caa8627437c7af854721d505f664d817d0bf2334c4398c8e82fb326c30f8313178231fc58e8815079631a41da8bfd04ce0f641d383ab0f3e058465d85dd123225ec55683cb07b2099c1d583a7022605ec557945300621e843c687f725aa4a0c3868cc7186649fc21080b702fa1014263846528a131a663487fa98ff0c4c63f8bc099870584b7d4c6998d225da63fd13b12ee334c634c3df0c3a4bac666952d191e147e185852f2bed0c4e28f8b1d0e3e31fc5fe831319a60f648ae816118d131fe669851f163a1d1c1e783b70ff625dc30e92eb199a191cb3f952d0f5a323c2978b69861e257a28fccd3079a147c9a1861d07be4bac6668b6918fe085c1fa92fb211131fe5b48ccd22ca085c30e90888a3f31fc0b0851f17fa4d0c1e88b68997711e423d8c330e8a46b263fcc7f18d346a499d8c689937326c0d14c7f955e2ab438b871d18fd0afe39a82be996b25e49414c9b9016334a63fd629198d315e2419638984311942254b57861a45ba0d1ccc30346326cb468b568927040c3f987010926593a5abcb5718412fb63f996510bd52d5e66181a319364a0c4bb8b5718ae330c0d18c9b0c2a4ac45f6852707be4bac65d8baf861e57da5abd1f518fd0d9e3db8366961714a44af4a79891e033427c48c38c8a5af22aec0af0995129e3228717238644e20d1c4a70346330c4619422894f4ac45f68b0b076e330c1878c570a5246544bb93190b5a32ea0d1c1a316ae30842ae8cc28347174425381a31841129e53c8a77094d2d5e9588bed14f229dc1db83b516162ebc253ccc32a2e129c65a455da5622fb45ab83b7076a2c2c2ae8bae96af2d5c4398c7e96af14bc9588bed11864df20d1c4950bea068a2aec71d08f60f345ab88ed14f229dc2538cb5240e081498d9529080e11bc09584a523465a0a253c3df25622fb4439967f18fe1eb4297830f18dd068e1e68c5716ae23fc48c84952436437ca9a90e1094e028c2ae9141193614a4ae9854d02c2068a2aec4a701462d5c47f8c7f0a4e153408c81a4894f393c38e8b5711fe23b49588bed26a6326c8a08c7f0a4e4a4c2ae91e48943129c36f84a0aae3193c32686d4aa530f2c102920726360d240e6846f0702021c8d194f581660a9290dc4070826481c65a4cbfa50648fc9aa4b57a5622fb45ab83b716160ed45d7897b14f229dc65f8c212a2e4b5465a4cbf92f64a0a5abd52916ae53d4585921b197e25ec9588bed227255ac65a8a39175d54a646292b124be2fb2a7ac97b2329524e38887f8a437202466148c3879e4ac45f6861d25d620241e88cbf16ae4d0c585825b076e1c541e7952d18fe4ac45f6921b19750afe1e8925f042e230c15f5423a5622fb45d7942316165034463897d2275508e9588bed101232fc3888baf2b024d0c5ab536b861a4d241da96eca69b094c1c65337849a082295fd3eb07520eac3c6879506361bdc37f82732b3e) (ReplayFast.packedGroup 6 0xb6e37c87030c9e45a49c682d88577193c3298e63045215ac13c83cf0e0619348c291e9242e0d741ad8d51126237b41598b6713822d844e282bb1cc6193c32982290e0609e41e79185242e0d6c1ae8d5123d2013c49882b305b637d215dc23b0f3e1e241a38d2f2486364c0a4869d0d324a82159cded04f20f3c2b587910f3a1e7c326878907a20acc15d82b917ea34440d381b51aea2fb470483f517ce0ec41cf493183ce09e4326864f2dc20c044f483d113de2fd44988bfea42f47a40f3870304f20f3c8c2864f0ca6398c114856b1bde5c6490b89e92dc1485e731864d0c9e1c0c13c83cf230a194c114856b1bde5c645b08b67242e38e4949d64f2e29485e3278e630ca608a42b58def2df257ba8f4c56b0f3e1e248f44e6384f20f3c2b586f90e061e7c32787891cc60b648b491e987920d2a731c279079e15ac17983f11cc547863aa91af29251aae56f864d17ea15ac329820d0d562dea731c6f90e061e7c3c48af106965b8416c4e399c6a0d6c7054df78c9a193c40888130d9d21067318daa84f321041f882789bbb193c329824304490f866ee805107c12a4e5498d9e87c31be438183e1242e37763cf959c84f309e437c870307b6453a04ec03d0ca6194404e8107006109e642083cb1bee09e4326884107922cac54b83e51bb937de32688410ca60f241064b838366045a54bcb6103e22b0a45fc64f0ca6091c112484184f222fc54b8e390ad63884420879f0f1237dc6ac8b8323c20d3408281b32372369468c8089029a459e06b8e69955202fa5c1cb8307b62caa6fbcb830ad638843cf864d0c9e194c3c4804706c2050c6fa822504520b548b391690456091c68c8e110696396c06c89e31772567c34e929e9707193c3298b831bea0f6c1144b838ad638841b983611ab206a40d98d7d1b4a346406b94ed155348a443481c69083013c0288840952f2a5c13c87030de2193c69c8aa905e60a9c8b48b8295531c0c3cf8b2b076a2aa459a4d398e061e7c8bf92a515535ae41d64a9784f215ac3cf878906962a5c16dc7890ad61e7c1a58aa92dc234e432787890ad61e7c1a5916923c21be4381960327fe2cd48dc80cf05b536a66a88d6f0cf6357a69ccaa90f1215ac3cf834b2dc2193c8b48b83076e2b0a5c1c6f90e065a9a554c7890ad61e7c1a581e70e061bc44f48aa905552ade5c1877495531e7c8f08789252527a6326864f05c60bcc1808b6116d65c5438b95b513d12a5e32791690df21c0c326865300de01344e3820905e60b6a549d47d1b2527a6a0291c0917f193c13c8b67117e0f6c71c48bf8c9e1e7c95289ef154e2aac2b587030de21e241db83b516362efc17992b08d5707c46eb439f8baa129a13cc2790c9e194c15882290c9a0e7c10b8df707d60f943558bf51526079c4988bff101e4ae460046ab9bea37b4381879f075a22fc3558ce705025ac2355cdf50ad637bc3cf864d0ca61e243558189069a0834567827d1ba522fe3cf8703075a15ac6f786f104ee533415586ab0f3e1c0c1d6856b0f1227a40c492f48d570624a61439f84f2193c5558aa713de0e7c35548419ab20d846fa46ab8c9e193466287030f3e194c8c292dd177e2c6c10692d6873f0f94b01427984f21aac12e830f0c9e194c15882290ad61cd410b91fb1bde37dc49d894107d622fc4128ded1b260e7c16180e310824fc213cc6ab061e193c3268cc50e2e56045df8a9704f25c0a54bc64f0c9a33142b5879f0f120ec43d3834a952715ac381879f0de21e246fa82a7069645fa355c697061e0ac42b587910e021c0c3cf864d0de2193c3c486ab0f8e203c3f78a932df2085c6628aa70e2e56045df83c906960d349ff81e702b64f648dc94792dbe32fc58d8c31015a475c263847123452a4e3278653045215ac6f78df7047e0fac1f28ded1b2637d4071814d076a0df48f481c68d57193c32982b1045215ac32693691a7237bc6fb823f07d60f946f68d931bea038c0a686ab15262adc6658abb0d3a36a2549c69b0d4a2a4c54b8da88d574da4326864f154a2aa46628cd10d5636a61db897e9a730ac432797130186581a2b5c64d0c9e5c2c1f483ef1cd236a4b8b83d11c7237dc2b5838b07020564a3a92131a720cbc6ee57179cd21be41f987032e160fa416c864d0c9e5c545b38b612c9f203c34d8b6c9b5339a43cf83ef0e060fa41d3864d0c9e2fd44f7869b0d3230044078bfe8ad71e7c1f7870307d20e9c37c83f32e160b6432797172e3238e4b8b82170c9e1be41f987032e160fa416c879f07de0e9ca728e691b5215ac6678383076a567a6d4c3e90c9e1be41f987032e160b643cf83ef074e5c5c10b94e52df236a43788775076e0ed458d8bbf233e1454b27571987a25392b8bce690df20fcc381970b07d20b64326864f2e2a2d9c5b0880f0d365c4aa72c9ef042e2cd2734c79f07de1c0c1f483a70df20fccb8582d91b52382c72d8e1d1cd20ad459a89c307220d8c6c694e51add5c56326864f16ce2dac34c8b60ae27334410b8b6cae235c446db456ba6d21934327817d0ad6333ab88cd930cf6373aab6c7172ada4b52b87c45b08c239bab86cddf29ee37e2b85c64f0ca65162b84c65b1bca151c696570799e633f42a38cd8ac0f1934327960718c15676ab9959cadf32aac10b89c6a917522c69456f18cb63792a6ed49d1b9d3866a6e8e189b53)) (q (ReplayFast.packedGroup 6 0x37e467980df0092532441c882d279221e473584d924f903f66d883731c46052408c80fd01c6037406b8e1319e6346c34e803b031e013426e87af298a39d46ae89e926b903f61b98e23029203f40e345ab8c9a193c115823f047639e4709877108e61b4a07ec3731c46190c436886f114612ec6ef85ab063e03f22d5c3731c46046434e8e130476052401a864d0ca6523410683531cf209dc6fc93c905d239ac15b84d91a3503f61b98e230232190c25d8ddf0d3a384c11d886d116e21ac4278149006a047c092837d000e03e407f80fd0f6620b46ae895d0b5621e44b387cc897721b445b886b10fa213c0a48035046e0cb425d811f06fa001c00980ff01fa1ecc41681f303ee21d438d892f12a50e7e3268653266e0f1ca4643738c9e0e7c1b98e131b62051c2b5886d126245ac73c493186e6384c11e8db101c6051c5a9803510ba20b443c8e2086e70dcc498884f0c9a194c54b8cf30076025c9b2818f1bbe38f41978db1028e047c07b80f92372013c6ae4a979262487c5c18a971a36022c05282772dc231946ef4a9797062a5c4988e631bbe36c40a38c4318cb0a0c8ce4b8381ba36c254bc31f28ea377c197919c86e736c46bf837319e624c490f8147299637d471c8b831c790dce6bf80fb16a60e7c498884f1b62051c08f831f28ea377c1b98a97046a08e47098c651cf10dce1cf806306e6354473c887908aa3884735885f108e13649bc8d1a86e703c401d8e6f2e1e0dcc2298e7902aa39ac129916c96a701245a94df581f624c4427811f063e0cbca3a8dde952f35fc07d8931109e36c40a3811f063e51d46ef832f1c7a2a5c5c1c3ed1c252a5e6d881471afe00d4071882d108a2a5c68d94ed056e2d4eb858df8952f00d46d8814701c620b4436803b073e04643ce879f0ca6194402680950062045c0aa84dd1cea072430f86231cde11c490d439f823200d43ce879f0ca619447368a972e1637e40248d39073e384c1178db1028e485c72e8df5056e346c026924316a600ec04a8b8300612d4e921970b1bf20e7c709822f00922a5c01a8cf31c722d4a921c39f1c265c2c6fc8035009234e41178db1028e39b454b92171cba37d415b81ad1a35486e3f585ce9beb39b46fa8a97253d485e1178049056a37d494f4e398c9a194c13b827f2716377a1cfcdb11c72346c90b8cf3011624c4b858df91a72012454b921f006a051c1cf8ddf045a20b442280bca42f0fb4329864d26ca377cb858df9126221f44278e3d065e534c13b921b012e485a90dc7010de2577c2618191242f35fc6d883af81f60eba71cc9311a72213c0268e631bbe36c40a38e39007602548dc80f7053638f48f4c32f023d0a6e38086f10536066426193849c735c2c6fc893110fa34e47318ddf19e638e48cec3ed1c7946160c98e709cc701341278931243e1934329803f28ea08249b2831f04ee33cc62194c9027e35fc3d78d5c9c730a0ca694d399cda344e0728db0952f11346894931ae1637e454b8d5d027e24c401a804910b6388441483631cba0f9c69c8e129c4335743278651089a344c1b98d511cf21154735844b1c1315444a44d5184a61fb490d4373889a1e443cf87970c9e1e247378453292a0dca689c64d0c9e35447364a97952e397468983e71c25344e69c8df9045e012401a8e091c42344c4144e2190f21fa473c4e099bf2012401a864d0c9e344c414844d10f2544c73c4d5188ba52ec73787ed2a252a5e6fc8a971bf2227c1f98e13045e354473680e705de37d6326864f0e961d4473c87e90d9d35466fc83f31c2608bc02480350c9e45ac73c88791a2620a469cc0e31b61344e0a38db0952f0ad41f98e12926308bc1198e13126239e24f4c5510c9e19442ad85651cde2fe473549c1809208cc41449318c9a193c3f494d090f31134b8784550d5758e4735469d8f3e1e2414a834d2719100e3e383e18c9a193ca6843d3889a5b9ca5d43af828e047a1cfd6e104ee02921b9c4031cd50b86071933305d10b6e06b80e31a250aee34d869902f90ace6a981051a6109e6326864f0ca609e415d82b3041a0b6c158869d07a621e443482e1075e0e7c1128ddd00ee0f845bd8bf515be1aac1b981f11baa363c2b5c0e3038d0ebe16d82b105660aec1d88d3885c31a7416d82b3057609e41e7856b0df21c0c3cf821106c60d6c17086ab1aaa069c1d7469d85b60acc15d8279079e15ac37c8703071e45fc34e821106b60b641f88e208d3b0acc15d838f22fe09e41e782db0df21c0c1cf8ddd229d0e7e16d8279079e1be438189e905b10b6e32982bb0c9a0acc10682790c9e08a41cf8dd305b60e3c1e88a9727210e7e32982bb0c9a0acc10682790ad60d6c6eb839f0c9e5be413c83cf0e061e7cb8c8217075e2a9cab942db85b6193c329822905761934159820d04f2374c1e093910d3a07c456f42db8c9e194c11482b3057609e41e787030f3e0e9c8bf94e51be90ace15d8279079e15ac3cf864f0ca64b7416d82292722270459a94e51bde0d746a882b31262374c19489e987e237d24e0c27905b6193c1e889c113d20b8c1808b6b2b6a46c24f4c27905760b6c2b583d11382193c32982291c72523438186f12339270616d864f16ce193413c83cf0f3e4b74949869d97ea0f445b042db84f20f3c15d82db0e061bc4179919c873f2a5c59543478df21c0c026805105c1) (q (ReplayFast.packedGroup 6 0x46e407b82db1acd308604a804d007646e46108e390366385271cc79d0f3e045c0ca8d669c2b13743c886f91af3201413c477188e61dc2610c095009a00ec8dc879d0f3e04bc08b80f7032a0b6e097805f00c6004c26e84d9184239fc09983f92a810ace07180e50f3a1e7c16d8e391c2a013404a803b23720acc0978e1b0322354e0ca81168567013401d809523720acc6a986431af239e4741809b109e21ac0e54e839aa6190c3cf87890f221e7426e8bed009a00ec04a91b90566046400984071c32386c25b86390be939e66a984dd0c861e7c3c487910f3a2fb430f8e1b1ceb12dc2fa4341845608f411f823906823832150c64d0c9e0a82738c0e303a139be06e809b107720eca974125ac2a0492736c64d0ca652cc9b2925486831c0c32686f10ca637541a094749cd755944144e63ae1637ea72ec0fb105d38f611e8235047637aca5b8e349a37094c894456b809e15aa621c1d10cce0ba2009c0131a36310a71cc0e301ba33a2714c14f028235926fdc04b009237ea711c14f248d388640381a29a27344c73f4c63901609e2621cc4318c5384e0a68e289bf308ac8e292549a3f039468f4c638c9a1c0400986f918c537d6629869b18a136c60d181791719310e0098c431b62377e37c8701037213ba6d8c7912cfe09e26afcea129d63a125dac64f176a357c15d86a91775337e0808cde9aff094c8c14d5f8c9e52ac5da4d5d827e4d726a8c08b294d34ee0b794e295ef04fc57b488b9116212269cc6f90e0213ca3b8c64d0c9e1dc23aec4530eb9346e23594868ee31dc49044d139d32157c6b34cf38a4e1532632c27d26cd310e326946098433a9473f85651acd1ace38b86b297073a0c5c185570ab6357a5c1ce7b0aca3592321c04f021a190a5a9c08b2a4a2a5e9ca80a493d31c0437c84f4881b119cb1c4013802639c21b9c55f22e10086206886a802700846d88013029e18ec7374013802634ec6d8819519e606346bf819706e638f24a9c7910f3a013c0298592804300840098d3b007a1c043818953009e04140d581b5237202840ca8e7092a735744f489531afd27a601080131a7600f40838171036246e472e805106c637e24a9cdb112a639c24e0c04d2649254e0a080131a76065c0ca8e3d19e60dce06e8373245a532a498c77327a922fe15c94a6917711c4a6347af82b611c42e6456b820a46e2201c1b50b250a863b686ce804339c40098d3b004206546794021804239d40098d3b080611c40ad85cf0f8e36c406e87e70fd639e4711823f029a071c434886d10b222dc150837d063e04b2201c4031cea39bc3118db08807004c69d856b1cde06340cb81951afe38f46d88cf3029e100a04ec04d01391aae3278651184115ae01080131a761e443ce847102b6171c58e8db1002634ec0ca8cf302b611c42e38551031a35fc2e7803d0f3e1e2406e91711aba04148c79279032e46a471e83851c460d2c0a68249294a0a047094021804239b473a86251b6100866d88e6d002634ec07280211afe15ac0a68e23296e377c0cb8195039638f4679886b050616ae90f94c88ad700846bf80131a76065c0ca8e3d19e6100ea52837384ee0a0c1408ddf2dc2384a150c0131a7603dc0828d5d13d2526a07ec5b52c3616ea010c013031a34ea009c01306e6388c08c823b046e384c34e8dde802700841b98e230292004c6ae80f9080633cc150811f1a7203f2150c3731c461934329831f065a0cac6ef8e3d05420832201c0131aba03e40108e6d06e6388c0a4864d01c203f408f831f065a377c1a983611bf103f602383731c46052401a885323d652ec1b088bf1bf1004e0108e6d06e6388c0a48035009e03f420188531a2615ac68d8045105221f42d58ddf065a53f408f8d7f01ee004c0f9864319e60a0c8c28e3c8c87194c328803b24ad16ae0108e6d1a2603f41b98e23029215ac68d840310a604643cf87890b560c7c1a6811f01f646146bf45ab86e6046434e8e13008a388c0a480350c9a194c1a9948d041a37e473c8277290115ae0108e6d1a26100c42980fd009e0dcc7118149006a1934329856b1c2616ac6ef803f0f5e35fc07d811f063e0cac1a9948d041a38f46fc8e7904ee0a844e08cf3243e21e22d5c40310a615ac70980211cda344c07e804f06e6388c0a48035065a53f408f8d7f000e004c3d78829007621f4679827f03e515ae1b98e2302321a746ef94fd034e35fa201c0211a72100a25dc24305964712201c0211cda03f41b98e23029200d43c886f90de21e248f5804b009201147358df91a36100c042846708d247147378e790fde0b2c3e58e130eea1d440be4403806a008473680fd06e6388c0a491eb008a346c0258e6b2c7213a47378e750c4201246fc83731c460524321864d08060d4c6ef84bb03a236c2201c1190f3e193c3c49169069d03f6226845d08a21aac73740219b6203f46bf80fb06e6388c010831f02321e7c3c4834f0292047c427886b0d3a15aa010c0fd1afe03ec1b98e230292008408f884f10d636c4201856b8ad6384a201c37302321a7407e8d7f01f6388c0a48021023e215445d8853110216ac327837d0806377473c970d0ee61aa4a544879811a037c052402181fa35fc1b98e230b56052408c80350f221e743cf87970c9a194c3c4832d0656377c71e803f0d3a5234010820d06a60a847098e7904ee) (ReplayFast.packedGroup 6 0x3af402a800b008a3bec0248f89048e198c3328fb51f0212744c7827f1f2203ac18344af80ba3af47dc8a0b093a4e747da448785d6017475e80491f123ee481482d51f023f0c1478a8b1416196c02d84271f690bae02e8ebd001601247c48fb90e561c9439482d51f860bac232805b1f7a0a3c50542eb80161ca439580451df63ee42138fb5053a3ee40248f8900161c9439482d51f861cac02e8ebd051e1274505405d8016011477d80491f123ee426c8fbd00ba1cac15187250e523e0416a8fc3051e164454542d5848e11a434486d280bb011477d800b0dee1bbc6b68d6b270a12bc7e0405b88ca118c7de849d1f6901560228efb00923e2416a8fb105963e441588055000e001402b805900ba016c24391691f020bac13b868b1f520a94174887f113a0cbc4318f3d03123dbc1c881668d170f2c175c0491f12121c8b48f81008a3bec1658f9105d609fc13e8ebd1f5206647e042eb85d6121c0228efb00923e2416a800b0dde3ee44cd899d134e201465887c31342460434f8fc285d701247c4848722d23e040228efb05963e44158800b0dea001402b805b1ada35ac3a595890e464e1475e827f05d5121e0248f89008a3bec1658f9100161bd47dc8d6d1ad61a247e184872b121c8c3909029270a3e0475e827f132a164632d84f79f6a13ae2318426890f3ee40248f890d123f0c0228efb05aa4bac1658f9115661d4414ec4d91f79002e0228efb00923e247dc8d6d1ad60a7416881df090e0882004c05500160024003800500ae0cbc84093a6851f0a3c3a88f90890f3ee40248f89090e1a247e180451df61a2c27584d91f7a090c7c887750ea236e455944879f7201247c4829d1ada011477d8d6b090e0b4214ec0451df601247c48fb91ada35ac16982d0851f01247c480451df635ac6b68fb9051e365c168428f8e9601247c480451df60b2c12180eb060e0a3c1f98f9a851f0a7c75e80451df609dc002805700b64ea47dc80091ada35ac13b829d05a20a3c14684f6853b09dc14e829909ef3ea47c0832903e50fb69cc94fc87cf0cb47b042cf8d2e0ace3db878283eb1c64a0d405f813a352c0fa809d00be06546e34295958a0ed4569405f83ea027402f81911b8d017e0fa809d00be004c203879d0f3e19343298117052a34a468680f901b603646dd8d9926ca1dc46ee8d8f29ba364c15981991b4a0cbc08f939929ed0ace04e8dc6852b00ec3298651138107d604e81f501be366416782b3292a1aac0fa80d5013a004c203864d0c9e1dc41f38ddd1a9634346e08dcf1b265c446db83630abe36ac641949d035a0a54a5b819a87cf02746ee8a92859f0b3c0fa42b383ea0acc167c0e1013a36ea164c013080e196cb15947706c2353a159c1f501be035404e8d0d1b32137426c809d0ee212ecb888dcf1b6e01346a5847101a6004c20387910f3a19343278dcb0b2e15946418a45293a4844124869d02b646a20fac09d19c1074e42c8132813b018c00980dd01ae0acc0e994b919ae1dc425d8d0519ce136467a83f90cf607d466d809d19ba0404164843527b6526a164c4d919ea159426e8d00813b004c26c8cf507f2027426e8cd91a02159414dd543129107d606e81d301ae335c3c886f9036606d46bc41d3856603940698013080e193432786530f1200ec9b282c91a3e0a6c6f1804d012a12ec7228dfd03a6196c74a81f507ce3604167856b036634f472f832f23160d6c0da8e2527963a421f3c6530c9a4d946f18013080e1c0437894711a7a534c13b95ad01710b3e07282c91ac20acc00986530c9a4d946f181d30cb63a541288d1f009a00ec04a91b901a61e743cf8117059e216443481cb024e06540438475291d0b3e07282c90026194c159864d26ca378c0e9865b1d2a347c026803b012a46e407b84bb1bfa017c3278651026615441b195391bbe397a0fac0e50592004c32982b30c9a4d946f18d1f097637f4026803b012a46e407b84070536017c440885303ea35841b183611cbe0f9c71241f59c8a00ec0fa41d381ca194c159864d26ca0b246f18d1f097637f4026803b012a46e407b8013080e0a6c722805f059e397c0e9888110a60d8c6b081f58ad647a469e41d383a60184a7b83b903e90b3e15983e7059203941598d1f097637f4009840705363914329864d26ca378c3cf864f0f1238941a5832917660d6c10b8e5f059e2c8a16dc06300c2220c46994f706ea1ad2164c0d705b6164415986530c9a4d94687803b0df21c0427c82c92a1600ec16d8653056619349b280d71a1e164416486431a3a004c3b88d270cb61c0c3cf864f09ee5c2c1f68d111a320eb4a80867b11be27bc43e94f707663df227bc0d705b6348400982b30ee2349c329864d26ca343c32d879f0f12345427b8d07032a348a164c0d71a3a004c15987711a4e196c3c8879d0c9a193c3298d09150e01c42388d210b26157c641867b1a220b2469d81ba950f035c684801305661dc4693865b0c9a193c5438d21292a157c641867b1bba3442543c0d71a12004c32d82b301a619343278ddd1a2219ec543921106c234522c8c2b301ae0b6c3c8879d0d56119426a8d231842164431c877327a1308606b82b305b6004c3b88d270ca619349b28d0f0cb6119426a8d231a4a58e469086231a42004c6108547032a341a610c64d0c7a314216dcc2103220134321803b012a)))) (q (q (ReplayFast.packedGroup 6 0x248401e836f00ee006400d822124be1ecc4dd87ce8083164400c925f137d00fe01f92d5007500fe4e0859113ea1ecc00c89ad13f200f41b780770036088401d87170c8a25e44bb924f127e24844af958b13de57c434b865d0fa6150c4f5403d803a00f401f925a8077270400c803b135a010400e89ed240e262c01f93dd0e4227cc17287330206325c33a403b803a006403a8073007a00ec00d803f008201dc03c87bb084e481c90a83c7139208841a4894705c60f441b783832b1a2a24af88733116a2a12213c42713261f044cf80c313211f0600e830f007e010408186750d2e270400c89870d762562213c427076e1eec413925e8f7700740818019007e01044db93dd0cea481c3908985142e0edc00c830f138601dc03c96c112e2455c1cb83cf100e59a436b4427803a00fc020870d27ba109a3b1cf01057a3fba2c8d25d00390a3e38484c6803b26ac147801d156216444fc956b003200744e1859113f226ac4b8915707a24d222c8c28f003a2ac438889ab0032270c39987630b2229f43dd89a51342284494184fd2add1eee388801913861ccc89d958512f22a5449187570eaa13f434b89d114211d8e00c89c305c60b944c789a48b23007400c89c3135601d4039803b008201dc03c85911422143424189a1098e269439383b904b244ecac192148b23007401e803b078226540cd8a332b2a299a00ec61d0b2200743a289ab0e221d8c1ef8019196226fc0bf89f48ec726ac1478019007e010403b807923a60f8c30d85a50f0a1eb43e087bb149a299436b8aa3137e14bc33a86470616085c4ae8a8f127646ea2c8c7450b2218748e986638f2a273a2c8c7c7003a26ac1478075007a00fc020807700f20e341ef967f2cd21e143d686d70cea1d8c33183750e221644a0042eb8e2205fe1e89580803b0074147880702fa26ac03a807700f20f7c439880b071a292453985cd06ea168485e401d851e0f3ca968a49003a00644de82b5100e05f44d58075003601dc03c880b04420e3453985cd06ea488483b401d87be202c01f80412cfe1e143dd8079051e01dc3e086d70cea0074a96844b02fe26ac3a282eb0c22123427787f709f625e44bb8923124226c40be8a89141655f24d8c0190eae1d6c3998663137d0bae1478019136226d453082eb14ca56a452f49b1943a0a3c3fb897712e247544d8817d14922a245059436936326ac14789b12362198c6048a4d15460c2cb2649b180321b9439991fd136122d63db88b49357279440589d3100e277c14789dd003226ac1ef966913b2476c4e546738a5e177a147c80f0ce60f04404828e937700644e186970d3657c44dd4673901e19cc4048ab88ce719cc40489e48ce7202401d803f128e26941dc8019138601d4039801b007e01dc03c8221071a0dd4823907303e2085c90a8673154d287680b8a76857f097415f46639416198a50bc01904ba096c4c243e787ce42e41978f5694171aa434d8a9c87cf0ca41f349d1807e0104b0749c9879657a24e0c3c1007a00ec0b9819a934300ec01f8267077e51324cec3cb0549266e4108c0e8ce71c843394995807a00ec2f781a4930f00f401f83b124d2261a339c03f008219ca4c7c3c52bd1233e185934a913b104c3c1487f8f4a19d23e1c57b0b8d1e0e89d923f226d1d960238af68ec7288c06189ec8b2316447ab46d387925aa2345c1f116a919be27e942a8cc71a7c5424591865e0cb495b44f78e4219da259c5a10f621f420bfc70d0e2e1c44af28a8880b71c7495140559fce0cbc80040198032201c51984b313ca006402a84f7152a016c53385910bde59041dc816102fe27e4186825b261649922c8c1f10e3e0ee45198075007a00fc03c87ff12f2493c89b9339142217c47a585472d9a171c82f405b80aa07c438f83b90076010429487ff12f2493c41993390d2e2844421805b269e294c18587b918dd13de4f280550e3e0ee413b801b007e010433787a52c7a19d455887270d2e1aec5088aa70e621ffc4bc89230e3e1d4c27e881114f901564d283cb00a912ce92e8018895f49c4819401998f6006414743dd8a8e41521aac0d102da481200ccc7b00320d544fa880902fa0c3c1ee92ef149a303c29389772bee59a45514355901231ec00c8355018627ca1aacc7b0032307463d8355090f25dc60743558032169c490968f0d2e1aa43d987d1007e0104061837513da233c4e4401980ea01e4517880b1012173c50e8a2b181e25dc4b8915713d612bc1ee801906aa0f2c4c84355861e096c1cb83552cd2289a00cc30f095e01d400c80551322096c1cb92ef0276285c2d0848706ba3e92257c03b007e0ec41db942d1321121e3d989210fa216849778a16884f1c5c38f899285d727441ba8a6485ab18ec2e7428f94662ae406189f880bb022c06a8a972725016e5588699154d015617995e8801701240228fb91f123bec005805500ba3af4175805b0e461c9c81482d51f023f0c14e8f9104fe26744ca828f0cb63ef42598fb4853b03acb5b405b80163ee402d872109ee0a747de80491f120bac005805b0e4240a47c0805d1d7a12744c78a0504fe196c7c887651f850a760248f8905d6002c02d872120523e0402e8ebd1f7211943b58763084e3e447e18fb504fe196c4ca405b808a3bec7dc829d00ba3af47dc84871f860a3c505805b095d121e24382eb00ba) (ReplayFast.packedGroup 6 0x1632120c47b28764a0a111c24104452b1604c80b8957309a4056817124dd2a96239852295431a1c8b44a9b92d213ca541c2e52b9129b605b95eb2599297624284048fb31f644534a438e4e1fd438591ad04e629ec0184a3f806600dc01c80351e963adc25e8f46944b3b84764867b1dd524ae01980391255281e38b8660909700dc01a884a93af25dc3ff48278e2e209c89c49b981de0c1a453c1092b711ade35b890f114d265e4cb860391f6180a4cbc039006a33ca4c0c037006a0ed4b6b492b89fa1282425c8fb1156584c3c08334904f48fc42546c5806600e4362892b140e1c744138ac514b9209e512848d1256281c38e86c5104e2a6c39d8033006e00e401a87ff12f225dc92788eb112223ec4558661094212942a68cf3150613ec375878114860a2c19a860b132e275c2779535240d24ae4138a9b0a1e260452e892b0e3e4f3c4cb492b944a209c54d873b0072004c4c08a5d147e095c3628033006e00d43ff897912ee25c444888fb22ae0a2c2a68cf3132e1e04521892b227a57f44f74981944a1b14294961311f65892362c82715361cec01c80130d8a29745128981132e29b450391c913de0ed44dc89d694db14a4b0988fd11d627fe01980390e3a4d4a4dcc3010e76143c05b87a909c6210c4078faa930328943628a5d0a52584c47d89772255212e01b80390cc11b1651286c51096265a362c827153600e40098037125627bc1da89d72ada2a0c98d86c501862a82425c3b7077227bc4eb969107b22a92413c827140e2894941897711f625e44758827140e260452e8033007200d42a684a10a4a13f44ff8a6c904f1c443a58af713de209c569899710960ed455c89d6909700e4009874b15ee27bc4138a5d0fe61c445698997109626e4591d5a529252b4e0198037076e2b4a57bcaf712f2303a57bc9231122493c24187110072004c01b866115061c9c13689b90e662bdc4cb93090e221d5c27d8a2516464f3c52e4b238a52584c9618c0e95ef00cc01b929c93031c4401980391645209e54d87111302209c57b49818e2200cc01c8981140e2c8e23d84a511d632d257bca9b0e2200cc01b925f13724d0c4cb8ad384b60a2c448897923292b1623d87fd236612924c0c981006e00e41da83b713ae265c53c956d15052ae64c08a7915061c5c01c80370cc224744bb8a5d0be25a146078a9a937f0ae44df4ab7a9a60cbc44088531341006600c8d3a8ad700642b54ab3803246a2558c0192c052ab600c9422954f006495f44938032124a551c01915591b2600c86c8953b00646d74a97803259f254ac019264d2a3e00c94428b2b00642ca44478032111a544c01922852a1e00c95c28a37006428d45e58032179229fc0190a7d2a1600c944094fb0064aba4a798032545a4a8c01912a129de00c921094e7006489341838032060a433c01910cd299e00c93f894cb00649fe4a61803246fa52fc01926b5294e00c9154949b006493d4a4980324a32522c01924ed28ce00c927c945f006493c4a2b8032468a513c019241d288e00c91cc943b00648de4a17803246e2368c0190da1284600c9176941700648be49f9803245b2018c0190061021e00c808693eb08bc11d907493e70a0413e8ec492cb55f4a09896493db04dc0e149eb803211c490149e588ba492a3aec04b0eb9277eb84801293bb0ed45ab427b8dc209ea2cbc6190b2d09b63fa826c93b3120c8e849d38e3231d24e8c71928310d9e1e8836693970ecca5049c98e32573a4d0c13f1341270e07d94bc9383113ca9d403d88ce00f214ec2cb053900261418008937f035ca7645a587c616924dec53917d524d639189349377040c97a49b782064ffa1a5c10306950d460818350869b040c1a647ab82061eaa005c047001519a60818668877f0c041df958e8bd30f342f449b58e62469a4d8d61b1871105601c8414935b317c00949ab87fa4eca4d2d57b0c4a48aa4d0c0f9023d267e00c829726ca025caef8191264d265624e87ce93270bccade49918dde1bd4279498f893a4082431c14f029a1f421a7c95b283a25d20b3c103069d000e0a6809301ae4fc41c8886923da218c00181669317489c07e49878fc61f6c9a04879850221e24c2c01922c1238e00c8bd6908f11b4a3194612a6a0ff4a8a857b225a1b3439391c72ab910c60198e6a8023211c47180bd002210c24acc65b0a8e2e3a498c3f9089e106245ac24b068650f49ef46d780fe01f436b459780321d243e284490d2a578453c821f239a49ec09c85968fa711c449847cf81ba54ba3e0c2b9056e421a3ddcf131e1a0ad479046d38e4a0aac15286ff03ce2ada33ac71504b20b94142465d98c21c6c13b838f0cba20cc48e89772c451976630871b04ee0e3c51a96230766096c18681f10e3625e44bb8971249e22444559157226e0a14b3594e7066a0e7422d823b029239722c8c0d901be3ad22a1c1450286433a213c03726ad082eb0d915d0b362f6a03cc145026501de15282ab03b6082a03ac7432b8e01cea2a95be80830064027923c807f036c060403d8af65194016844a80773cb415e908c803b4a64ad9401b80660374a8d4019803a040c00c83090da5006601f8019076e006a00cc019007e030c01e80411321006601f803d0b2200ec38b8019137e09741e8916f076e267c020c3f31391006e01f803b227225c48ab804112ee)) (q (ReplayFast.packedGroup 6 0x11843b24ce387062052554caa90179327e0a0814f1e7531c60a380f92a4504960a3812497af043409d48b988c222e242ec14d07be071c40a886d0f8e4cc242dd21f000a02923e7c0f10a451c163918c70855f1ca40e9c7a5229104ce3f9861f0e0a074c09982af0c4618947c08e891a7e06540c6846702b617d42e38cf91b0612542a8857b0f9e358c41c810110ba526a157c13303a61c143f9861f1d26351c07286271d3e3a9c233815b031a3d840ca94c71b1617d42e38d030fce1fac24a857b1d5a38cc3e7800b029a3b1441c413383a61c1430f813310b63a4c31382af1d3d216e30f86230c4a3a24157c46702d31fac95a413383a604cc71986251c4d04ce0e9861f026605a43128f8110b606640c982ae90b704643f987f10f36391c1a6832b1a110abe3128cf901ba1fcc30f8f811b060abc3e1d31d2a5d0abe0a3922c82d304cc0e98147006a1c1430f8e9301ca189c74f8ea708ce05a40cc81931a06362c15788390b8a171c3f381571d5a002c76242af932a2f5c64f8e7682d303940a380351cae0cac0e3952310da001c07c8ec51ada3ab43f38f908267074c0a387050aa20abc74980e50c4e3a7c753857b1ada03e40998e570656548a099c0f9028e06640c98d031b160234099816910b6487c427899517ae466c09042af8aa21fcc30f86230c4a3e04744857b1ac6364c6ae885b0656487c7238199032633e46c185f501ba55320e9c7050fe61fc43cd861f1b7a37346e18dc9055e074c07080e719c6366c0c8819503320fcc6b98d2b1b4e0d346d089c30656213442c8d090aa215ec4a48d4c855f119c09e82af0f863532157c143027e36847be8d2a83a7119c0e98d4d0af6055c2e341d39eb2119c6de82af03a6117c6e88d198fce4e1a0e9c0471a3234ac0ca818d0b8e338c6b9855127ce04040e94d19808e00d440f88591c12171a157c0471eb236f43f9815d02b636846958035055e1f9c2fa8dd1092a117c90c87511b5a366a157c0471b7a1fc437d86f3102a36b43ba82af1aba0d842a891811b290abe01a831f065a0cac6c88da70332064c1e58ce31ae634641578db29b5b0fac1ae8dac9eb3119c3f88f6f0b9e05746d0823b047e366c7ac8dd09f23119c2bd8f8982ae17327c0c6251d1d3df63f594c69edf1f9c3f58dd1047e36827b0c0350066351c0ca8d029eb31dbc3f388149eaf40a41a542af88ae0aba7a3c6f10e02131a6e1cdcd0c42370a79ec75105e13c6e070881f24525492382c6fb0e0a13ba786c103067e1e8a77dc2972bbd3bae7758efb047a08bc83d4efb9dd6419c11990949dd708c411f823b20e13b867fa8231200d3b5e195832f209124c69e689309dab0534aea4ec982ae2a8a762c23f2c753ade2af94ff27b610da748c85929fd0b2e16588cb8486088242ad6170722215446583ba9d074c540184aa787520eac55387950dfe58b2553d1e322a62a9a4a5c25d129539e609b815e9cd71c5ca1b4e5f88d6148a72ec0d71e3538e6131864d0e521c2a712ccb7100e45746284e15879a481c98d929b227e11bc1c08a2a956701345594dfd88d64f526efc4512a3d337e0ed820697d7040422e8cdf2c362faa6e5c23f006a05249e44db98df61c142794db5806a4e8a19cc66b067210a43d14daf88be1412054c44f07f202a421988d7107d0b360ec82cd00a211bc33590292c162874a8c4d9381f2526a2dcc55f01f216e269ecd3d15b535e69d8824718412eae0408baa9ad71d246da4d4f8bc206ea69ecac106ce2c5a687c7491a1d2bd657a8ade9a7730d459b8ae3170e49646154d27810a148a692cb030bf22bf2690cbdd0bf22f9a364d5990d91347e22e85bc81d703ac0434d198cd6505a68ac4830e8213ca688c051048e021a687c0d12555336e2cc965e83bb07741064ae593e6336a28bc52f0a522b92289c5170a26021a684cbb1175217e45d04d07850633d632d83d899e701fc042830699b7414c13f8ed499b309fc76b4b1581a251ba32ecb9515de19745e94b1397de0f445ac4b11a8aa083c17b82d8961f021404085c6960b196c22d937296030c2c5bd4af587a22b0a575c52f12b92b6682890af065a3d621ecc3d91629186e18a820887b30f644058b0487b3201c58983d915d62b621ecc3d90c3654b457a461b8c362c041ec88071626202458885a11cce5b14587461b9012201c58996b512f6208c4bb892112f2248c1ec8b110c36336466d887315e9336e2fc85ff0ea25ab230dc8092d6a25c48ea86e50e5e47f430d8af499b3201c5898809267a2c443aa869f2cd22c3a575c0c315d525ce11d942689271d248a744918922124a316c62d12e61ff266bc613151d1f3610891ca8aab1ec449e8921268a19f42aa87cc83030c6c0c083a88d031cd43404cb586ea1ecc3e84cb18e2613f43ad494b8e66252a64bc52908f6104c9aa8dff192e24dc31088ed093d17762ee80b8992f104c943935499070f2c0cd45a381064bda2cfc5a30b3e47b25b8c71309fa5112563cac7076e2dc263ac3c92289317e186934a885311bc200c401085130e6127824b054930861a583150441307607c94bc89331c4c49184990dd92fae0a285bb244a01e25ebc0e12a5d2ece3948f6a971f00d40a380e3103d2d5e0ad953295ef04042ad813295a70354915955a87331e041cc43258c8a0cbc19295d10cc110ae275842b2cde) (q (ReplayFast.packedGroup 6 0x468e28c8086a33b1c8cb4d4385870a021a8cdc4430405463635d82aea3171c5c1ec5189977e47ec595517b84b60c348bd91949adf004c20394bb1b9e3a54682954f1add4616388956f292545f635685f4a2ef114414d4c05834605e460249a5812626928bac625039144f689e85f4862f237421a4117862e045a008c9490022217a8b6c86b23e145ae080949a97f7120c5fd5161a78221ba8aac2e515bd453e06b81c8934b03944d249e58c4e2792114d2fb045102ae06f80aa9ac7053c6b14b01861e2c0257bc14f15ed2a0e38a8a829eeb0f2c4c94d399a7227a2778c23b1de1327e0a38c9e8fa711acaaf422d845a3dd2101c73b04051b3631f87d284031b3410045a58c2a16924dec48b13792e5e38c92c88e271c4c5cb4123806a048a218c0dd086132ee3988cba952f1f1454b514980960114794504b8096412a8a1c3e510093c0e15c82e981b2030491882e88f831d647688f130f823ff277acef51e053d5630c84f09e6747940e3814d1ea9372e434886d2452030478c8eed1e66372c794513f90d247927c3c35d06b63e1a7c8cf911ef144e678395271d8520ee070883aa25b2c341728b589f2b1d247ca512781ae038c789511d9a4a2c3286ad04d2186434c86a865b185143a681884af1851437688d8ee9093a444a864cb6d07a23002614cc8726fa32da612cc2518513d2e33381ce9cd305340a08f989a8f1d6479890ad1dd2434c818814d1cd134560a08f1e84534ec4114831506950c76a8e831d03c60a9a617cd1509812a6e1248a9a97673d7c7aa83291e95263e4c78ec297033c84a938ede96ff2dfc34c8b8095f7123cab4420184022eca0f0c0532a1e11140f04a9b8c36083a260c48315f62a6c2604c29985e30a23accd470eb1430623d801ca17711c426050af92a20d4284fc5f30b8919b666f866d0e153abe75791eca12b05742e35081862a2a5430d507b8796069283cc1df0441356e2418d5aa0ef5a046864d4781c6351a839c72b0555360e05a81a0964b2c946c1507180e201b42e650679ef23fd41b09006a0cb08ec8f6504588e2148a3e0c08b15511b0e36180868f771f043dd9045213d416624684830be9414e7dd90c906c2423204bc09701710a3e37b828ea0a317842fa504f898606547a3448989120282825c0471f6d130e37887010985412637887010995186e30d834c9d07514c0c08e828c37186c1a45045857a41b278bc79f0f3a3c5a81dc2650da140d64a8834ca02f201c40585c49a9b011c6a64ff1862a059a7f4c15717ad3cee22d90c09e073c0c79d903b047242527b7cf6f20553f9e0ae838c9f8702149eb4fbd84a203aa7dcc24901d51f063e087ba9a73520c69c4eff856a0ae477f4fb59f760d748644fb1829a4632156c6f10e060ab27d6c291053e1c2a7d5c3df037d36de37887030555369e37a92fe8ddf1bbcb5d4c258d521a7c612413f9b4e04fa054c0132e2234346dd8db7015233827d4c6450c8e3312151c1db04190a4e15182929f3b414c874865b21b93e5616e870909e53d0601a8f3f828e47b202ac0551e7e3d041948f429e9347948c4809a9e6b3d2479a8f5b065a414a7a9c3cb14560fd27a4cf3506560ca47a443e787ce416279ad04b1ea60cbc8584f0187960fd2708d467276e3c02681c4711a0536ce6d98e109a9b012c6a6413f827e3cd40a18f4096331aa458c4f8b8456089c7754f819f163e02781cf3b1e053e2e0a0814d1f161d447ce4ec18e96193c36792f89b67038c6d94e119b66039c06f8ec09bab5374b5983d899d3004c1528ce91c2238746838dd49d5f3abc11b823f20c93e167c290bb1f5a0d848414f859f523e541ad8f849f530d741b190749f370d741b190789f230d741b18ff086b31bdc1ac4f81828205347ca4f1f81262aa278bc117142d3bde07280d71e2e3c7c1ae8ef69d271944930418f831e06247494f7d81ca011c0a0955524993dbe7fe875120653ac60238eb083c307840184f6189e2122c2254f5981ca58fa777c03901ca3bba592c0e3164939760728e5c874b0f041d2819e9b07360c5924e9380aa3a4a621c0e31885369e0a38da69b07039c6c14f3b847a08d411d8ef5209d3cdea33802f03b25572734c08b021639a443582e528fd3c0e77a8ef09e03194c3d14ef5845651a47754ef1846e08fc8224eef88ae509a20dc0370cb6116c20d4eb382f600c2758c049008a3bc2757d04d0472435272bc0471cad3ab60288243010d015602a832b065a3fa2749d1751e820ca479f475b81ae1d6a744c6250c4e42a20fec1fd006139de37b826b04c63e0a72bc0451ddd38ce11c82332069389e11f88b89c13022cabd413f8292051c09f8f7281d701340754017802e02e26e8c051010d370e124824f069136f608183850fdd36ce6d980dd01ca3b326d9cebf01c23fe20c2ca2303091d663ac8f0101aa3afa6d6cdad1b66038406d8eae9b673b0406a8f029b5b037407280d71d65369e0a681411e6d368602680e9010d2c969bd93771e1d1d6e0a38b25038d1d6606e80d71d611b6e3ad86db0eb1364e38891e09b1708ec6c54d9189fa55da6c5c14927d20df26c1c0d91e0535ce25a95089adb014c23180869ac7189c68f4d5da23a189c89040ab84fe02aa6a6c0451de933d613f8cf49a8f036406f8eae9a7f5a644344d2b99c61fac2e683e92a59340e30b85cc99f3) (ReplayFast.packedGroup 6 0x1e003800b223620540b981b1035606bc9a187e5031e0a7c1f982fd09d7401c1ae8f7885fb150c6d681c710d248a417e86271f690bf677395251e5d0a7e42883f4831f1f9413b818903ca0bf41f982971e220d242268fb50522063c9c842919dee189c79990cf1f7e458482f41e58fca4dbc1fa8b250fd2357411e81e51e063c1a0f2c23d193e071c170886f0572228c79e8f2c8017179c00580b7034a079414f920302e6515c1f583f3016e125413b81c30906142c26c84df145604f40958c7109d63734804902f1ef6409cb05855f05223fb22a0d03109d70454774429f8016079407980b7034a125413b84dd036206ac2858a2b187204f45c0913905330454769835d1d75045608a933e85230ca45d0428d81ba035c75a41e5816e0694083872b23ae369c428826904ca132c1fa8031036206b41fe816c8017001c2f385a3001637f49ea8867089a11940f2881507e60facb1982e905220694083812d28ae0d2c1468299277a070a148c3eb07e658cc96e82e9055e480c0c4829705220a7c8a290e926ea4ef463891491e62447c06b8eae83cb001c00593d508ca168c4338dfd09a2136c0b8816f07e60bcc40a963327ee1014018826505d2582c9a3916503c90ba63c3878f0fdd002e00385a30bce0ba4901881509d6002c4288ce3031251ec3e78bd7089a1194825854102e631c22a0d0ad2062447c8928f6922263f040718547047a03e42fd44eb8b4611cc55287cf01da06946d386ef054a13e4083812d040a0cfc90784450a82299c37987d680170fd440a92030b4658cc35b81a51b4e1bbc1528ed1020e04b40f3831f020638543f784eb28ae1ef42a191691dd6002c61481ad2ada2d54758803908b6207c8f692291d865494783400ba24a002c71346b78f8e0624a3d91450b720f5c63845b9a15a447c8698f6922260cac2a38d8a85d309dc26e84d50362134426d81ab26860fd442888150fb60624a3d87cf0f8e1fa4346844d25f61eec35b82e9052639cc6b48e811a8a16e474d42e985d241b47a7909b1f1e2adc82142e9a0720ba235bcf251e5e3be477685b91e51001e18080072236203c0d8816f035606bc39d93430fca138c06c86b7230213ca35bd3c703b2288a06cc7bb1672486a003c50f06021c942f380d90d6e480c1f48851000e1fd40bb826728a62a72003c18907d247843b6875f101e0c04392800708d65054a9a83ff263657848d68c712192069c89290ad2062447c7b485a71f8208f40718cf890a30694083923e800f1db4180874b04ee0624059800718e214541bf8381010d001e89290ad2062447c8898f69047a053c07184610072151c178897f1142001c42881208d6f0c04392827709ba06c426884db035605bc4079343247e1db435b82a721e21eec59c902d2242429c7df81411c660b8235bd3b105261eec59c8e9a81b305cc2f394470362480c3b683010e9609dc06c8655263631c492c90d3224a42b4818911f2ca208ec23086b698e334241da8d2081b3179ca2381b12406203c180874b04ee05bc0d681a9197206247a58e691a4203648168f651f7e0ed46384cb986021c940d289470556099465c812b03fe14548d14e27a1a6447c88980391c4d3d2e856903101c63d2a61cc1891872460a92cd0d3224a1f2c88f5257876a3422926c23b10b9490e288850b130947869219106a22f11ac2654b09961205f271cc45f08c2445a3efc7491c711f5e3ef87d70f454106a2b81ba9f4b4e140dd4ecfa6de3b3c14091e11d853c460c480b302be021a048c091011e1bb2767cee705024db47fd4d5d9aba40ca763cec71d9e0a0c8204f05a16641fc1b08fa49d8f0a0413e8ec681b3036407180d71e2103667fd80d91e0916e62a385b8a4970b945a25243a202188c80d523f834a4f7c152523d8186324a713c1511c4d48c607880969eef050c7bb4b399672169c2cd8b4a96732d0c2d08b38a45b168c8f3812d0f9e0692693c5a32c8e349c1c6522799e64f52757c14f1d5d4896458827503c60d2a910c46b08ca101290dd08f06c63efa5b7c3b707722dba8c5c71f2315026638580991161485e28a8519148a05648c1837f025943c612290789aa3426c8788ed91e3a08f46a852159db2556c78e47e5a20243ec313901a89d713ac3f252119ef240942af902ca41f514455251e780fe020c0968a449cd3479c62285a10b3631b22a1ce690a863de21c2c38707094826b19834aa40743ac808862321dd47c687590110c4e439288dd1f12236188c3129116a3e340b48188621205547a67fe827d1fd51486290851d010d2c1611c8b04a3c3189c77251db84ca00c288dd11b0c4e447a7edc0d71e3d34567ed8fdd1e5e34547df4fdb829e189c7ed8f1f1e59474e0788ac4a38b1d7c8e24b09961231aa8e7c725239d378631291068837004c20d84151bc1474629080f49e973da485690d32062479433396509c5f59440718f4a9c0f38bc70383611ad140e611e8235045e40e28e6cb3707a22f2a8e4c3d7037d41260098407016e41228e2c7670e1546fe9999650a3771c7c8dd51bd88ea11c43ba51bb84b647ca8dccf63203653c47d751b384064e148d6c73b09f13b467688ffd01be3b0a768c0e301ba3b4239ec2d70e7a087c10d92aaa353056cb4a50bb88da42ea742c01308b6113c7424e6f893a39ba8d3c04d00a613c287ac73b21e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x434c008911301c608eca774255812e0fa42a180072392480c0d085e704ee09546e48fc7206240b47bc9211204a0a4c638810108a60d2ca7f895110be0fdc9cd425587d2038c0e3886910de2164451801118e2188c18f90cf047659443a5885c80233f8488f8fc100224452126c007012e06f207ac03923d9025e00381a1012e06ecb7e84dd019a13b427287e501ea0fcc12a95df049a0a7490d8f850c4e13aa126c3f3033e1c14407872306061dbc12682cb27624594610802f29f2367421185b284ab3eb40f2ce8f1b92189c74d40f5812e001c0dd84dd0fca13b427480cd034203a4b7e819f07ea056412a80b901ea205467187e30fb61fa434692fb243604b40f28dc902110956003809703765bf426e84e909da0fd43f291f1034203a40cf915b04aa20543ed87e90d1a4bec90d81e51f8e48447b7839117b1095640784e31afe1afc97d824d9cd2486a0f2c6271f760d8c84640f58e0a346c8ce4097800e06e41ed809707d20fac9b78b251a2a3f1c815902d1ef2401c783845d04760d849bc8ff5108a4ec47c680371fd5025e04b850b0a1e001c0d080b72b22136c26884d507b606e41eb83e907d620542a180f5010200846e493c320f2419a010d127038e21a4914885900422aa49bc800d1fba3f64a7f8f6c81eb150c0788087045603d46889067224e071c434886d245221640108aa926f200047e78fdd0eba3f620e6c0b7096a03c4095808701ea09341a587a114ba254207ac4b905d24f0c04c827503be095204bc007034203c426d84d507b606e41f483eb0a8603d43e78815154a021417493f72c66025c9a38f79200e089c1b08ff481eb150c407876d012e40b4803921120661f2c64940979a9a449c0e3886910da48a442c802115524de40008fcf1fba20f47f140219dfa3cbc77c8f2900230404a7f400b9e5a189c78340078bce001c00584950022480c88d81e5052240c488f814f01ea062404b81a70216008479840f5834a06a425584b50972073409f83f5051a03d2148d11d02e60edc690428d9ed240c488f8ea721a6444c163832b0a8e1d6c79841e5a236480c24a81e503120a348f0829101e61dcc1f98815053205cc28587d718e10a667e0835d21a50a4602e911a851b025c1f483eb0a860bf41408d25022a40c20f2d11b034a02d425584b503ca478488d850f0a16017440a83f302be021c756886714ca09247c390d483cb446c0d2920307d2057c1f583e9096a02d4287850b102a021c3e386b7018216e41d18c70839b511c09fc15517ad03d65d58bd6818345140e687951b7900460058495000e06c40b781ab035e004489c96790c4e00ec77295271e5900ee24a80f5227259e40a7828d038e21a4914968b102a2e040d285110a16017492187d7018200ea07aced92a4e3c72060d68b025a02045d582b10f82030475a82831e1500ee0a78298802306bc0d5816f02e206c40b98189016a00448f881e501ea0a441f9803b027e10ec81a917e827f04fc0af87e5010e3ab4115824904a23ac451f8d5d1f223bdc71c91ec807704fc0af87e51ab6353467983071d5a08ac1248251147e35747c88ef71e6647b46e5845f00750a4640a87e523e24dbc1fa8b2504fa338c4c287e90fc61d64211943f0f7503d6241873b0e0a13cc4b480f509061cec27987050fca47c49b783f5233a28ec13e8d1b0d120e04a0b903706c63dfa0f2c7e5090617ac40a81e507e6057c57a8d5b0e92292421d844d08c611a481a835914ca2c441ec8fb5052212ba2f5c73b0e0a17ac018873d01eb0fcc0af8786802302d40c481af035606c40b984d50a16017407a8f5f1e3a43ac80890e11f4e035c229855f00211f5e0958867010e092490447c1a8aa337c902478789061cec38283031ada13ca39ec3f50f0e2bd439e881481eb0fcc0af80871b8645fa02ec50f07ea490c40a400b8016001c88d9231012e480c2f3805d035a069c26c80f505020bf43b9829d06aa489a17ed0ad214e188c7fe40f59a4a447c7e091150abe2bf202ec00b000e446c91881a52406179ca2b809703860fa41f5854300ba0a043e040979dd23b9c3118ec280bb3b44692903121a642b46a391be8017001c0b981b102de06ac0d7800b0fca025c6d6805d07e6150c17e8dc9200e40ac7619139205a3c1c72b845d131e00cca9288451e363b1411b8ee11aba0b347f5405d8fca47c41fa80f51d9e1e1c5768af51dce3cbc158805c8f0f0e244c28af51f2a1d2421f92aa81b305040e340978362001c00587e523e206bc0d5816f02e205cc0c495df012e4dbc1fa8b2500fe01f43ac80d919c620543ed87e90fc6079413e87872a6a3cdc3ddd1e90c4e41723c3cf950ebf0ee49c840d9a6de1f9439d880f15da09f43af80d9162a5a7c8c0877481b3036459c94fb057200c40ec8f0a8ebf4dbc3f28f9509e6036459c8a2303b20ae47854759a05a3cbc64f81c7057234fa379c26b0e920b72005c1af035605bc0d881732462135426d800b07e603cc26d84d502de06c4a23922d102a37f49ea9227154a58cc9fb82e9010a48249a391691cee4812005c1a507ea002c90b8ce280170fd400588150fb60e243f4868d2556089c3dd8ac3031f063c7618ffd050240420c7c18f053f053c0a08fbe831f1d643e081c710d248a490a80c105023ad2005c3f502b21d2c28a85190eda28443dd917f1aa1) (ReplayFast.packedGroup 6 0x2ab4003c007001a00440cf9457239100460b98007800e00ec008819f00ba43ac8088fd5039621a442c8af728ae3e9a02ec03b0342067c003800d002201740328bef18b20edc8ae911d070602dc61180c1013e40b4a2b8f790ab6320204fcc23268631640bc831f039621a44368859116e242405c814f15ee027ca2b8fb72a6a481c7d984131851019601d806480bb592402e418fa8ae06f208ac5e506990046006801121dd019600696488023019401d819f001a001c1ac831f053e1f1c1c19031223e434c0a781cb10d221b442c88b706fa08c411f9457212644948c0801080cb0034032811521dd0196003800d00c9045600383f6807705d40b08007007604545f796eb2239045600690ef000e00ec08a831f001a0a7c3e383832062447c86981cb029e21b445b837d046208fc11b9093224a418c8c09169259640a208ac00700760d640ba8161001a04545f78d0922f6447208ac35921dd00ee01d8115016e0694095872b016e4efc28585111456021c0ff87a8822b05d40b0800718463164060cbad193902e6867814d06fa08c411b908f2762417a032c31f2062447c0a781cb238621b43e38383116e3dd4869837d046208dc84993b120c500ee0b7827702ea0034003803b092a02dc0d2812d027a150402e9011022a3b6201dc175001a001c0328179007601748759011029e072c4368909013e4384a9a831321be463c22c8fa70ab603f204fc55708a616ea01dd15d02de09dc8779031223e00ec407809f029e444c2a38f69025a06242d18ee921ba045204fd535222a157c7e081a7035204fc2788dfd07e901960ba800d000e0fdc8778bef1a1243ac808814f039621b448480b9102a1f1c03285bd2472358c2ad90df21ca027c6fe81a9027e0fd205cd011039621bc451814f268609dc3a583012136038c717829105da08d4589936a80bb495c5f7403b97aa0ed45cc40218476310a006c007001a00ec0cf94572dfe008406481b909be2c4c3fa89cf266a06043ca87a1025a0d1404083f5053a0c1a010c03b033e515c006800703760f5c010805d058e0d6202ed0eb2022053c02e40218076067ca2b81bb07d6008202ed0111e3a035c25f40218076067ca2b854303760f5cb7f81a1001a001c14e881500f22c9401084bf09c2139c1ac831f00ba12546c182fd0182072c434922901722174033823b248e428a05ccfcf26f23c6202ec1bb07ae150c59284bf06b20c7c01088152dfe54d40d880c100ba02245548f13249a3c6202ec0b900fa0172060cb250a8640ac8168fc72042401c7838ffd1cae117401c823b260901760e58869245201740c780c083632cbc1db8abe831f072c43689090f8e4ec44588eb120a6381c3858d1f08ba1cb44c592472b8e19944cb8f8b284d03060e5886d12121f1c9048c210d2e3ac48298d1f08ba27944c592470e6646c44cb82e729e501767ee93791e5d00ee006800702e606c40d581af09722c4c158805d00762c340c782fb102a0e0c1ac90eb2022053c0ed403b801a05cc0d881ab035e01740d2800709722c4c158817102de150c1fa82fb05ee0be440a803b03b60d64060812b098230bc21f808681830fd417c82f705f61d24b39808703fa13844fc843b05d2030490441fd9ad62644384848b14fa4b8c7ab920483b7404476c8ad31e3900ee0d581af001a05cc0d8805d000e12e458983f505f6205417c874902e205bc268803b27aa2a948f382e927ee482491080c183fa076a02ec00709722c4c0b8816f0312136c02e80ef150e125413591c3018226141ac844d21d6404471190e484d7490c8e1405d8e920b7416b870904d609140188225088a35ac02e923089b70fd40af8a8705f62924285881501820d647d3835d216912e686d910120363ebc7908359029e072c06b831f10d62aa4427808b13423b7c0c48f62801b001c9a1800d033e06848ad9457016e02cc58991c3101e137c0dd84db02560fac1c18543063e4d0c8ad8b1309be06ec03c8b25004213842739535097248246bc89f91d62414c833822b10ba3bbc86144df89ba06e427490fb1fae44047d790f70abe2faa26dc007268600340cf945703760fac0039343001a067ca2b81bb22b606848e1880f00f22c941f4819f28ae001c2a183f7097f3f5478e8f1f202112e69d88e070525008625c8021205640b47bc921117d501e6a3d84d500f100360b981b1035606bc589910120363ebc790814f0396035c5548869001a022c42c8edf29fe062405b90f723723d8c2a38a6e897300847e344af8ed20fd2255d00b21b2279486b43f795fe2fba060c38318ea030484043a3a8c201d44b442fd890613cc23182fd272e2614174435986b20ee456b435996e60edc56442fda72e12fca3080991ed50b1e1c191c2853f45745e783b715d10a7640791c285330c348f942919ce2038c3ee428da21e448c32d9060849b051412641db8492582c99d9029060e076c90242559362313203cc02100f109360a88f72839b05340a08f96812f3b1c82a8cd92131025619592f2800f02540039457033d002e0058f2e80430a7c01040799f8e40b47bc9211204a408408089c127b601e204ac007012e02541f581be812b001c04b81bf012e0fa400381a1049a025488d80f12406067c2f384d909be134c8e495bd05fa150c8258255017245e48d9850b102a07346389031223e)) (q (ReplayFast.packedGroup 6 0x2a24eac0131bb6196c72d42c980a60144027879f0c9a193c34e8167298a27544ed82c91b5238d472d8c1d1a91327e8f68c7198e208fc1198dee98e338d41188e0a8863004c72d8cef1afa116c21849958026391467789951af9006600c819a98cb02bc621c1911e2d0a0631c913c815734146a48deb1c1602ac14093ab29a5310640382789873004c01c8dc71f6238b22fdc0130072027456885fb12fe34c24f9c79f0c9a0d2c5428ce9231e2dcc4f987511add2f3600980391799302e13e828119c9060e32986510bea060c0cd4c03a70a34e25f5c09d028603d25eac013080e1e443ce87970c9a194c3c495291c212f368f68ad1828e053469940f581ea004a00dc013080e1c0437884c71b0e2e0400d8391050608dca4f8ad092c32afc25d8dfa80372adc00d918f12c12e66118822f1c1925866b086271ac9217e04e885e823f2adc0098039013a52bc6c38b8101f6047c429884f1102258411b94e092c3258441441239b8234a46b88aa50245217ea5792f31b0d048e4e68122906b0274a5788351b0d109e126814500be3a646f38ea91ace39fc213885f29fd2e466c794dd24760f62201c1050f221e740279457145e13642014b8599ca31946734a8f855a004c3268a8e970337943138de296e7004c3268cef1bb633d472d4b5b8e02194c32885f520a216cc0c14b418f221e743cf87890bea18445f64b2f813a366406f8ce0964b41440c882e69623004c20387010de245f257fc0132992535c6c04ae599ee3382125c013080e1bc4329824b1f05286604e8dbb01ce3662500c0130c9a280450c841314810936126801295af004c01c8829284e487c6dd8d712a8e3382569c013080e3694b5e8cef2aa635f2564cda5029e392a542ca852caa08d46eb41459c5205120a8c1511c26370255fc04b008a347255bc01308ae11647434aa99a82536a552c013080e522a54ecea51d1a18946e34a8f9b1e36946708d071b9d0bd637c86f105e905460a8814f1b3d2a16b2a8e0c828b37040a28d4a94fb01c4035852281330a4c04c4a6f834605e46fa4a658b8a001a530c67b148d009e37c86f1004d28ee038806f2ae1050e51d8d9f0286352a51dc141029a3552516d3b11fe20882514c1030f2a4fb2508c58928ad009e2bb91bd1f11007e013801f004a09a454e4085810602141c649e582fa3104b6349c3848e41e24d8c80307e9093622784591cf5073612681cd1eee40124cbcfc31fcd264615291090555263e66f91ab041d199e7598e8285df199c17749698a822f9a499d1551669233e83b8d98917f2b0c10b8b1a914b08fc11c90468eb73e6c7c38f988d57117c79d415982b24d32221d0e30eb61aaa0e2c74b203e25fc6cd8d99238905b60e28e830756110c0b6458d806229348c9440388061632341c1a302f2286c50f86828af315e493148a18c423fea428c8a110a2446422d910a8eff012c022877f1e4e3c247918a911e55228622e88a0849b053c12648a384ea0b42450c45708be444242ec233047a41aa428c45908c2443241bc5c30b82021a361c047008a3bca360c6c10d8502e605c8ae515e91f767e286271fa50ca676b8f4506523d423ebc75921651f3e59880c316811eee0d1817916791e1e34f86a916b51dfe02580451e291a0e22e86828ebb11742dd475b8c46188480647599eba0cb482a473d974a17e45ce40778e5601da2a9c5532c891bbe0f8871b05151afe5168a2911491ade7d18b908d57439c31390128cfb0b8c36d466585ca46122f5c52f0bf22d1a28fc51f17c9179e2d08e668bcb168465a45bda4962bba2dcc7a50d96108a2d9c04d00a646b20c3c613030d15565a882171951137e34f84de8a871ee44674187830e29845424541818632ba298c25b04ba2b0221fc741087e1b04b1a452d83862f5c0e0442f8186300a0aac15527d90d56398869f2c3a19f4108842f06a913b648485ba89d71df43bb877f0a5a177a273cc3701863032272c2051b89138e51c8cca89c3497c5a2439b926657621ccc3990735136e26d8e6089bf5b6c4998a8286af58441ab855489b72e14b0844d18c9214c44af436babe208441b544c18e82571225fc187038a2a3a25cc69f1b2512263de87a528210ffe297940e87ef0f6ca9f437387ae4cd2189c7b916d10bf63f583f485db231c4be9492827f070409f81c28437086c16b42e9806a4bb44e142e78026101c7a342c79b6e3c34152429f847608f485c42078496081a0fec0550c4e3cd202ec05d03f90a463b98e5e84d72f442d08bcc83fb300c2d38c16824f037c11d812683b711ac1ff41b1812622fa093c281106e21e2060c26f091102e687f905b21ae3b6c68390f2813f0a04a6b40798dde138a032cefb052e009c994405d8b42166c605403b8fe6123481d91ce802303bc7d68ac4801b03740728ee2800f001c00984071562003400c819f0342004401d84c30aba1aac50b856b0252017c1ac8e4b1b4a39046ac83731af9004600980390c9e194c05980ad1b8e3a6450b856b013a053c22c81271ace262ca8d855f045639fc11289f91cd900360038ab1001a004c2038e510032067c0d080110076157450b856b025231c47528013080e130c26e870503760fac03c403ba70a371c74c8d891a4602740a78f1e802302b46e38e99142e15ac04e948f029e071c07b8d670d5621a47488e7e801b) (q (ReplayFast.packedGroup 6 0x2ed417d966d1bf23a2c02f8bcd15250ba672d8dcf1c6a37ac6a48d8d013a2b4411b82e883631a74a628013080e19341a981b12c0221041c8885f29ba2dd21a9cc410f3e1a741a694c51b6109e61f98026849b0fc401341b19b0e35c20b3c0f308e229da0a1c15d156502ae620864d0c9e0f6415d8b19162d009e013809f1882004c20386f90e021bc40c680ab11761714a63904f237a17d430688148157009c0ca8b2f01561c0c37882ab031a027c620864d0ca6048c0a184d5049a059c0a881b10e9609e4106812909ba28ba13cc7030de20aac0098039080e19346748a8516e6302c1ec897f00964a420b3c09f004e02ac0ca812302862cbc32694b7023e33a471e84d51cc609340c6819501ea100c0a241438de21be43ba8c410f222054401967e82471934620864f0d9e202413c40a18ad61374050411f8e061bc41538013080e19345c840ab832e009e055809f1882048c08f8167004e050c0c18db7015a310a0c1c79f0c9a194c65c820c828702ac04f8c4102ce009c37886f9023e46f40918013080e050c42181828287520ca4c805f1d0a06441a98143150a2f346d28d291ae20ba46cf435398820574125c6190b99059e055811f0246027c62081b10496310404f80ab102a048c0d8815d1a06059c13fcb250335059e055809f02ce1c0c3788123054e02ac620809f1d163194601424b849636dc05681911d163c5a0b3c47127a1048e08f809f015606640c98c410f221be43ce879f0f2e1bc43c481230eea009c26e8a3282470f946208815024654b484f412398821be42e2942f0be9047e04f8c41015611d498195708157059c04f8c410026101c05581b1023e06444218b5a823f1bc437c811f1882027c0b380ab03621dd426a824d0026101c3c4879f069a3bd43268653033612dc0919385041a1dfca62827f1b8234a46e789591b1d09fe04e8bcc8247027c6208167015606c40cd86f10df2047c3ba84b70bea20248e184d5049a1d2c00984070f121e7c1a68ef51552193413b919f015a0d4c50b8dfb01ee1374b30860b0246004c01c8407292e38642fd41b193622052055c11f1552059c04f8c410026101c37c87030f3e1934378864f0ca606c40c89051164a0aac597849509aa13741258e6306a233a45b983e910860b74adb8df90156106c5da89df07720f620d8c11f1552059c04f819b07d209fc26a84b7049a398c16c81b1049651d413b831f204652cc1cf8da51a5233bc6b841b18e961c0c37882a7270a48346fc839f1b3235c46d581b11a190e7e5548013007202748f6427f813e310437886f9023e1dd4092c61d1029048e6e088cf1671047e5548167013e310400984070f3e0a8455b8a19164a09fc1a6948d298a2a140918db1023e52fc5c081251b0e09f407d8e19139a20ba13fcc410c9e1934367809f02ce20241f482a115521e7c329839f063e0d4499b91c304ee5804092827f10810e7e620864f0c9a0214a89427f90aa217c6b84167813e004c203864d0ca6059c0cc8b2f039613541e583c907de08346ea8013080e1e2477a827f293206d455f42d998822d0440a427f849a2f320e5cc410f221be437887751622205440196a482cf027c62082a1156e2c442e885e103320e7c6d98aa907de2a14091816715ca04945c0883510be0cb467541679882457450f8ad6824b52bc694409f8c7a18ec2f98ab70c3e3104009864d0c9e04940b38197031a027c1f083f3039636ec6708a8f1ae2373c24e96e1011a309413b8508839705441f08ab70c3e1e7c04e81d110d60fac90f88c915a6072cb70834b231e06ec25d8c7104fe2b5a0e5c27729be2bfc18f8cdd19e20e441dd40b9951e004c203864d2d7a2b244ea8a050861027e0b381971562063409285f30c3e31043268df7013e02e46708da51ae23b046cc81271b3d02e60a887030de20aac50c8ab703a221ac90f899501722bc47758ad70092339c6f688791ae902e60a886f10df21dd438182ab14322adc6208013080e19343298789231e083477a8d6f135a2b5c5da89f3076a263204fc6f10df237dc3ba87030556187c00984070c9a52dc6748dd5183a18cc40583e9037e5c2c8c782d9063e02e40e5886b243e21f404f8b84935b2adc620864d028a35bc56b89ad1515059e092816700310f8662083e082cf0fc40b3427f9882004c32680491c1637bc6e98a911c01059e0c98aa9024a2adc30f8013080e19343298a1907920f2c10683ef1bee204c5428dd518b627a40e880051c325c1c435921f014e029413f96be82471e7c0b39473024527a600986bf1d2a35246828e6f1b191afe620864d0c9e302455241258c3e3104009879f0c9a193c3298199032a1afca68936506a2204c1f994c5176a3a846e78d49013a151c09246bf8be618cc30f8df710261afc9c289e88d7f28640ca8aa90322066455b87030de209dc05682a7142e3c5c81180f71cda1afc66c81b307e933660ca819907d251d418f8cd919c653546948cef90aa36aa671c0130072509c96d80491a5d33666d292db1a6d1afe50c8aa9156e004c01c86bf296a509a65cc24b0699316e0098039013a509a60ec2e71882004c203864d0c9e5af44ea8e5b184a309a552cc410c9a193c62d46bf919e2aa455b8c410c9a3b0455286bf1b312fae4078a7c94032e0c50049db9caa004c3268eab1a02341c6f440a997d6) (ReplayFast.packedGroup 6 0x116c0048039080e4aec6f3841704724af202ec0090c9a2f547cf81a4804f0024327865302ba055c7168d6706c20894702401b988259c2007c013080e0024007849518c63104327864d004e29bca48801b0ca6371c74c809d029e188c75284d51cfe012c02e85471a8641242ae8a170ad603dc094820d084d017600480130d7e10543b9823d1c35003e013800f0012318c620864f0c9a009c5378dc71d32188c009805d2c36104c9728aad19410176009800918c63104327864d004e29bca488dc71d32188c75284d51cfe0fe4025814f013a116c01c86bf0ee6386c11e806911ae236c20c805d0aa24d4434d843480bb009c0048c631882193c3268a6f1b8e3a643118c3f25022ab412a400f8012318c620864f0c9a29bca488dc71d32188c75284d51cfe012c0a7809d0026116c01c87910f3a005c0078c2500ba1dcc2a3961b0b26386c6a18b05047a463c6f3831f296e30e2013c01b00123aa200dc0091882004c203864d0c9e1b3c3828c410542318c62080092922301455b864f0c9a19446e38e991d1a02740a7801b2a7211a44a785512dce544c7028b990d05006e004801318c631040d181791b8e3a640a78e7f003616d448288dd2aad006e6318c41034605e400480130c9a31442048dc71d32053c73f8c11093a33fc689864323ee4a04623401992a6310451d805300a2013c004864f1d52381473f8d1314c1005e620864f0c9a309461382bb1859003e620864d0c9e301a004c0090032310403680710b9e002400c80271882003c00b87730249005e00d8009009e05146208a3b00a63a1402f8051008601bc00980390e06193437886532966005c0ca82ab041247b4547401780120064013861d0032006c0048027001e013c0a28c41102a005c64d9050802f00240288c41147652cc0298e85009e017c036806b008601bc03880130072101c3808703033612dc8f6801704ee071200dc009188228ec037819917aa0fc40288c4114764954027814500a63a1402f8043002600e420387030c9a1bc415491ed1ba9003e0048019188228ec0378013080e1be4381879f0c9a1bc43298089001e1dd404f8195031a413c1d6830107e60fac104801a813f1bc437c8c41001228ec0078775011200640278145004e014c742805f00a2010c0098039164a066c73691eb10a60fcc164400f8112002400c8027188228ec0298e8500d60144021804d009e01bc381879f102a003c4018347074e027c1f9830718e206c413b81950151027e0278145188228ec0298e8500be0144021801300721934a5991ed1d8102260048019004e310451d83f10395009e6208a3b00a6014402787910f3a19343278b1d20e22e0c5278a3d1482291c34d94e92e2100660048053009e31043c8879d0be618cc58e8c8f1401003e4a98c411476014c027864d0c9e292c5468a9f0576357a004c0270f22006404f8c410df2003c00481950171003e3b9800e803300640048027013e31040098039080e1e443ce87030f3e193437886530ca21e245978197031a0aac5f680b9117603d405094b71f06083481483f502a208ac18f81290bea00c45178495011213647428dfb105206cc055882d243e21b40538a9303a2188c67e40a18e061bc41558c410c9a047c67489db16e6302c1ec80a1034605e457440f5803202e462082a081731e7c3c4879d004e1e44004818d17da027c17385f48157004c01c8eab1c6222e474e40a1802653a431196f080330654004c0a100320fc400440a1801206640c880ab0ee6027c01380090c9a194c9b281990322028405580b9298a1e7c3c4879d0f222fb41a88c410e0217d46d88c65296210348d940b987e60022055c64d0ca64d941f0879f06a231041f994c5176a373c6a48d8d013a4bca050c09f0f3e1e243ce80270f2206445f681990e060024326865326ca250c2fa400fa5e22052004c01300721c0c32686f10246028405c82ab165e060c08f8ce916e6302c1ec800908b60d04055865b0e96339469682f1028e227c42d94968013302c0098deb1a9234149b182350012051c6da8411001d02e60508123004e027c3c8879d0e061e7c3c480b9030606448eb8bed0be902e6091878901721e7c0508027013e1e4437c879d0de206445f680f5298a1c0c37882a70f3e0d346208013080e53045da8e1d1cb637ac174827d131102e63cf87890f3a009c3c8819117da048c04f86f90de202e407ace750ee902e60138791013e310437c83e9100a2052050c701004e1e742f18123013e02848ce85f4814331043c886f922862052013c02701721dc426a8e8512c2027c6208279049a22ec0ca818d02a21dcc13f96e104ee0bcc16c966d01421254638805f12ae03d4670427f804e027c05c8279049a06543b88197151e027462088bb02a213547428961002600e46ee8c9e849b09e401380b90ee2135474289611882307c34e83f10ee653145da8dcf1c6a37ac04e8237179902863808703014102e61268ab1004e027c009840704f20f840d88195031a413c05c938d2dc204ac4db8a2b0bea28bc6208013080e182c27485c508ed02e60098407013e009c1268ab104f206c4827818d032a0f8462083eb003644f42e2401b855a2a3c3cf834b0036396c45280b880370d64572801b108106c61f0827f0d3a307ca6283eb1882004c20383d3032206c4a41896105d2)))) (q (q (ReplayFast.packedGroup 6 0x19ac21482ac8bdf04142f7813a8c8724c4090460d8e7651ea305c049254d00662ab80188bfb2194a90433d867a02e22fdc86b23c917be2be8571028911ce2398d108bc7051c4d245e18c4e43422ebc6250c46431a2e7c17323b20fac8a945b5863605dc95745ad8e82472c07a91c720f1164e318839e8aff256c48a88fb1bfe0cbca56457980c607222b5d16903b24644b1a455d8572459a2a2c7cf02f9112e121844a87370e6cb6d417982f2068a284c69f0d322fca0bcc1790139136e56383b9076a2b52261c471275912ee1cf8640892318ec3f59694872b1c7c8ca889305090e4e027927286231c7418683b51616275a04ec09d179e12a462c409d98b2201c9d78c55034602749779251167a314c34f8490813b4ebc62a8395013a311c188839289234ebc62a8731061e0f4410b91fb240225041b78825234a25141718ae907be3c020edc7bf03b5027661d8e210c2a0f7c40492eb013a5b1a1cac1a302f2096c12e93fb15d10e4e0d1817927c20e4c0448db08727068c0bc83df09223014120852f098630ec9778b3c862317441ef81a302f2058c0b28311171a0f2424884bb0bea0e4c1ca90da8623068c0bc830f0f664f8450d8a1f2ad60ed40bf837512ee25c459e88ab12424bbc1998cb51876052c090852f09a2213418888168977068c0bc83df27c21244602928308f625c49f184ba8923068c0bc830f27c25a3462384db15d2124412d83b718a61fe48f9873112f225dcb72931889b7068c0bc968d188e0c3c1ef87b314424c3c53c87bb18a21ccc12e84c3181e31bc4bc85d71185130e0d181790a8a12eeb348c528953198ca1c409d813a314a248c5ad23850a9e1e58f7505e6098c394836f054e079ca73448b8a6e12448da44698f825154124969e885f3064245842f16fa11a45e393f512ee24841ef8b7d100e305c1ba8809182a5844b348c1289171c444048c1488d30f5c4e787952cfe3062217cc192cce2f1c403842f182d07e618a81f888974ec46104431a2760ee45d14427876a55ac18688ae8837222caad42bb88360aec5b186a916c9106e5af878716b91056b34952d0895103637f86f70be65024a308609251d100e13491da87f33bfc3b143e1876e5bb21e9d45f09e21d045fc43bb975a31b21d6c80d0c7602aa1d3ca232bfe00c21cfc81301550a565b7829486b35b240df40ab901602aa1abc9ef013a2f420fcc1f9069502ae05583390bde2f9c62788110a810ce62f9863306a102ae2f9863306a202ac4088b0883271e9435d872914fd02ae2f986330c7a0d4430f88112d46064c5d6816128060d0439996a325ca2eb42948c0f12f223ac4ff8977124224fc23d8711067215442fe891f06ae3004afc96db01560d4cb31957c86af030c0b1816504ba2aec37686490c962072055cc0f12ee30040558bf486730ce41a2d23d17b90ce61a08c0f12ee24843888339068a2dec9118c008673303c4bb833906a61d041a096a3175a058449088fb12f223ac08183c9172e0d641ab83cf06e706fc0e094572cb50d6608183590186332c9038cd326350d666008bf50e5259621abcc0f12ee248447d897911320d5c061830f2dbe2c821abcc0117ea2b7c499965904b20b0405d8eb886a73e8c6684339813a59341878c00832720442f986330c7a0d44b518bd30672500c1ed8c6d181e25c48ea8977124225e4491847b0e2205840c982410ce64e942928c452dd2319a19ccc0f12e2455c4bc892308f61c445a2833909c2561c12e83c9076e230c5778c61240e579ca03841f0dfe559a1a8c17323920f041eb915b06e659721a3d45706990d16061817f17890d061748b6c86732d140bf8b94819f02b40678afa81572dec05589ef25a250a437a848f091614ec9714317a69e30c217ad6a116cd0bc6399866485d32d140618b3485cf2f6c5a582eb173d007e323825d12990026004801e85b300244c742d1801228a2166c0090af10b2600488a282ab00240aa40118012004201dc00900750ab60048f0c855300248e942a18012471214cc009239d0a4e004944a8133002404c4291801219b213fc00927d909f6004829284f30024166426d80120ce212ac0091589093600488a6844b00243ec420d8012290a104c009130d0786004826c83b7002490e41d180122b820e5c0091a1507160049578836300249dc419780120b420c1c009277905460049548828b00241a2412580125172091c00926810446004811082130024084411f801215fa07ac0090e1502e600487a28157248426d40a987f210d2050c92d1215027ea298666813b303c4bb89210e621a7c1ab8e6081130ed414c406f8c3e39a202fc0f30521017606a8b52804f18e445d40218952076a00dc15d1a5500660a7898a802f1e540f04013829a0082007c4531d6d00260048dc7001e318c6208019002615448384013988228ec0298e85009e017c02880430012004c01c8d671c0a39fc754814104660fe433d8317103d003e0048dc7013a003c6318c410026101c326864f0b8a4b9c981855100363aa45378027010e2a8c2388e7f1d1a2a7402583f91d16359c0a0805d0986005a02ec04b00260024754845b0072193c329849d138233fc46e881f044a39b200bc01300123aa422d8dc7013a101c37c864d0de2194c00b877500de3e0c7cf805d04ee0bd467f94b72cda31c44ab406f8026) (ReplayFast.packedGroup 6 0x254405c4215ad42472c224843f043a374409b926a8347096c1db82ed072d02ee3dc85ea8037202c40381790c3a0f7cb3f87ad0f2659a440388731016202425480bb02fa006c17381a3042a0bc463c829516c62eec1e888bc852b05f414a8b27173a1cf41e882170b4242248818fc3044d0a560be8375076a0d9c2218b49169e265c2fc90b6842b068c30e8809095202ec98083df10e659a400d82e7100e05f4b3f87ad0f26202c1d8821513de2f645bb86470b420dd41e5832b2cee34f210ac3b107960a520d1c3c903460f7cb34861d10e6006c1738229100e202405d817d101612a410a89ef17b22cc410b82c10b8a16848484215842a0c3c5b18ea3162d08562a283d1042e420c84486251fe5068e254861d101221cc1ef96690176201c0be801b05ce59fc3ca836905b208a415d8873202d006e10a81a3078e006a0d1c3df100e202405d817d2cfe1eb43c9966910e612a40d182f193de2f645bb86470b424c0463c8cb517c62bac4b341a38176068c1ef8807101205f4b34887305e22d246448b9d06ea0ed41b342f187be201c40480bb02fa1684187967f0f5a1e4cb3482f112420cac65a864717750bc61ef8807101202ec0be85a109f659fc3c98977125218a43fd85f9076a0bc2195c92112be32d429782f198f22e9200dc21503460f7c4038809017605f4b3f87952cd221cc40584a906d208a400d82d905770f7cb348809100e1b3c0be887305762d246448c8507a2085c34d908a85770f7cb34861d1012201c0be967f0f2616841788b5d057639aa178c3d1210a440c10b85f918f2329216cc9ef17b22cc45f88735042e168433f421583460f7c403861d101202ec0be967f0f2a59a4439880b0952085416c822900360bc44f78bd91662085c2d082c121210bc61788af9169232241db83d120f90bc60be85a10a8a0f4486c82f1076e2c5a178d08521b2085c1db8ac0803711c43d7801b06990b661e4821485832abc2fc8be2842b068c1ef8807101202ecb3f87ad0f2659a4439880b095231e410a83b1052a2f645f18adb0bf214bc98082c0852b05f414a837515960c3cb6f83d1164d0b065a39194852b05f469e919512ee24844f287d0842b12a430e880910e60f7c05d81a3100e05f4b3f87ad0f261e14b34880b042a0dbc4cb8d2725f60b0414a871f15b60ed469e42c196ee2c9c5dd8acb076e0d9a14ac29513de2f6456d8b310b42085c1dc907e852b14c41da80892406058425b8358842b13ec63c83f519e62eac91386850a5a17340758249042a136c14a870d0ce24cf214ac7f712ee25ec47d8921104605f44f2829525fa1f44314854b06561cf210ad203096e27941ac818d216643b43ac873c834713ec1ef8745100e187440480bb02fa59fc3d687930f2a1e14b34887310161fc49a180d103460fcc1f882f70ade54fc0e0852d1fd2515c2d1834d090632ac16c936113ca4cf463c94350fee59ec4bb897b1242208c3e886290e7a0ee43ac41a381a20b0205dc3df0c3a59a443984a90176034410a871103460b0668780810a59068e30e83df10e659a417380d12cfe1eb43ca8807101620241f983f105ee54fc0e0852d28ae058404185a3069a32ac2c2920504ae02240d182c10d6d0b9e06891dd1ec2020c2964215817612a41ef966913de1874b3f87ad042a0b063888e2b06a908561ef966901a21874b3f8793100e21cc5ed871118f207045f2835702c217e499140bb90e6405c30e83df2cfe1e4c3c29669100e202c25480bb0e2a085417282e713de085c1cd8bdb05820ec41dc8b7918f208a45f283570bf2082c84842c193de0b943998d9305e21a5c28484fb09fa0b045e442e7817608541db95a523290b069b08bfa842b02ec43983df2cd2201c254821516662d2c1608b64842b0b9c73385a1165a0c3cb608bdf2dbd02ee25480bb04290da61e3931b240e4a6c1bf9132842b0f7cb348807042a2d94173c9ef01862cfa10ac80710e608545998b4b05830c3c60789772c9a2d0a10ac7310e221a7c73385b10b4216bc4d789b31cc246c43fb821512f24aa449180e70ea502ee1ef966909520b9c05d8c9913dd02ee30e83df2cfe1eb412e83d1061e1c44607916f12f225dc4b883b1113222cc8ab893902c23eac0e0812f01760da483782c085cf21cc80b861d07be59fc3d687932cd2201c2548c790e220e6411182e702fe27bc28f848687331c441e4822907c627bc56e8bdb17ca2f441cc85f9241624ea1f1c3d1061e0f8c10b8ca7191617e42978b470fed0f8e7f990890c4642121ccd57f2c4247ea01dc63b073d002639287f3001200ea131c48d02ea184c36841cb84c6072a111c6150e96477c40a822303462de41f181731965088e8d081a387320edc5668651056216945d38bc51016068c32983df10121724439861d2cfe59a45cf87850f5a2ef4297830f07a231bc10b8bb72112088cad146538bf221cc5cf4651a6862ca21cccbc5073220241ef817d16462ca430e9146873305848ef83990c2b19440be43998b4a2e9c0d1874b292620544b891d522ae52241cc8b9f079e54b22d2c5a523be068a2d2c61f0ca205f440a85a50c2a47d41ef8b79173e4bac5de8b93181e149c5d789768ca320245e2464181561902237c14d01c625ca060d207263611bc3f3941e803f1cd400f40af815e0302327c71d2181193640381788853)) (q (ReplayFast.packedGroup 6 0xf2c39287190ffe25e44b8924f22ae47040f383bf0d8e13845e941f384f607cc4098c3484f707cc61a827b2c36203c61b427b83e630d413d8c23141e284c294808f25aa2d5435991ff241625dc0f78411124e23ec314854b01ca047490c427b811e308c13d85f9183214a496a8b5512ee23ec490854b065a1f5461b86bd263e30c213dcc230bf23064294961b186e1af461892d5263e25da0f9c97513a624bc8ea95d30a520d3c944847b03ea188422e80e103e6532441f88e70a0d07ce0478975123a59da047cb87172a11ec294863b0c3e07cc2fb808f13a625d494481f501c224bc49b859908ba13ec8ea88ff2ba652b431e961710a623cc28381d58e9616fa047cb870c76197c5ca8719082611ec92788eb26aa127c9a9823901c2117c320808f04f64ea40ea4641972a104c38c88eb26a611ec24f80e1249e4d5430f89e313ce1d34283924511de487c31e88f711f647544bb95b30ffe0a0ca64463d8a52104ca56814b0a9107ce5ca895b123225ec96a41d583aa09ec0f9463b970e2e54a6c8bb08c6f17d488946338a52096c186839d118a24642ef461d84e605ec1d5437780362cd2058c0b10735099613295dc815b1d041bb402580520094056839a8c2f18149458c4483634a142a44109821206c40cd45ab8b56241a036c06d200a400c31090088417187c10546158b5a0d9a0c9c7bd0325184600d8c0c89730dbc7ba4431876e096c1ca436ba2a231ec59d8ae704b21c7c3088c4d0c2a312c39982e5160e2e2c1dc913b1b2612e44bc86970d621abc62488911246569c3ab80e1227625dc45987b306160dd42188c4f0eca0daa30ac809189d18464038c4e8c0b006c62745e78c0a0b4e22482d28bc3055c2a245d78c6618f431d85be8b9314048f6421d84ba0222011c023043900ee011803a8013008c00442638046098a2dfc0230c81164e01185928977008c25d448b8046122a201c02308050e9e01183a68157008c055439f80460e7a1d6c0230759027e011809e822b008c08a41678046059a2d9c02314c916c601186c08b5b008c41b458d804616320c3c023030d16960118c948b47008c921438580460e12003c023000d148601185208993008c26445a1804640d22cbc023215d16560118e828b23008c7a9458f8046335a0c2c023030916160118e148a27008c289456f8046346a106c0230419151601189ea8a7f008c4cf453b8046165a298c02311c514b60118d7e8a47008c54a451f8046165228dc02315111426011851a89f3008c29f44ef804629e226dc02314e50f8e01188668737008c5334393804644a21b4c02314bd0d9e0118a5286af008c52642f18046292216cc02314550b060118a268497008c50e41bd8046460a018c0230061021e01180868347008c4c240919d124282038ce89214901b62eb85e1219501ae03591030c4e43f2035c62322e5014e87d8de12035014618781a2809f3ffc1608ff8809b1ce407a40438e1e48d2011c24b00a60134027801b004618dc31f858f14ae010c50a83572b6206f4535816102e611ec29785df13fa246c463893906cd010e011850d0495008e021824b0046143c1cc40238046013400d8043157a2a04125806d14fa28542d9848d14d60b6452b84c30725010e1258beb0036092c2878ab5008629ac1b48647146e14a460787b712ee257c1f1830f13f9010e011824b00d601c424685b32946148a011c39b101e092c00d839b06d217dc540806b00e2148c00d8ab50e62092c27d871109b6008c54c84a92469008e38884950e62191c00d8983049613ec02980510086008c02682f1146e1f4c2588c0f144a25e44bd80911246208c3ab87530c52164435086a30b524e3a26dc01b156a1c4412584fb0d2e1d4c254c99b12a90e6e00d8abd0bee2a0412584fb00a6013c1cc8c9b142a4a0c4bd88230c5216642d08f3914ad0e6600d881486cf0f6c4e3424ba34e18748d3861314d60d9c1cd824b07320f8c4fe8a81102a014c0268369181e3d5452b87b5090f0c3c2f543e3809a013c1eb91408737092c404880f15790e660be88071569092e1b391a704961f1c40a88010bee014c02686110c2e13cc2418399181e25ec411839b1406296c9408a3c87371cfc1cd8a090bce10ba1cdc4fd19765ab45234399941a298c9408a4a8497469c1258c9b101217dc026804f037605840ba8a15250625c48ea899914d5092e8d3836707ae0fa41f583e51012092c64d83670732586c51b439980a2013c78289fd076e1ecc39d89a92de60e62125c7c700da01c41254399a86a1c7450a41fd83fa1f5a1b4c05300a22aac3a0932086cf18248d34357809a013cb824355a4ce1ff2195c7b70d010bc639381d285db0684af981a485a70bb4169969302ae4d3c9c387e7269d0b4e9a78d190ae214ec3d0878b269e472c12387c50e8258b4348807b24d605740ad82d309de4cb466986f51446087c0ec8a2d0cee1b643b7880903b213bc37a867709e217d44e782f107964f1a178d385148a06741d881612d461974327896885a749ac9a7876d0f321e2c9a791cb0e821b642d184830e4e13e407a82d30b590bb69a784752396091c3e287412c5a16fc28986c885cf42dc8588625200109ae9c281ad0335082e105826a85b316842fc928b122a4754481892513e24e02160c62511410aeead287fa852b25f4ab5421d8206) (q (ReplayFast.packedGroup 6 0x21ec8a640a5802e1c5c00a80b7061a0ed43ff897712e223ec8ab801d02c2029498783cb16d657d40cd9581198204648c783cf26be5b4c64840a5802e1c5c18683b50ffe25c48ab801d02c225dc45588fb12f2248c00a80b70a520f2c0cd811901490076afd801c814b1cac2a68335080e196c0f39687054a13ec33e408f861a2e6c1af96de802f195400b865d002a4c3c5a28bd3172a1c5c0bf4017972a023c57783b903e21fd400a80170d161a5c0524017972a023c577868b18d62e540478aef0d2e1a643548c6718da1ef4ac28b45258e0f048fc92a502ee05ec00b40a5a33a071417182570729023e2e78015811e029c00a915117a5023e0528603014a023c29480a701c2574c0b083cb082615345cb88e911d624744bc80cf26a903862098917122a246492788fb12f64d542a680cf865e58a2052c0cf011e029432b85290d2e191444d830b01c1029600a8bcb0a52029c0678697011e191405288fd11ee23ec92789770e2e19843ff832301c3038443a40a58a521a5c322854d0e2e0294330892f123a25dc3ff832501c350cc3db83171831029638b83c50a5215342a482670fea1a5c32285d1065e0c9c3ff897716161eb43e48c3701c211e414c8c350d3230c43a0868d2a6a0292070c7170ffe25c48ea8977078a14a432a86450ba217642fb8553183210ac052d0df075a17d202dc47f0902205a00ac0cf011e03fc32c801512e24fd200ac0cf01fe196c04781eb0cb200dc053827723aa005423d8121146a03841da81f500b6494c4bc816302ca14cc05240e1824228d404780cf014e03fc00a91570cb607ac32c8037061a09dc32281b103ba21d429985350ba611ec18683b503ea0e744bc8261014b23ac40d849f094a20e407080a483bb28d423d91d50ef207d42ef897902c60594475849f094a117c07081dd299106c60908a35011e033c05380ff002a11ec8ea865b03d6196401b830d04ee1914297887503ea158c2ef897907f6058c0b288eb1036127c252883901c25322090c08f019e03fc00a91d50cb60c34322852912b621d409085590361048604780cf01fe0054294865b024206c60d8854883bb20e4468881b07f619e421b4121811e033c18680ff0cb2196c00a91d512b61914294887508f61f24090849f11d625e40fa4121819e118404781210c7a06c647d897703e9048631084a6802b0c343228c0d0a5221d43d68a1322ae196c0f58659006e19542e883b50ffe25dc47d854d0a92047408d84610f920484375847f09020e7400a85d511ea1ee460c85bb0c32187c215863682430c3429483b50ffe25dc8ea8697225e154c60c931f062d03fe047830d014e0484370825d01fe2cdc1da87ff12ee22ac25c833081ff09ec8ea812104be098437586e1011e0c340538277019e06c451a8a31076a07d44bc8977249e22ac3308335066210240a481dd01fe03ec2ef41dd903a533a0d8c6450a52104c64b89c926aa27446ff8875036224dc2ac87c911da23fc24f863d01c216ac3ae4121811e07742948611024225c40fa412183ba14a43088719146228d429a8533011e0c348ab83b513ba1ffc1ce897702ca22aca73833502920484426881706b620c20eec08f061a191413d81dd10e909ee0f0808e83eb0ed4b1441e1876a49920eec08f061a455c1da8717072e1ffc4bb835f1156539a053c0cf011e195432281dd0cba14a40f08a13141e2b8c5e5871b03e20c341d9825b04f60efc488966b051608f41a781f5014e047441c8335139622b44548163249e455c43a8661281a102c40d836510610efe448897922750d3e12d83b3061a07c438d8529105a20e41a7828b111e22344558c5f22ae0cc41af940c869f07d4053427b8a52118422d81b083eb0ecc04684810c65078632a81dd0cba023c44e865503ba1974209871908f6033c04789a3134e45fc0f041dd811e19542e881dd078209ec2fa834f03e20ee40fa434f95de5364586427b83ba0f04047827b15de0d3c2bf85f706a10d3e38c87ff0c9e25e44bb816111d623ec5cb427b811e0ee404781f103ba187c1e080cf0caa209c44e8783146a103c13d83ad18da1aa44098c6a84f7415c808922f287e426c23790b483bb023c32a8ae303e20f041dc827b139e0d440ee859320ad09ee1e085d10bea07d682b81f383ba273a0f0c7ff0c9e25e44bb924f11d623ec9aa84a52aee18f40f7808d08be038491b40cf83e61c3c44d81f5181a14a40478645069e07d404781f3077e2f2c13d8479181a14a43a586550c8a0c2ca19887518321edc618843f239610b44de81e1078a033cb50817327d5033e2da821f006205ec06741e18caa138439681e089c3195457183b91a750efe60685290e1e191418688750f721edc60c8c310a7605fc59b434fa82630da13dcc0d04f630641a78bcb23aa14a4322868b2b662b8c0b092af061221d43db8c31078a4fac8fc96a0869f303413d8c1923aa1c3c322894b166e330cad9427b8a52191413d8bcb061a50c213dc68b22a22b8a0fac1f3011e11ec13d852913a60d3c4ba81f525120384497893709fa11748ea88ff2ba652b431e83be894f16ec5388904877f104c387889d2bf24904a64832510721564276427b83e6023c3458aef08f61d2c8a8934317a62d141da958704ba129a0f9c08f03e631ac308868b15de09ec1da8bd30f4e0efa13dc68b15de) (ReplayFast.packedGroup 6 0x3ac2308e59026e0f8a075c59901c2028607e839f1c9d00ae2cc801908d6027c2a880e1121a2414484888311a6237443681b11cb215e469a80190c92191c015843500c2037471f81d119da0ff46b98dd8813f154407980e102a616941f180871d5a387c72c822b049237cc6ec80ff1c921f2c23080a10361006607580190aa2368c7218e490c4e1174072802b9c92368c0708e4f073e262a00ccda31c8603ac724862701ca0384325864928ae34d401a80191a2e011401580f7021a35ec04996ca8057006468b804528ae34d401a8da31c8603ac724862708ba03941f98e1f01c248cc0708cd5107a20b472c82370462376413c8df28033515c69a8da31c8603ac724862708ba03941f98e1f036638dc015813b010600640da8e3f09760ff420a809f01a22c4a015c03500560b2c6f9804904623cfa088c64b0c9204ec07b96ca81d7368c1f98e1f1c8633540ab846d01d639641288fbd0726345c0778ced03c604ec08885ca83c719242a8857b1c7e3824266952a81d7055c07280e10c96192411f845f03c63764124808701d603bc68b8ced008a00cc9f3808b0242205c07b813a83c708fc01b81211fd2515c6bd8d3503c30fb40e840ff806e191c32280ff02420b6c47240199c92390c31380e5036a394c25d8018808311ac079804083bb11640b241d18c96191419681f68363191c32287cb047e118435a41658c9219142a38418828303948ba413d88e24ed2090c57b1c7e012c07080ff08aa552a08ec0e501c6390c70782430a8903fe32486470aa215ec71f8455086903866d181411aae051c69a814d1c3e053c724813d19aa17ba053c64b0c8a0c7c1a181f71bb1005e00b8c60814b060404f403d803a204c00ac015003a143c00b87230a52029c0b9803d2d0e101c1e0819b0232153447d960c807b195400a801d014e033c241850f007a12f4a308203278a06e41e08173033e001c0c095b8807b005400e80a70e46143c8f78195014a273c0538015003a143c24187230d5a195406787f5038a09c40e881730f1a1e543d0831b0742027c52e80ad087613a40dd827f007a0554040813d101e005400e850f09061c8c3568655014e033c3fa81c50b9e0a8c3a5849523861b5442880e117422f149098e6a81c33cd4b138054814b029c00a801d0a1e120c39186ad0caa033c3fa81c50b9e0a8c0b985d1040603843c6879506360e8404f81bf088a10ec13f803d02aa04f407f80a52c66470c037828d1a4a0ee468440ff8102195440786d481c3273c05340a58a1e214424187230d5a125432a8f9d014a2ec49238054819f1fd40e2827104e605cc287873b0e4618641ab8203074e518418d813923de354c42140a78caa005400e850f0e76120c391829d019e029c30c919b09ea080c0999697014a572c0668197108602dc16481e3059a1f843d540cf8a1e0ec48bf80b7019d029e00a801d002e0a740538ba10e2e1ffc4bc897712e2224447d91d5252a47f420386eb1086028c05b8acf0516196ca1b880f0445029e00a801d002e0a740538bdd0e2e1ffc4bc897712e2224447d91d5252a47f420386eb1086028c05b86ef15bd029e00a801d002e0a7428785290e2e1ffc4bb8c5f014e02dc1e580cf86021b4a053c7170ffe25c48ea897711f625e444885290caa203c2e2806f014a15242fb8407225e210c37580a30dde2c843d88afc814b143c2418723040651843568442811f04742d4854a803b023c00e80150b9e033c5ff408f803a029c07f816507820384047801d014e03fc0b28017014a06c489d89770f060ee40f88120836319540f9416592662ffa090c8ab05c604841eb83f482430dbc3f583dd066d03fe04780e1014e005c29483b90d1644ec34b897912ee2244488825916d61a645b38543269e2d32070c01d15be029c5618b1f011e005c2948173181e25e44bb83c107ae24fc9f583ab030255fc2a186ff04e62c6c54b8afc819f0f2c053801d002a173c59a8733016e25bc00e80150b9e1a644f78697002e4b544bb808f0a52033a052c0a7011e007400b801501c2029459a8c010e661aa4b4491b116aa2b7c17181e7016e2672052c5cf014a2c84ac28b6c81c3023c00e80170a5200543228bff02fa173cb6c8b1e814f023c00e8017002a31ec05340cfa69e150c5ee40a797fe14a49878adf22761a2c4bb86970d521a6460089ef0f7a1d0c346854308922f72052c5290c8a1aa44b2408f803a2dec63d801d16f600545958bc30b9e2b3c172817316561ccc1eb89cf0782514c3ca8595236202b4aa8401d802e02940478bc3159e1c3c1c785290c8a45fc3ff897716d21c3c3ff897122ae0e3c3bd96df003a05849c896fb0f722e82047c0a5002e14a4322830d011e2c7c5cd96df03c20d7c43a408f814a023c1c7801722fe029c06188111641023e18680a5071e005c294864522fe033c5869265011e21d2067c70f061a029c3ff897912ee25c44bd924f11f6455c411801d02c2033c0f780e12df60bac56140e1934e268c2e88afd1a4a4ab49af9295229a047420885c8819f14a48e086970d322c6c9a7854315f9029e9329157281a14a4322830d10ea0d7c5cd40a5802a02945e1930f07962cac32f8733002e005405b872b0ba2493c9c180a7238259d48d840a79762303c4bd88230caa1a5c34c86a9177e088c3de8741269e1a345d08d0928c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1274025cced032a393a015c06708ae113c7218e3f01fe056c1f18e0f08ea00046ab802b0c96191c0788ced009637cc15b841b0431012e34485190fce1b5a01fc0011aae056c015c52d005500166d180011aae00fc724804b1a6a056c03080e301ca04747078e431be6059c00240619b462334435800101b2355a02fc6490c8e10ca025cda3007e3924466886b23ca368c46d885711b2220c0008d5700c2038c06e80e51c1e33b472181671342387c18f8e4f03a212dc0328dd8807f368c46d88570002355c01f8d3501f2151cab0403f807223546d1803f1af601060c68e4e807f21640008d57008e192c324916b02022bdc2af88171ca638fc04984e91a2d00ae68880199be600161b08e1e8003000471d80390c9619246d180191a6a001472981b50356345c6bd804501ae024c07d8817227d001601580050c3e368c66a86250c46390c724847102ae017a015c0191a6a001430f8da3000238ec32486470c8a154409c81370056394c31286231c863924a328e3f0096113c05488df11ba233420b84950d9a34647078e59047a2e3a015c0191a6a000471d80e10c8a15dc0d585871c9235ec71f854701f6190a00ccda3000238ec66a8647020a515c2a880191ca615dc0da81b7035628442c085871c92345c71b8d7b1c7e116406b80930152234442294ed137e541c1588e0f1be6463c0a2844a8033515c2a88153020a001430f8da3000238ec01c80e119aa191c31286231c863924727847128ca16dc2b88e3f028a463c68c81950096113c0548e1f055a33b446e80eb1de2037440f4005807e35ec0028d3528ae00ac2a880191c7d001601f8d7b034e345c0008e3b000a392422c8da301c20594466886b229d00fe0008e3b000a392422c8da3007e34d42a38165279a026a01fc0011c760014724845901c2191ca2b8551005638fc05488dd120a0282015d4571b4600ac07180e51c1e390c232809e8057515c2c1858b1b46038466a864b0c8a463c18f8103055a04946ec833b1c3e08dc43881ce800b368c0008e3b007203840ab800517ae35ec0158e53036a345c02280d701260442015c157000a368c0008e3b005638fc23385c70076393a015c0e10c92191c2278e4f027a390c2958140800b368c0008e3b0c92191c32285510aee15ec7298e3f089e02a446f88dd119a21a420b80191af600147274019800238ec2278647015223446d180e1034e4f4c68b4005892a03840b081410502390a000c0191c1e000472180e701c2001401581a7035206ac6d18d171c6e110c15c922b007d00ae0028e490032383c0008e4301ce03846bd802b1ca606d40db8da31a2e38dc313922b137d00ae6bd802b1c7e000472180051c9218842fb845d0032383c07380e11b4612ec02081b31a2e178c0498d35017a515c4228551121203f2020c3fd08c638dc2ca96d5082a2c4a015c0011c86001472486210bee117407086491f42155c46e8905097603f2002c0191c1e000472180e719aa055c6d1802b1af6001469a810528ae463ca3285b70aee15c42f782ad1c7e394c70f8dd9009611443128ed48057000472180191c1e192408681a91fd2069ca328e370aa2345c71f82b92a56133401f4005806a368c23681570032383c0008e4301ce038401580050126023468b8ced1b4208ac8f68451108e38fa015c0fb1b4600d423681570002390c070864b0c9200ac68b81b51ca6050443488170096012471f8df3108e03246e8402b8002390c00c8e0f01c2178c2ae8e53036e38da000cda3000239240ab846b19aa010430f802b00bf04ec0a88f888057187c01580191c1e038c0008e4902ae191c2be8e4f09621244b4a8d192cde1f8472c829f25821b1409040418032383c07180011c92055c0708cd50c9619140208d35020a515c2db85710bde463c70f831f055a08ec0e488711bb101060158e3f0096006470780e3000239240ab80e1006a072443488dd008204ec5eb8111005a35ec3e9808d19d9010632486470aa210e2015c0011c92055c2bd89aa800311ac0208001006a00cc69a8ced02a603c404340018002396423080191c1e08f46d180e3017e38fc26a8e530c46038426c8d17008a509a000cda30032383c66a802b000237cc02f8e3f010202fc11d82351c3e37640ec8669154209b2040ccd50c8e00d401b86c5010234d46ec8687005e10a44b540bf8096038c07086490c8e47ac40f886f11ba10d42a8945723ca34d2040c037006637646b98cec80bf0ff426b93e5010100061178000805700647078da301c6038466a806708a638fc1fe84d509ae4f947298623010237cc015805e810354f40ef84cf01e9017e325864700bd010600c8e0f1b46038c070864b0c8e01f4040822b008239642398df30002114c71f84d51ca6188c0e7886910ee017e10c82b5056e38dc0d98d16808308ac07180e108c200046f982451c3e06c447095048003038c070864b0c8e000468b81b50366394c71b8623056a0864015c889039d0006024864b0c8e0adc10c8877110e207c4228001017d00666d180190082387c01594571a6a017c72485e11fd208ac1248d7b03c2376202fc01900be393a07fc4d91a2d017e2cc84b1073e017a015c0190082387c23580eb1c9200ac30f8e4f0962017a075c0f302ae17841f18ead0456092472c8df301fe3762020c24f008100ae00c85510056) (ReplayFast.packedGroup 6 0x39e09c8749030a0b742bd858b04de0d9a030c061068d03861c0837f010d037e1c3812b1375036e98d856f240d0366656803d1991035e93f904d065e42d206ac173034102fe0c68006817b2ea41ba8cae815b00ec40a40aba02a403a054c9690c09029e053881302b60b0423683030a8a0c145518301101e17141f887610ed213c48f78db9278a26f42ba856d04aa123c01182ec814f029c0ad8195058211b442140a7901e204c2e2818d227901363f8804c81430b6499d406b80d640645e0901c813f0bc41fa409b96a217e45a6409384b60222045c97712421792040c44905a63ce2034c561065500fe05b803e80cf4c5c5534025879a0092032c02f0159018e37384ea80c31e6c168405f85a650a2025c61902d9011e148820e808b092c1064003808a000a020c7e1044900fe395824b222e4b3201ccb2b07722b0a01ac10f28d500a63ad802880670ca456c402b816e0a9453683bd08d60b62014d0870eb63ebc1b090be804f1d2c055402181c6419200cc24b2c85003e41d939e800b05741c285cc800300046ab80191a6a03e40108e49000a38ec0158647001e0102010c02b0042345c0148e3f0002355c00c8d350c92191c26e8e530aca10e446b8861129100860108ced0002355c00c8d3501f200cc02380268053008467680011aae006469a80f9006600ac02384d91a2e009e06a808b00c9008600c8d350002355c01a88d710c2252401580051c761f4c0148027096a11ac21691790e52457c71f80210002355c66a85510aca394c31a860d0b8a09f47b54035800a38ec015915f1c7e1f4c01480271cb2115402f40278056001471d917904ee03c400c8d350002355ca868dd9004e220442989a1065a387c0ae8530804f006469a864b0c8a08b49f78df31416387a00cc0051c7600ac235802702b6006467684b501e21f4c2168087005a540cadc803f2635006601a80191c1d00d601c80051c7600ac01a8e5908aa010671f93a11c9d00d601380051c7600ac23580351092010401f40358072018c0008d571b4600d443480d88083012c01540358056001471d846b006a009c01f80ed1a2e022c44180330002355c023864b0c9248a440b955b01ee0ac415b95b91be6029c6bc4039806a009c01980051c7600ac23580011aae011c07080392452006470780df1056234c0208e59007e012e07695251a2d010601a802702b600ac323864500c10066013815b000a38ec015846b0002355c0b380f31d5a006201cc035006600046ab804701c2207c06e8da2806b001471d802702b600ac11585451c1e08ec11e82351c3e39646ec866b1169009e01580051c7600046ab8e49006a393c9d08e3f08a6009c46b8da310c245ac0494035805600046ab855b0abe394c26a8e3e805700ac019c0350066012c69a402b9c86368c07280391c92001471d80011aae038432480671ca618940208d3501f20724434886b10de237442c887d11e6377ca4d8e3f0aa200aa020c04100d1019e04081af00d100ae1fe9535092a491c28180671cb24eeca9b802a810301a472180011aae345c0208d3501f202040458ced0322393a034cd7b0152023467680a1109e21946d180011aae390c0028e3b0072392423686e70efa393c25e81952a6a34d471f809b08a2027c2a480690aca23dc72991d522ae18c42ec909502d6387c1ae964a815300046ab8101008e192c3248819014321ac6d180011aae390c07280d8813f19243239176807300e46d1408181b600046ab804700cb192c3248c688073390c31380e508ba001471d80011aae03840e4886911ba009c71f9535092a491a013c6490c8e157c21a40058c92191400280271c9211640ee84171a6a019400280271c92077469a8e4f1b4600046ab818d1af60404323800f1c7e136426a8d171ca6156c9c44027804e368a015ce1f03a23762013c02b1c86009c31c8e4e804f00ac7218471004e05a470f40279c9e19243228005013e33b401c8495082e113c71f802b1c86009c69a80011aae03e4050403981ba00ac72180011aae009c69a80f9007202042278e3f0143136468b954522d9027e0158e4308e200e4070819127a212dc6bd809f0102113c71f84d91fb6345a04fc73b19aa038c06b8e0f1a2e1dac2698010810300046ab804701c241943668e0e805700e40008d57008e038432386450056387c6d180e501021f1c3f38e59047e5212040c0050c92191422b84171c9e12746768081032235ea040c457004e34d46d180e50056387c0008d5700d2171430f945b06e23df2034c0011aae039432486470aa20a6c8b88e3f0c4a15cc729402b9b460574727802b1cb211d43f682d4805703940ae86490c8a001422b8417093a33b40138d351c9e00e40008d57008e0384323869700561f1ca42822b046608f411c8df31c1e37640778aa30ad500ae072815d0002355c02380e1032235ec2fd884f075e0c7c8f2886d105a08ac1c64027800a00e4324864502b6009c72c845b082e368c0158e1f00ca00046ab804701c2191c32281671c1e08f40718069121e018635a87c7098500ae6d186490c8a00140138e5908b6105c24a8039013e383c03086cd1c85009e0ad80390056020472183e31c1e009c70f8da3013f08ec0008d5701c6546a049c18d1af5009e0408e430fda009c72740818c8a1924002802b00c2105a032ce4300c3)) (q (ReplayFast.packedGroup 6 0x29c0d081a71f81065e1f983f107d6147c3078196830f0fc41809385030d077640983f1101e0fac40485b30bea0fcc30984bf032d06660bc8aed076e082a0c5d1f10fca1d7c57a4055a7222bd486480551e6a0dd41dc9664830f06bc0d0416787d6059ca23417b860208340aad17f088504be1db8af4821b1d2c4dc40ff849203fa02cc7b90acd015e02b80590bfa461a022c9c507a227ea00ac33902e61fd48a889cf160e0f041eb88090f1a0c243ca87a106320c6c1d5859504ae1bfc1398187031604bc0bc85f50b8a143c0228199033612f452e81dd239201ac0aa83f500da0b8c1af817b021a0054614417b8bf214bc0bd41dd960e0f041eb81730756095c4e7879506121e348a887f50bee13a40dd815507ea0b8c086852f0f7205ee5a3817a821b07843d9817b12f22d1c4488529021a145c5f08c3c833305cc19c83d7139e1e5418c83c10b2a0eac139818b160e1e3418d86ff030e17d4022812f061220248a881951086101c0bc817b12ee23ec05d81e102223112008c0110bb904be0b9833907ae273c3ca8319078216541d582730316061c384831b0f421e344048b0722a204bc8e481bb09d2101420383c107561bfc0bc85f50c0a01140bd897711f64a5463b412f82e60ce41eb89cf0f2a0c641e08595075609cc0c581870f1a202458391510fea04bc0aa813b288e0fd43b793292ac605e41b581990bee05ec4bb890318ee1ee489a4199817a01b20c5d6d3026e0d9cb4a89bc82f7462c3fb4177ab022d62096c1f10861041e09b81be81f7089c01440ad8632077200ec27705064b147f24013825a2c846368107186e4a0c4bb80fb003a30040098161045a32bc9ac81e1033204942714013803a3004187812d16420f2c6368107186e4a0c4bb88fb12f223ac07d881302fa02b430f819f0232004c1da82231472332c5cb8125195e4d640f0401396420bcc9418977115625e4475924f0562404484d80130666088c51c8ccb12ea1d440ef412d820e30dc941897122ae03ec00e8c0104b60edc8cc812d2261041e00e8c0101f64c3c59083b7232a25c48ab825b2a6205840c5919881f7204c0be8711015a00746008b6d03d62c841e58177186e576c05b81a102c2041c10e82232bda03ec0ff802a82ef204c0be801d03d62c845b68733180209743888495250625e4491817b044605dc1e58b6d0e661c443228647199633442c294072636481c3ca86ff138654d434a417ba50625e4409817d003a07ac59083cb16da1ccc600825d0e220ed4000817795e61804657412d879e56ba00ec813015a0f0426d817d195e08c40b0817702f604b41ea9313254a514c3c68031046608b400e8a7b199508ce40980ad02fa08c40b084db046632ba096c813015a05f4118816109b632bc0968b210467173c11642318782478c0969151164108be1db91ba845b0eec61b41d38d96107c0e941018e3a14a40804225833612dc0cf421b841a2eac679860900360b8c2df85cb0bce086c1168225068108b61a98c66844b0f8415f421b86ee27bc56f8b0909be300210cc8631eb10836407881302f107de2858c56824b191409240b18e564b4c058803083eb19bc94141f3825a07bc4058b2083df1d2c1cc412d83de006c3a5812d07d207ac05681810fea05cc4e7819f0f2a1e840a241ef878207aa096c74b003609dc05681eb07ae0fd45d583d7030205cc583812d033d07ae00d90c90e2a2db460083b703c70c3c97041e18036324a0efc413197e12840f3968283bb1e8418d8a5d0061076e34b8f6a83b31a645b891af2505065ea2384af07ea05d43f996cf03821cec0048c7f2dba065c066922506b1074600d8bca839f0f6c68741c982361fba0dbc2f10436039a0d9d5972b36032a0abd457069a01840ab963283634cbcaeb83ab07521bfc139831b152d06660318c00817f2d5c05f419188ea0574043411b87060fbc309811a82473d0c7ae86271eb5046e1f983e90fb61f8c0ba84bf0fe606fc0e0812302aa076c8da93f32a3a4f1c9c28358811f1fcc29e8e92811b353c0e140898e962052031c0c3011205e4405808902f206141da8527011a25a43fd962f12ee4324a01831302c2018a046c0890c0205e2044c185061a0ed429387fb12ee0234b1787b906260f3c2f586e90dba02240b0801b0a825b3c864408d830a0ed43fd897711f64d7c08d92950a4e023c425830d1242240c2a8861f0b8a166c3d883210bfe56ec26885ed0dd21b740008e9708b60dec044864b033233ec6df808d12c50616111801b0309062e1e795a0810302042f391cb269e04dc25d82470a2506165bd80c31729035e06b8bb282db1664a1a416b8e96054e2eb8b0707ae18240b983c12392067c0c08153025905a66468217169902463ee8fd080e303447aa404f809e01c4311809082cb00f45dc41518356446a0a0cfbd241104f630c83a68277055c13f41258a4e0c4a090c7bd00c9047634c83d88223586c639410fa0c20cb47b3410d8a5214bc5c440ab81564002065d65724ea087c22340af82e2032c0574105832a3d32080c47b2e022eb207fc297137103f63df848a81f757b439580b70a12099426440f9936e146a07bc103067902fe0c580be80e301c47ff40f18252066a00cc421003103be1ec803d160503b6448924f0c8a096c1d9913710662444377874f09365b8a075c6fb2841) (q (ReplayFast.packedGroup 6 0x620b3cbe90031056ea24801882b31d2c9ea4155928e00620a9d26d0031054635c8018827b203c00c41338eda0062097c7670031048e39d8018820f1cdc00c40fd8e4a006207dc723003103de390801881e71d2c18340df8a32006206cc5150031035e2878018819f204c00c40c18e961cb204dc775003101665b0803d16a1012e2fa8a868073012c4078038809705cc01c87f500060f5c1e0933522b6005430e83ab033e03541fa86f70dfe1c240088159233900e61eb9653007101061e083ab139e454c1a88593074a0684a2b8fa480730f044e783090f2a0c6c1eb8173265e02ac0a9817307ae454c00d803907ae05cc997861d07560e6437f87f500960d9c09e80c900820894822403996b2026c5a88039169a01645a240ab803613e400540a789521d5a015c3cb0055022e30c808a81430f0c06f409984a60642048c7bf0c29022e29d821480eb03dc163405f8c120f5c0b989cf07820704997831b075603341a885f30a1a148c2064055a27650cc4b8404d8c32017a00cc01b18d6006c00c404790424c344ae404591ee23ec43a8977261900b60ba80fc803300b45e1801917fe0f5c8a883c102e62c7c89d83b912ee25c40008029192206c428f8ccf195a00ce294931e803300b45e180190c3e0c34019897711f601141e58815008e3244b269295199e101c8c680d9199205d470b92971869011e348802d17860ed4022803312ee22ac06c82a7008d01160168bc3076a0114023c2bb16d501160168bc3061a2c7c117816100660e3c00c8045199e011c648804d01b2022c03a817c809b00b45e1830d163e08bc0b096df079e5b3a023cb1f005a2f0c584807501b233249f9889d186901160168bc3061a08bc0b0803312ee5934b7d8c90806700b45e183b50ff500b6022802d006632443df804709de18640604047805a564c5ff804507063dd45b5803319220f4418783c703f2332496a897712e2455c4b6816101fa32b429493192d42333a022c02d2b262c22019c527005a564c5ff83831eea2dac3dc830f18de3324272931b059e333a016cb1f005a32445838bff076e096cb60830f12e25b7c8ab83d12262330c5b5402d805a2c1c5ff402d963e0edcb6089770a4e0f2400083128053149ca194019803220440a98029018605f2014c80b17fd00663268cc080170f5c1e0800b07ea046c40a400d80fe01ec07980190141002e1f5858e8007006c40780a7000617cc00585c50a1e416439d801507e21c8c24a830105f61d2c1f5802907e61dbc25581991cca42f480c90f9220a07140a6845f1b2e003404c80e51b5e42140ca8a3f0c1623c2006d0f91dba00346d79249021500a605380030be6203c00a800b005a17dc2e2850f20b21cec0bc83f1092a0c0417d83030e960fac864804515ea1c7c895897912ee25ec4488921104600a40c283b907e61dbc0558033035e06d42748091039a011c0ca804d038e21a442c83750bca45ac7c9404d801a58dc12c8b38808f029c00183f10336057c25e8477058100ce055802f1cba048c01985af10a2393402387d68067479443788f31e8214141bd90b08053002c053850f000617cc82c873b07e20fac01484f3005e0fcc18082fb06060d34225861b0ede1e54a88932a805f0634820402986020bec4078003002a2bd438f90c9014e17cc005802d0b8a1cec0bc83f105c6033427480290f1e1e6c1f9876f0696112c34781e70f6610c410589ef286a380c33d8e7c80530fc418082fb005100b640785c50a1e05e41f8830105f649b4099817b019a00a60e283f32449002e053850f101e000c00a85f302f20fc418082fb07d618648cd820324da04cc21e80cd038a0b044588107031a165c0aa818525660154019400387e2203c4098003101216ca001c80f102605e4067830105f60c0c18283eb101200a4001815b0581000e1f580a7101e204c0bc802907e61dbca238809005a564406782fb06061134ae08227005e0584b69918f01f61f948f88d5d223643241c881b50b02162459a89ef0016008c15e86a71b2a000c6f8402f86060fac17d80a7101e204c0bc802907e657041139447101200b4ac880cf060200bc8c7804d0312035c07dd1a90e09035e3f291f1223604bc0da85810b122cd40058023057a35da026d0bb02a20682017c30307d60bec1f995c101f500a605383eb005a203c40981792b22033c180802f009a0b0409b83f3030a035ca2a8028809b0fac404830105f6203c18195c10a3a0fcc0c28227005201342bb818a809b014c57a90c907720dd4173402f87e61682016c80f014e204c0bc9591019e1c8c18082fb06060c141f5802d005e24d42428275058201342d9815b033e06940c395e307020d240b3853e830f0c04994880f030a0fcc06b415b837a056c09594470315033e0538301101e0fac1e094531012594c4e780a510264ca43c6944f019e16ca053c187014e1a441f585f707e20c040ba8372814f061c2fb880907e2203c0538813032f17d42d940a787e20c0417d880f060a0fac40981790bea2a1c1f987730ec21da4acb81332236095405395b90342069c0f54187901e0774404881302f20fcc3b987610ed2065c2fa83f106022a1c18281e1030e029c8f881ab0342079412a41ab86020bec1f58173035645fc0f5c44b005107861f88301150e0c141f58133220e434c88d825506ba) (ReplayFast.packedGroup 6 0x1a5c4bb8cdb27ed01ce0bc8073027a002e00d800a80e7006c5f7406982f20284712801b00d20f2c5d880731902024c64e852f22a22fbc1da800106264d0c46080a726922d62049c01b0fe62ec4034813d091a1f7c5ac82eb00162fba039c07300d21ca409e96ab00362ec45f7801b0e2205fc0e58b5880e7006c5d88069027a1c44039801b193a007404e8193197a191c3db831122a22fba039c01b1762173c9878bef014e05da034c01b027a2ec458683b900d2004463d8b59227625e444888990cea587c0f395bf197901a600d8bb1161a04f45f78069281a231c14a406980362fbc5d88b0d00d204f43888b131986024a034c0690f7a1aec039950e80d3006c64087b917620c2c586813d197a04745f7801118f62d64b0f8217112e22cc49e931f00d20db208ec01b197a2c3400d8bb11902047498f814f92ee5b0208ec5270139028600d8cb70036028408683c9070604f4586811d029e32f4adf81e708622c1c5f7414f80360f2409e8383013a0474586814f160e2fbc18796df2d8210c4589897703ce0be417b964d241216b4640414f827a0e0c1e4814e823b006c17195bd2259028600d810d07920e0c09e811d014204ac1a481e7161a2fbc01d89e10861047635d86cb0d2e04341e48383027a04740a7c03b07e9047600d82f1014e2d6444a8cbc821b0e0c1e48205263608041a486cb0256021c16c94f480cf0f041eb817300cd037e09e8178801305d4309800881b3036406f80e0801f13f400741058be20072074c61f07ea204431f821a81a745645878ec92a1635aa056d5e11d920fda053c0111625026e2d0815b033606a40d6815f037a021a04bd34f07c64b42044d14b003900ce5e9803313dd010601c8376803b006c0208c23013600740e8808907921844607897711f6025c217935f0232139c18780bb0706306c0ba81f2812f184460789770792139c1878383005a306c2949319186214ec0f24089803a074404d8711170e0c34ab5897122ae025c04483cb15c608bca068161239a029c020809b0e2200745c381d1184655ac04b808912e2455c1e58ae3281a4734186822f02c25b3c05d8c1a812f0f3c1ed809681132e1c044801d03a202b412e9343166d02b600e81d1076a026c186871122de4d0c00e91cc8113010400e81d1170e0ed404d80892ad625e4448830d0e222b8c12d822f2dbe05848e680ad0336068406896fb005d02b60519385051207040dd82e307ea03ac01a820914e90076020809b02e60f0463d8b0722a20f5c9f58039170e2b8c1d5801d0e660b94ac286f7236202240ed8c2a8137026c0e883c100222c1c8a883d7027a2e1c57180150772436a053d6fb085d026e09e84e68083204440580412d45025eac08b36808305cc1eb80410c0e0d42042c7530e661cc417a405f8d56433422b90c480af000c04d404985e60f6c10a403797ba0f445a640199d7a0d84765401187820f3c00c800307ea05cc99a813d2c8e02141d582730e121bfc37b91530fea00540cf81a10a5a0644008401d840e4ca41fa4019879e514c00d8c7b02e6454c99a83a90636006401c83ab04e600c437f86f704ae1e54184878d003a0b8c4658189030e4ca401b80491f7a09440dd810d2d91012634786710e221ccc024958526fe2efa024cfa91772328c66283b92276085c3db8fcb12f25bbc4bb40378e6646c40328697163619c408e401d879e514c00d8c7b02e6454c99a83a900320eac37b878d00be0fd404483890716081c3f487eb0ce203bc1e783a90f2a0eac87886ff0d1e1bdc3c69453040e19c438880390e6609cc18d80310e121e841c782e5006e0ee45d88049003a029c27e862700ad00761fc801d01d23afa02bd0ab012e02d45bf4049871e0f3c1d487a107561c24a298273063600c4103803905ca00dc043844d2442015c027936f0a0202b4313906b2156217404b80491e820412056c3f91fde06d41b18f7080af40fc8348283057a3b3478780ad270900de7fb90991f9a40f484e8057029e00dc11c8461260e47b484b80d32442021a056c41d087602b210ac11b07e9084e21f9458841b120c2628c2e822f04a408b420b8826127a101c711090e1fda040c607010100d62c081b501d60b5c01a829282971104963400f8296003a0f5c7b3061632d40238966813f0f6c04f40758e0e01d20f1c1750be907863de86972a1d00ee1e483d707b60f7c1e7803b070620440f181e1225a24cc2de82e50e221fdc4bb8971061e455c49c816103d62bf40a880bb02322c0c0f9c613022907ae1c1802d160614a498c8b1b03cb4d3c6bc91ca83c72b0c3a3837683c30f3c1ef83d7007607841ed871103c61c4439983b70fee46c44bc86971132469410884c1117d07863998adf0e2a1fdc8d889790d2e22644a2961f042213044f7403b87ae0f6c1f583cf06820774044861f0076004c0f08adf13f627dc60787b30e221ccc4bc89771132248c49089450eaa1d5c10982191ff9078638883e103c507760f98933018616f20e2c4071b21054660792c326bd035e0a8931a8157035c286808880331d2c055400b8e96002a00ac015003103fe3a580fe8007000c00c40098012006203cc079003106f68e8801883630a8400c41af89ee00620d5c5210031069687a80188323467400c418b8e9641120c4c74b1755061e3a58cf282fb080c00c417bab56)))) (q (q (ReplayFast.packedGroup 6 0x4d0c03441258e664d0c11f405f804e00e40ec80010e2207d434b8073269e024a021c17f047100ce322841303be082c25082e30dd61b9424c40298472091411f80372b0100060008b0700260e0c1e589930e22004c000881100721fdc4bd882312ee0f2c1c181f9021a0c7c2a8827700521664587915904421f9c0ab8033032a452c27d86290bf2097c13981250c0900ce2cc871100721fdc4bd882312f2248c47580130f8e00740c5966f09fa24ac0f0862f05c6038c4fa8f8105c2071c399886d03ea22dc1be805f0c1641d2014c7110026000440880390fee25c48ea8979124625dc0868383079607bc019801d09fa4a2c014811902a2075404e86050c8a010c18987f300e614943de82ad0bd100ce0f787110026000440887f712f2248c4bb810d07060f2c0ca84fb005200cc0b68f0083df1c440098001102200e43fb8979124625dc1e5838303f2043417188cb03c200740ca84fb00521d5c08c873302a201a20f0c0132dee32c439987310d2e07762608246832b23ec009881100720f2c1c181f9136e4f3c05b872b049609842638407252a075404e8645062505b638880130002204401c87f712ee23ec4bc924f07960e0c0fc89b707d605b427d84fd003a02dc39587a90496079c2638407252a281c0ea416d8e22004c000881100721fdc4bc8923021a0f2c0148119032a054415281d503ce4ec40218b5503c201ca014c01307061c441a48c7503ce58cc34b8b550ea61ccc0a7400182da1c443fb897711f625e447580290796454413c804902a24a5408c84070002149cb618175003a066c27e80a309461b9c3dc895e80031c4401491510092054408c87f712e247541e58001003a02dc641816129120102024c0a7013a05fc0344029802603e4987801d18f60f2c0248001a50625c48ea928b0c0a0a741038029076a0002020c04104350756009810d014906de17e80128343004c3f5859081cf1bcc073404987960124009416d804e00e209ac1c710de3d04aaa854e825318643a089d90115040600984fb0b4627843ab407580261efc1f58383007626dc05b872b073641cc0cd853900e903e6408803881e305bc09a81bf09d206ea074c0b50a225812040c0d10e920f6c30c89ed038627640fb81b7010d009e4088013802607bc3008081004e004c04081ef26865734a01801d02c209045d68781045e0282040c1ef0342180410d809d2b9a500caca801c808307cc0bf8206802701040f786010026009e14086048027010400981ef03420a3412e8733004e1a5c3048711181e46c44bc81dd12464e0c3a9801d09f62bcc0ea877702d90106013869703de1824009871100821ecc39987f712f225dca1a8923124203c2013c1ef0c12068430080130e2203e410d8041013a1fdc4bc897711d624fc47d89212db627bc04082451b0a167414395bb0d5232d4203836f0526072c995931b0792007401d810101d2009a07cc1a100260a3400980c3061e1ecc0f7871102fe0f4497083b701f201cc04080a703de068430080a90142024c98d852f18de029207ccc99002503c6094946c81c3040c07c84230a3603840b780b501e10a860de82e504390a563d98ccc84cb0a540494013802607ba0d0c16b03dd04a62cc8026817f0594103403f884219ac201894280570f3405b872b04ca00fc0958129005613240ff81ef035500fe05b907a80670f341c181f9136e00fc086872b016e092c2658401020604ac01582d9067e475c38380b903421efc05f401b803600ca14fc01b2311021600d8084806f006c01b429d803630ca055c01b0155016600d805883bb006c0ee40138036004a14dc01b092d065e00d81968533006c1a040bf803602fa14bc01b07c105a600d816882cb006c0b2429580360d12077c01b01dd0a4e00d8c5c817b006c05e40a9803602a200bc01b002d00f600d803c8523006c30b428d80360ba2144c01b0b650a0e00d85548503006c2a0406f803601ba003c01b000d09f600d90c884f7006c57a427980362c0213ac01b1a4909ce00d8d2084e3006c32e426f80365bb2136c01b22fd099e00d96ae84c3006c9b8425f803630a2129c01b14d1094600d89e6849f006c56f424780362d9a122c01b17b9090e00d8c8c847f006c5a6423980362e8211bc01b14a908d600d8a508467006c665423180363002116c01b19a1087600d8b2a8437006c5f34219803627ea104c01b13ed081e00d8ba883e7006c5a841e5803631da0edc01b1951074600d8bbe8397006c5bd41bd80362b3a0dac01b164106b600d8b02833f006c57e417980362c6a0bbc01b17e9057e00d8c86829f006c5b0411d8036328a085c01b1771037e00d8cc481bb006c63640a780362e52052c01b18c1028600d8aee813b006c5e9409380363112039c01b18cd01a600d8b4480cb0374085886b243e1f0a01cc0df003601cc5f7801b00d2004463d83c100720f5c0b983ab04ae019404982e5136a32f2049c01b22a22c32032c9cf0f2a0f5c1e080a518f60192039c01b00e6327404e801b071e024c589852900d24574187803d2dbe0f241c18b0d03f231bc3dc87b719025a8465e4093803614a4187806918de1ee43db8c810a7632f2039c01b01262c3400d807300d20274348814f024a3202049c1792296007408d8069013a02840498c788143101c20996c30039024e29286932506) (ReplayFast.packedGroup 6 0x9340ba86012296184c0c583d3037e0f9413540338d22009e007800103e606b40138b07040e5614019811c804f003c0f9821b07a2009a019c001035a003c0f98711063e44ec02089790022019c44c961f03b5009e00080330435003e007803507e2006e1ed80d10c32039c0e1400f804e00e463d8001003609b438887fd12e247548ab96f5001e058401f9489040e086c96f81ac801f5bd401c8c7b0002006c13687110ffa003c10c823704a2010c129400f80ba31ec000801b04da1c4401c87fd12f222444bd8823006a0fc41ed849304ae5bd4b4e804b2c6e5a7c10880d10de62c54234897122ae47544bb88ab001e08d4122823903ca00fc186816300a201547a491e5225e016c4344055803608e463d8245061a00041368013066a07c40af87a52b7e12b2007cc7b0002006c136871100721ff44bc889112f6208c01a83f107b6124c12b963712e2475400782070bb64bcc0a880a6801f00d41f883db0926095c01c8c7b0002006c13687110ffa25c48ea800f043614bc8fe86e700a9003e38880390ffa25e4448897b104658dc4bb88ab13020c3400781ed00be167c1aa405f8e2213fc7a09307029a331a02ec03507e20f6c2498709162a5a7401c8c7b0002006c1368711002618b427d84fd1ad600741d186ac801f00e438887fd12e2455c96f897b104625dc455897911220a2ca7384270146052408c819d00ca18b431592d9001d01460f481d6809706f4127819f035a010e18680ba807f09b40cf824525be08e201ac02707b600d463d8001003609b43888013007200fc34b87e90fce56f400382e30ffa364c4bc89710dca1cc449191d50db632c427d801d0be2034423480430d7600bc0fe80be8087090c8fe81da807f31ec000801b04da00e41ed80350e22004c01f801d09fa1ff44bc88eb00860b8c8c286e50e5e1cc424f840708d221fc060804b03a2037c4f780ed02f1012e01c801d09fa0f6c00987bd2c6a10fca87815905e20b1410f8e4701e20da2021c3db002608540db814e807f0f6c00980d1007e0fd4074969f0de6084c0d1403f8026006c00083db08d258c48a58c7b04da00e401a82e307e600fc13880ef017e010c01e815f0b36054408c87d68087086c096811c807f31ec000801b04da00e41f982f705f2004c1ed84692c62524c4bd882312ee23ec241914b01a200d43888599015a09c42fb80d304ce0d5431596fd0d86152c28084ff028e04d40b08119114a4c8c1f38206806b004c07c803f05f201ec03e807f003631ec00983db018e027c07587e30fd2073c3a192750366031401a811f0196044c0dd403f80261efc1ed803f2b7a0e240d187e90296343a01fc03f0036000400982f70b5a186430f8c7b04da480c04085f4807f000400d80130fe6046c29b95bd07b622140ba8bfd0c1e0be437a86fd04aa0d6200dc03f00360fac1718013102200e41e4838318f60004388804301420a6c049809d04b61ff44bc89711122248c02e91d52b4e0a1430282910146079c8fe801d069203443728101005e0832021c03f00360bdc1718013102200e41e4838318f60004607897711f6010c02882f100ba099c025811902a2152c0cf82450b3210c40f392088097186c2dc804a80bb006c1f596d080a30bdc1f583c900260e0c408812b02ae186c0288a870096078cb2d808c80a30f2405780e08087004c4088039181e25e44918977007e0e0c1e4801b05ee0b8c00086970fce46c465880070dc61cc400e85f104ce010c0958c750c360c24244895f0f72090a021c013102200e460789791246006c17186971962007401f83c90fce001c2f891b10e620be463d85b10486076c4f787b9040500fe00d82f705f2004c1c181030b5a2fdcaf189f907c601c2019c747035900c600080a100a2027200dc01307060f24ade40018036000400987bf07960e0c0fc810d136e2ae430c8367006216342e085c3034226f40d480752cdd00061e5801300360e0c0fc810d136e4d0c6078979127e000411f815f2afe090c55c81210061006e9a1915100021c4401480910796006c17f82a51b4e4d0c8a8871100261efc5fe8041007a042c3d2872903f60aac383826902120d5c18e80b8803702449a18c0f12ee4544000871100ee00cc8a580410036010c0009151181e25dc3889343012201dc019914b0082006c009803d021608042dc80870f4a25e449f83cb0b5a04dc5fb84891cf2296434b803f02320a7c97481e7084d006e00982450396022c00d40338122009c02f93430072303c4bc88eb22a20f2c388801d09fa0174019810a80bb009c01c801d09fa4d0c6078979124622644758001079609dc388801304021ca40c9822703c20b8c6d382a51e020aac0fd83cf04ae021434b874f047a0abc20384a12aee127c02e847d284a0b0c1418bfd02d1021604281250ea50246013805f268600e46078979124623ac8a887110026028c05b801d09fa1284389840708261a5c157810a80ef004c1c4802700be4d0c0d1843f044e2ae401c8c0f12f2248c475915107961c4403b801d09fa078417181df054a042c0fd872903a61b2c1578263012210940a7c5f5000d01de0098389079616e41f9807680bf4d0c02f81d522a204a638880488087010c11f410b821605dc0bf814e80bf000400992d512f224fc02f801d261e024c034957f025201ca02fc05f0e66)) (q (ReplayFast.packedGroup 6 0x1ee4022856926be04c496d400d800e2c1c0158039122620843fb92d52506006c36f801d001a47f400f811c801b00041c083c901b608140598154800f000400683ef001e04f44cb800706de0054008c03904f200ac00587b10966259c410804725060414130400d8002003c09e800300720fd478083c1030a006c0378977124232d4005c001005604f406e806304610016000800d00160f2c07e800f00060fd409f800506fe0e0400880070246002406c80c900ae27e40be85f4800b00040028003001a002c1e583f506de4d0c009801d002e4a0a009c001079603f409e8012802f000409e827d001e00e44bb8921096600da002c0010006003400583cb07ea003c09e8039000a005c4cb806b026600240c885f4802f0004001800d00160f2c1fa800f027e00e41bf83810022036403540118002003c09e800305be008a002c0010006003400583cb07ea003c09e8039000e014c16f899708e20012006c3c10022005a005c0210792002c0b08279001a05d4007803904e608bc13a400d80420f2413c800b02c20ec4007800d22c61fec1ff803e8017000401081bf07920ec4007813d0072070401380cd01a2006c4bb88fb005617e401680a90fe631e4a51878b0f26007413f800b01064b3c0d7402d8002006c4bb88ab11f600e413c813d0246061400781e711620cc405e87f32946123400e80f501ee002a015c001001e04f41324027800200841e4813d001e1714a2b802728aa00ac11580290002000c81790a922063d9c84880e323ca0ad4177402b8002003ca2b802700420f2409e85c50072083c66f80f7024600a474f818301ea416488d40298002003c09e806f0071009e0008021079204f40c2800f0b8a0fbc01c806f021e4342010c00100060fd4000800f027a000c09f802105be3f0c0ae80238132050c55181a48043003c09f80210046515c0d382252cb5008e01081bf0002003c003813d0156078a010c001001e04f4091802128be054c0cb4021807201ac221800106de003c09e80d104f609f43d9912b12ee0664988401f800204f42f8802a801f1a44007401b800204f4895826e802702ac013400f8002005409e80030152008c1d8800f01ba027414d83b501fa004c0c2806925a600941ab801b014a4ae4026807280370004277931b01ae007434b80730e3a11ec00f400f8002008c1d8813d002a02a40018529003608c40078297061e088c07e801325a6009414c8357004208b40838a9702de04e408b4021800204f43db82b318de1a5c98d82328037000409e8015015214a401183b10072169c00d896711f220848db854b25aa1fdc941912b02c20464149870d003a09bc11284ef004d006e000813d002a000c00d8299052a00e42d380a90a52008c1d880c30f6607ac1bc82090432465c0c28697269e06444f782290bea085c3528ff5004241b2011c001027a0054054803900061fec4bb88fb124200a4118809d0f66169c0888529199a465c2a58cb5080e0dbc34b8119030a006c08183c9069a0a640bd87a1004500a6000813d002a000c00d82bb0531009e000800302ce02dc03c8991051d0056000813d00061fd41e0801507ae273c0b983f5075606043ca87a1028a0e92011c001027a08c401192b902ed008e02689ee802f0004091813d00721fd400a83d722a20354029812f01560aa2009c0010006006a007c3b5077208c48a881b4801b05840ba81ad045e086a005c71d04e200a408540018016003400980170026003c0348023000205ac01c40018002003400980a707720b9412c87332362524c1ca869712f2079c475802c8003004c00080a080470034009800f0251004e00980f90046002c2948c0f12f223ac4bb800d0ba2003c0008013004e087402c802d263e51540ee40278016303c4bc8899001a00f42e8800f00021c44013816501de042c008961f061602ec4a280df0f9a057a013c7330046002c2948c0f12e247544bb88fb12f2248c475800d00021c4400987a5005a515401387572dee00742dc9619080e4a542a685490b321884991912f02c21b9c01787ad0f7e257c1858238805f046400987ef03460fbc05a819a804f0034007800100260a8417284c1004d00b600987a50016556443f81c50039008e6078977001614a400685d10002004c01181bd01de1aec013d31f02f1008e34b8c0f12f2248c4bb800b0a5200342e8800f00262a0c10e80590d764c7c123400d8016003c000801310220e0c1e48039001a1efc01d83f505c6062422580230a52303c4bc8977124623ec0f0801d004e1a5c8d887330e62091c2418619012d009e08187ef0b32152c2a48119080e0d249958a9a80472c1c007803100d20f4404e400d80161744009881107920004007838300760fd40c381890b8e001c2fa89b700c2009c12480ff1f7203cc01781bb18ea05c43cd87950f420c540068022804f0d249048fbd005d002e00780010026009c300817500160e0c1e4802d007608540c4818700c2171c0dd8fb90281002e013914b008225dc47d8979006a00cc0138601001600e40078711003a042c0218029a52e00a2021c0270c021c44005800f0091010600080270c02002c1369492806b248c01386010072004c02080350d2e1aec044800f0e2207d45b88733048d010663e8026806b004c3d28033004e180400587f30002023c0e491590276) (q (ReplayFast.packedGroup 3 0xac1f481e30c2643b48688fdf053602549af400b80020024001c001000a0fa41f28007136e04f400782890b8a000c01c819701f60f6c0058277004a02dc3d480b103fe4ec40ad809b0256515c0c681ab010e0734b0481b9009e01b4221823b0032502c0938fc88017000400283e5001e04f40cb8015000e0c7c0018039005200ac054801b12ee25c44bd88fb1242475441185db0c5218ac072819125e61a5c9af85ff01b9001e00a8001000a0f9409e800f051206140088375001500160008007160e00ac09e8039001e01bc1e4831f000a17dc00183f506de0034480892712ce18ac31484b301ca03741188527061e) (ReplayFast.packedGroup 2 0x2033c00080050072003c09e801500060f6c1f2828920b217dc00385c507d200ac2fc80a90fe605d40048115003604640c78977019a23ec912935f03620a6c22140038002003c09e803900de000400283e5027a003c14480390016005400d897b104618ac2e2862901ca000c2f8897711f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35923 : (runProg 6 (evenMask 217) (s35923,get4 s35923 0) p35923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h27 h46 h58 h62 h63 h64 h78 h79 h91 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s35923 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z3245 128),(R Z7434 u80 80),(R u1 Z4 1)⟩,⟨Z903,Z4480,Z903,Z903⟩,⟨(R u65 Z1694 65),(R Z5585 u63 63),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u103 Z2429 103),Z6430,(R u103 Z2429 103),(R u103 Z2429 103)⟩⟩,⟨⟨(R u68 Z171 68),Z3493,(R Z7593 u46 46),(R u68 Z171 68)⟩,⟨Z1090,(R Z4672 u63 63),Z1090,Z1090⟩,⟨(R u53 Z1891 53),(R Z5801 u63 63),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2639,(R Z6640 u46 46),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z398 1),Z3718,(R Z7787 u46 46),(R u1 Z398 1)⟩,⟨(R u96 Z1223 96),Z5166,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2050,Z6018,Z2050,Z2050⟩,⟨(R u117 Z2747 117),(R Z6934 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u79 Z637 79),Z3954,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 Z1432 96),Z5358,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2228,Z6270,Z2228,Z2228⟩,⟨(R u57 Z2928 57),Z7212,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3331,(R (R Z7464 u46 46) u80 80),(R u65 Z26 65)⟩,⟨(R Z964 u91 91),(R Z4564 u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1744,Z5690,Z1744,Z1744⟩,⟨Z2459,Z6494,Z2459,Z2459⟩⟩,⟨⟨Z225,Z3547,Z7673,Z225⟩,⟨Z1119,Z4697,Z1119,Z1119⟩,⟨(R Z1946 u46 46),Z5825,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2672,Z6682,Z2672,Z2672⟩⟩,⟨⟨(R Z462 u14 14),Z3756,(R Z7844 u46 46),(R Z462 u14 14)⟩,⟨Z1291,(R Z5191 u63 63),Z1291,Z1291⟩,⟨Z2072,Z6082,Z2072,Z2072⟩,⟨(R u117 Z2780 117),(R Z7005 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4179,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1484,(R Z5389 u63 63),Z1484,Z1484⟩,⟨Z2248,(R Z6308 u80 80),Z2248,Z2248⟩,⟨(R u121 Z2944 121),Z7250,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3382,Z7507,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),Z4600,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1799,(R Z5757 u106 106),Z1799,Z1799⟩,⟨(R Z2502 u80 80),Z6542,(R Z2502 u80 80),(R Z2502 u80 80)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3593,Z7706,(R (R Z306 u15 15) u39 39)⟩,⟨Z1153,Z5069,Z1153,Z1153⟩,⟨Z1970,(R Z5849 u63 63),Z1970,Z1970⟩,⟨Z2700,(R Z6787 u80 80),Z2700,Z2700⟩⟩,⟨⟨(R u4 Z551 4),Z3792,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1325,(R Z5273 u106 106),Z1325,Z1325⟩,⟨(R Z2131 u106 106),Z6150,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7071 u80 80),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R Z4249 u63 63),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5412,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2276,(R Z6330 u80 80),Z2276,Z2276⟩,⟨(R u121 Z3036 121),(R Z7287 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3430,Z7558,(R u4 Z153 4)⟩,⟨(R u53 Z1043 53),Z4634,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1838 4),(R (R Z5778 u63 63) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2585 u58 58),Z6581,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u4 Z347 4),Z3645,(R Z7750 u46 46),(R u4 Z347 4)⟩,⟨Z1181,Z5129,Z1181,Z1181⟩,⟨(R u103 Z2014 103),(R Z5970 u80 80),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2725 53),(R Z6865 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z599,Z3839,Z599,Z599⟩,⟨(R u27 Z1349 27),(R Z5302 u63 63),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2204,Z6210,Z2204,Z2204⟩,⟨(R u128 Z2894 128),Z7135,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4304,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u79 Z1593 79),Z5561,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2325,Z6374,Z2325,Z2325⟩,⟨(R u128 Z3090 128),(R Z7392 u46 46),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 (R u96 Z3299 96) 128),(R Z7441 u80 80),(R u1 Z10 1)⟩,⟨Z913,Z4496,Z913,Z913⟩,⟨Z1718,(R Z5667 u106 106),Z1718,Z1718⟩,⟨(R u103 (R u79 Z2436 79) 103),Z6438,(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩⟩,⟨⟨Z175,Z3503,Z7602,Z175⟩,⟨Z1100,Z4678,Z1100,Z1100⟩,⟨(R u117 Z1907 117),Z5807,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2649,Z6656,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z421 65),Z3727,(R Z7792 u46 46),(R u65 Z421 65)⟩,⟨Z1235,Z5174,Z1235,Z1235⟩,⟨Z2056,Z6034,Z2056,Z2056⟩,⟨(R u117 Z2751 117),Z6952,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z683 78),Z4127,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1438 96),(R Z5373 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2234,(R Z6278 u46 46),Z2234,Z2234⟩,⟨(R u121 Z2932 121),Z7224,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3351,(R Z7472 u80 80),(R u65 Z30 65)⟩,⟨(R Z969 u91 91),(R Z4573 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1762 u106 106),Z5695,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6514,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z251,Z3563,Z7679,Z251⟩,⟨Z1125,(R Z4707 u63 63),Z1125,Z1125⟩,⟨Z1951,(R Z5831 u63 63),Z1951,Z1951⟩,⟨Z2677,(R Z6694 u46 46),Z2677,Z2677⟩⟩,⟨⟨(R u78 Z472 78),Z3760,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1299,Z5205,Z1299,Z1299⟩,⟨(R u57 Z2089 57),(R Z6110 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2786 117),(R Z7018 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4188 u63 63),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1496,(R Z5396 u63 63),Z1496,Z1496⟩,⟨Z2255,(R Z6313 u80 80),Z2255,Z2255⟩,⟨(R u121 Z2981 121),Z7254,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3388,Z7513,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),Z4606,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z1808 103),(R Z5763 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6549,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3599,(R Z7719 u46 46),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1160,Z5081,Z1160,Z1160⟩,⟨Z1974,(R Z5859 u63 63),Z1974,Z1974⟩,⟨Z2705,(R Z6814 u46 46),Z2705,Z2705⟩⟩,⟨⟨(R u4 Z560 4),Z3800,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1335,Z5281,Z1335,Z1335⟩,⟨(R (R Z2157 u46 46) u58 58),Z6162,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7089,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4258,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5529,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R Z2291 u106 106),(R (R Z6336 u46 46) u80 80),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3060,(R Z7304 u80 80),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3469,Z7572,(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),(R Z4647 u63 63),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1854 68),(R Z5783 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2601,Z6594,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z361 68),Z3674,Z7757,(R u68 Z361 68)⟩,⟨(R Z1203 u32 32),(R Z5150 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2021 103),Z5982,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2732 53),(R Z6878 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3860,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u27 Z1364 27),Z5307,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2212,(R Z6220 u46 46),Z2212,Z2212⟩,⟨(R u128 Z2900 128),(R Z7167 u46 46),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z869,(R Z4312 u63 63),Z869,Z869⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5567,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2346,Z6390,Z2346,Z2346⟩,⟨(R u128 Z3096 128),(R Z7401 u80 80),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u128 (R u96 Z3309 96) 128),(R (R Z7449 u46 46) u80 80),(R u1 Z14 1)⟩,⟨Z917,(R Z4510 u63 63),Z917,Z917⟩,⟨Z1726,Z5674,Z1726,Z1726⟩,⟨(R u103 Z2441 103),Z6454,(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨(R u1 Z182 1),Z3531,Z7624,(R u1 Z182 1)⟩,⟨Z1105,Z4683,Z1105,Z1105⟩,⟨(R u117 Z1914 117),(R Z5813 u63 63),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2662,Z6662,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z428 65),Z3733,Z7810,(R u65 Z428 65)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5179,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u103 Z2060 103),Z6050,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6977,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4150 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1450,(R Z5377 u106 106),Z1450,Z1450⟩,⟨Z2238,(R Z6296 u80 80),Z2238,Z2238⟩,⟨(R u121 Z2936 121),Z7235,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,(R (R Z7483 u46 46) u80 80),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R (R Z4585 u63 63) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1787 u39 39),(R Z5701 u63 63),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2481,Z6522,Z2481,Z2481⟩⟩,⟨⟨Z264,Z3574,Z7691,Z264⟩,⟨Z1129,(R Z4718 u63 63),Z1129,Z1129⟩,⟨Z1961,Z5838,Z1961,Z1961⟩,⟨Z2684,Z6719,Z2684,Z2684⟩⟩,⟨⟨(R u27 Z509 27),Z3776,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R Z1310 u58 58),Z5231,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u57 Z2097 57),Z6122,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2807 53),(R Z7031 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u79 Z747 79),Z4218,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1500,(R Z5402 u63 63),Z1500,Z1500⟩,⟨Z2261,(R Z6318 u80 80),Z2261,Z2261⟩,⟨(R u57 Z3002 57),Z7262,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3415,Z7522,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4617 u63 63),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1825 4),(R Z5768 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6554 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3620,Z7724,(R u103 (R u79 Z327 79) 103)⟩,⟨Z1165,Z5103,Z1165,Z1165⟩,⟨(R u103 Z2005 103),(R Z5867 u63 63),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2714,(R Z6825 u46 46),Z2714,Z2714⟩⟩,⟨⟨(R u4 Z566 4),Z3823,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1339,(R Z5291 u63 63),Z1339,Z1339⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨Z2878,Z7119,Z2878,Z2878⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4282,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u27 Z1564 27),(R Z5548 u106 106),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2295,(R Z6344 u80 80),Z2295,Z2295⟩,⟨(R (R Z3075 u58 58) u64 64),Z7356,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3473,Z7576,(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),Z4656,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1862 68),Z5790,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2608,(R Z6614 u46 46),Z2608,Z2608⟩⟩,⟨⟨(R u68 Z373 68),Z3691,(R Z7764 u46 46),(R u68 Z373 68)⟩,⟨(R Z1208 u32 32),Z5157,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2025 103),Z5994,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2738 117),Z6904,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z3873,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u27 Z1396 27),Z5332,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2219,(R Z6234 u80 80),Z2219,Z2219⟩,⟨Z2904,(R Z7190 u80 80),Z2904,Z2904⟩⟩,⟨⟨Z882,Z4403,Z882,Z882⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5573,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u78 Z2383 78),Z6408,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7412 u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R Z7456 u80 80),(R u65 Z21 65)⟩,⟨Z940,(R Z4556 u106 106),Z940,Z940⟩,⟨Z1736,(R Z5679 u63 63),Z1736,Z1736⟩,⟨(R u103 (R u79 Z2445 79) 103),Z6474,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩⟩,⟨⟨(R u65 Z207 65),Z3540,Z7647,(R u65 Z207 65)⟩,⟨Z1115,(R Z4692 u63 63),Z1115,Z1115⟩,⟨Z1928,Z5819,Z1928,Z1928⟩,⟨Z2667,(R Z6674 u46 46),Z2667,Z2667⟩⟩,⟨⟨Z440,Z3739,Z7835,Z440⟩,⟨(R u121 Z1279 121),Z5184,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u103 Z2066 103),Z6062,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2759 53),(R Z6988 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z698 78),Z4170,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1470 u61 61),Z5383,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2242,(R Z6302 u80 80),Z2242,Z2242⟩,⟨(R u121 Z2940 121),(R Z7244 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3375,Z7499,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),Z4589,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1791 u39 39),(R Z5753 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2491,Z6534,Z2491,Z2491⟩⟩,⟨⟨Z277,Z3585,Z7695,Z277⟩,⟨Z1137,(R Z4726 u63 63),Z1137,Z1137⟩,⟨Z1966,Z5843,Z1966,Z1966⟩,⟨Z2693,Z6754,Z2693,Z2693⟩⟩,⟨⟨(R u79 Z532 79),Z3784,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1316,(R Z5268 u106 106),Z1316,Z1316⟩,⟨(R u121 Z2123 121),Z6134,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2834 117),Z7043,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u79 Z751 79),Z4233,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u62 Z1518 62),(R Z5407 u63 63),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2266,(R Z6325 u80 80),Z2266,Z2266⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7275,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3422,Z7529,(R u4 Z145 4)⟩,⟨(R u53 Z1027 53),Z4622,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1833 4),(R (R Z5773 u63 63) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2573,Z6561,Z2573,Z2573⟩⟩,⟨⟨(R u4 Z340 4),Z3639,Z7736,(R u4 Z340 4)⟩,⟨Z1177,Z5109,Z1177,Z1177⟩,⟨(R u103 Z2010 103),Z5958,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2718,(R Z6844 u46 46),Z2718,Z2718⟩⟩,⟨⟨(R u68 Z586 68),Z3830,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u27 Z1344 27),(R Z5297 u63 63),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2195,Z6194,Z2195,Z2195⟩,⟨(R Z2884 u64 64),Z7128,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4294,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1583 96),Z5555,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6361,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u128 Z3084 128),(R Z7379 u46 46),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3483,(R Z7584 u46 46),(R u68 Z167 68)⟩,⟨Z1077,Z4664,Z1077,Z1077⟩,⟨Z1871,Z5796,Z1871,Z1871⟩,⟨Z2621,Z6622,Z2621,Z2621⟩⟩,⟨⟨(R u1 Z389 1),Z3708,Z7782,(R u1 Z389 1)⟩,⟨(R u96 Z1216 96),Z5161,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2029 103),Z6008,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2742 117),(R Z6913 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3877,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u27 Z1404 27),Z5337,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2223,Z6246,Z2223,Z2223⟩,⟨(R u57 Z2921 57),(R (R Z7198 u46 46) u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z895,(R Z4418 u63 63),Z895,Z895⟩,⟨(R u1 Z1663 1),Z5578,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,Z6418,Z2402,Z2402⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z7428 u80 80),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3247 128),(R Z7438 u80 80),(R u1 Z5 1)⟩,⟨Z905,Z4488,Z905,Z905⟩,⟨(R u65 Z1700 65),(R Z5663 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u79 Z2431 79),Z6432,(R u79 Z2431 79),(R u79 Z2431 79)⟩⟩,⟨⟨(R u68 Z172 68),Z3495,Z7599,(R u68 Z172 68)⟩,⟨Z1093,Z4673,Z1093,Z1093⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5802,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2646,Z6642,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z404 1),Z3719,Z7788,(R u1 Z404 1)⟩,⟨(R u96 Z1226 96),(R Z5171 u63 63),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2052 u39 39),Z6020,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2748 117),(R Z6940 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u79 Z638 79),(R Z3970 u63 63),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u96 Z1433 96),Z5359,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2230,Z6272,Z2230,Z2230⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z7217,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3337,(R Z7466 u80 80),(R u65 Z27 65)⟩,⟨Z966,(R Z4566 u106 106),Z966,Z966⟩,⟨Z1750,(R Z5692 u63 63),Z1750,Z1750⟩,⟨Z2461,Z6502,Z2461,Z2461⟩⟩,⟨⟨Z228,Z3548,(R Z7674 u46 46),Z228⟩,⟨Z1121,Z4698,Z1121,Z1121⟩,⟨(R Z1948 u46 46),(R Z5827 u63 63),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2673,(R Z6689 u46 46),Z2673,Z2673⟩⟩,⟨⟨Z464,Z3757,Z7846,Z464⟩,⟨Z1293,Z5202,Z1293,Z1293⟩,⟨Z2082,(R Z6086 u46 46),Z2082,Z2082⟩,⟨(R u117 Z2782 117),Z7009,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4185 u63 63),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1485,Z5390,Z1485,Z1485⟩,⟨Z2249,(R Z6309 u80 80),Z2249,Z2249⟩,⟨(R u121 Z2945 121),Z7251,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨Z88,Z3384,(R Z7508 u46 46),Z88⟩,⟨(R u68 Z1002 68),Z4601,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z1802 103),(R Z5758 u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2507,Z6545,Z2507,Z2507⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z3594,(R Z7708 u46 46),(R (R Z307 u15 15) u39 39)⟩,⟨Z1155,(R Z5072 u63 63),Z1155,Z1155⟩,⟨Z1971,(R Z5851 u63 63),Z1971,Z1971⟩,⟨Z2701,(R (R Z6789 u46 46) u80 80),Z2701,Z2701⟩⟩,⟨⟨(R u4 Z554 4),Z3795,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1328,(R Z5274 u106 106),Z1328,Z1328⟩,⟨Z2138,(R Z6154 u46 46),Z2138,Z2138⟩,⟨(R u117 Z2845 117),(R Z7072 u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z4250 u63 63),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u78 Z1532 78),(R Z5414 u63 63),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2278,(R Z6332 u80 80),Z2278,Z2278⟩,⟨(R u121 Z3037 121),Z7290,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3441,(R Z7561 u46 46),(R u4 Z154 4)⟩,⟨(R u117 Z1053 117),Z4636,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1848 68),(R Z5779 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2598,Z6582,Z2598,Z2598⟩⟩,⟨⟨(R u4 Z351 4),Z3647,Z7754,(R u4 Z351 4)⟩,⟨Z1182,(R Z5137 u63 63),Z1182,Z1182⟩,⟨(R u103 Z2016 103),(R Z5972 u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2726 53),Z6869,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,⟨(R u27 Z1358 27),Z5303,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2206,Z6212,Z2206,Z2206⟩,⟨Z2897,(R Z7141 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z854 65),(R Z4309 u63 63),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u79 Z1595 79),Z5562,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2342,Z6378,Z2342,Z2342⟩,⟨(R u128 Z3091 128),(R Z7393 u46 46),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 (R u96 Z3300 96) 128),(R Z7444 u80 80),(R u1 Z11 1)⟩,⟨Z914,Z4499,Z914,Z914⟩,⟨Z1720,(R Z5669 u106 106),Z1720,Z1720⟩,⟨(R u103 Z2438 103),Z6442,(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R u1 Z176 1),Z3505,Z7603,(R u1 Z176 1)⟩,⟨Z1101,Z4679,Z1101,Z1101⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5808,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2659,(R Z6657 u46 46),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z422 65),Z3729,Z7803,(R u65 Z422 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5175,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u103 Z2057 103),(R Z6041 u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2752 117),(R Z6955 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z684 78),Z4134,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 Z1439 96),(R Z5374 u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2235,Z6284,Z2235,Z2235⟩,⟨(R u121 Z2933 121),Z7227,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,(R (R Z7475 u46 46) u80 80),(R u65 Z31 65)⟩,⟨Z970,(R Z4574 u106 106),Z970,Z970⟩,⟨(R Z1763 u106 106),(R Z5697 u63 63),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6517 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R Z254 u14 14),Z3566,Z7680,(R Z254 u14 14)⟩,⟨Z1126,(R Z4708 u63 63),Z1126,Z1126⟩,⟨Z1954,Z5832,Z1954,Z1954⟩,⟨Z2680,Z6702,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z478 78),Z3762,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1300,(R Z5207 u63 63),Z1300,Z1300⟩,⟨(R u57 Z2091 57),(R Z6112 u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2789 117),Z7020,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u79 Z744 79),Z4190,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1497,Z5398,Z1497,Z1497⟩,⟨Z2256,(R Z6314 u80 80),Z2256,Z2256⟩,⟨(R (R Z2998 u106 106) u126 126),Z7255,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3390,Z7516,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),Z4608,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1815,(R Z5764 u106 106),Z1815,Z1815⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6550,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u79 Z321 79),Z3603,Z7720,(R u79 Z321 79)⟩,⟨Z1161,Z5084,Z1161,Z1161⟩,⟨Z1975,(R Z5861 u63 63),Z1975,Z1975⟩,⟨Z2706,Z6815,Z2706,Z2706⟩⟩,⟨⟨(R u4 Z561 4),Z3801,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1336,Z5282,Z1336,Z1336⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6174 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2859,(R Z7091 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4274 u106 106),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z5531 u63 63),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R Z2292 u106 106),(R Z6338 u80 80),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3072,Z7322,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3470,Z7573,(R u68 Z160 68)⟩,⟨(R u117 Z1062 117),(R Z4648 u63 63),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1857 68),(R (R Z5785 u63 63) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2602,Z6602,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z366 68),Z3675,(R Z7759 u46 46),(R u68 Z366 68)⟩,⟨Z1205,(R Z5151 u106 106),Z1205,Z1205⟩,⟨(R u103 Z2022 103),Z5986,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2735 53),(R Z6879 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3861,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u27 Z1365 27),(R Z5309 u63 63),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2213,Z6222,Z2213,Z2213⟩,⟨Z2901,Z7178,Z2901,Z2901⟩⟩,⟨⟨Z873,(R Z4382 u106 106),Z873,Z873⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5568,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2347,Z6394,Z2347,Z2347⟩,⟨(R u128 Z3097 128),(R (R Z7407 u46 46) u80 80),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 (R u96 Z3310 96) 128),(R Z7450 u80 80),(R u1 Z15 1)⟩,⟨(R u27 Z922 27),(R Z4511 u63 63),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1729,Z5675,Z1729,Z1729⟩,⟨(R u103 (R u79 Z2442 79) 103),Z6462,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩⟩,⟨⟨(R u1 Z186 1),Z3534,(R Z7627 u46 46),(R u1 Z186 1)⟩,⟨Z1108,(R Z4689 u63 63),Z1108,Z1108⟩,⟨(R u117 Z1917 117),(R Z5815 u63 63),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2663,Z6664,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z430 65),Z3735,(R Z7812 u46 46),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),Z5180,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u103 Z2061 103),Z6054,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2756 53),(R Z6978 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z688 78),Z4166,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1455,(R Z5379 u106 106),Z1455,Z1455⟩,⟨Z2239,(R Z6298 u80 80),Z2239,Z2239⟩,⟨(R u121 Z2937 121),Z7238,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3359,(R (R Z7484 u46 46) u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4586 u63 63) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1788 u39 39),Z5702,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u128 Z2483 128),Z6524,(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨(R u78 Z268 78),Z3575,Z7692,(R u78 Z268 78)⟩,⟨Z1131,(R Z4719 u63 63),Z1131,Z1131⟩,⟨Z1962,Z5839,Z1962,Z1962⟩,⟨Z2689,Z6725,Z2689,Z2689⟩⟩,⟨⟨(R Z515 u15 15),Z3778,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1311 u58 58),Z5232,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u57 Z2100 57),Z6126,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2810 53),(R Z7032 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 Z748 79),Z4219,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1505,Z5403,Z1505,Z1505⟩,⟨Z2263,(R Z6320 u80 80),Z2263,Z2263⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7268 u46 46),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3417,Z7525,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4618 u63 63),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1827 4),(R Z5769 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6557,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z334,Z3621,(R Z7727 u46 46),Z334⟩,⟨Z1167,(R Z5105 u106 106),Z1167,Z1167⟩,⟨(R u103 Z2007 103),(R Z5870 u63 63),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2715,(R Z6835 u46 46),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z574 68),Z3826,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1340,Z5293,Z1340,Z1340⟩,⟨Z2190,Z6186,Z2190,Z2190⟩,⟨(R Z2880 u64 64),Z7122,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4286,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1577 u15 15) u32 32) u63 63),(R (R Z5550 u63 63) u106 106),(R (R (R Z1577 u15 15) u32 32) u63 63),(R (R (R Z1577 u15 15) u32 32) u63 63)⟩,⟨Z2308,Z6350,Z2308,Z2308⟩,⟨(R Z3076 u58 58),Z7357,(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3475,Z7578,(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),Z4658,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1863 68),Z5791,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2609,(R Z6616 u46 46),Z2609,Z2609⟩⟩,⟨⟨(R u68 Z379 68),Z3692,Z7770,(R u68 Z379 68)⟩,⟨(R u96 Z1210 96),Z5158,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u103 Z2026 103),Z5998,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2739 117),Z6907,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z3874,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u27 Z1397 27),Z5333,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2220,(R Z6236 u80 80),Z2220,Z2220⟩,⟨(R u128 Z2905 128),(R Z7191 u80 80),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z885,Z4406,Z885,Z885⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5574,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u78 Z2389 78),Z6409,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7414 u80 80),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R (R Z7457 u46 46) u80 80),(R u65 Z22 65)⟩,⟨Z944,(R Z4561 u106 106),Z944,Z944⟩,⟨Z1738,(R Z5686 u63 63),Z1738,Z1738⟩,⟨(R u79 Z2446 79),(R Z6478 u46 46),(R u79 Z2446 79),(R u79 Z2446 79)⟩⟩,⟨⟨(R u65 Z208 65),Z3543,(R Z7648 u46 46),(R u65 Z208 65)⟩,⟨Z1116,Z4693,Z1116,Z1116⟩,⟨Z1931,Z5820,Z1931,Z1931⟩,⟨Z2668,(R Z6676 u46 46),Z2668,Z2668⟩⟩,⟨⟨Z450,Z3741,(R Z7837 u46 46),Z450⟩,⟨(R u121 Z1280 121),(R Z5186 u63 63),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2067,Z6070,Z2067,Z2067⟩,⟨(R u53 Z2760 53),Z6995,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4171,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R Z1471 u61 61),Z5385,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2243,(R Z6304 u80 80),Z2243,Z2243⟩,⟨(R u121 Z2941 121),Z7245,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3376,Z7501,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),Z4591,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z1792 103),(R Z5754 u106 106),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u128 Z2492 128),Z6537,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨Z281,Z3586,Z7699,Z281⟩,⟨Z1138,(R Z4727 u63 63),Z1138,Z1138⟩,⟨Z1967,Z5844,Z1967,Z1967⟩,⟨Z2694,(R Z6760 u46 46),Z2694,Z2694⟩⟩,⟨⟨(R Z543 u91 91),Z3786,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1317,(R Z5269 u106 106),Z1317,Z1317⟩,⟨(R u121 Z2125 121),Z6138,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7048,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z4234,(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5408,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2267,(R Z6326 u80 80),Z2267,Z2267⟩,⟨(R u121 Z3026 121),(R Z7279 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3424,Z7533,(R u4 Z146 4)⟩,⟨(R u53 Z1032 53),Z4624,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1834 4),(R Z5774 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2576,Z6562,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z341 4),Z3641,(R Z7737 u46 46),(R u4 Z341 4)⟩,⟨Z1178,Z5111,Z1178,Z1178⟩,⟨(R u103 Z2011 103),Z5962,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2721 53),Z6850,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3833,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u27 Z1346 27),Z5298,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2196,Z6196,Z2196,Z2196⟩,⟨(R Z2885 u64 64),Z7131,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4296,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5556,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6362,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u128 Z3085 128),(R Z7384 u46 46),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3488,Z7586,(R u68 Z168 68)⟩,⟨Z1082,(R Z4669 u63 63),Z1082,Z1082⟩,⟨(R u53 Z1879 53),Z5797,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2623,Z6634,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z392 1),Z3710,(R Z7783 u46 46),(R u1 Z392 1)⟩,⟨(R u96 Z1217 96),Z5162,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2030,Z6009,Z2030,Z2030⟩,⟨(R u117 Z2743 117),Z6914,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3878,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1409,(R Z5339 u63 63),Z1409,Z1409⟩,⟨Z2224,Z6253,Z2224,Z2224⟩,⟨(R u57 Z2922 57),(R Z7199 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z897,(R Z4419 u63 63),Z897,Z897⟩,⟨Z1680,(R Z5580 u63 63),Z1680,Z1680⟩,⟨(R (R Z2424 u15 15) u63 63),Z6422,(R (R Z2424 u15 15) u63 63),(R (R Z2424 u15 15) u63 63)⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R Z7429 u80 80),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3263,(R Z7439 u80 80),(R u1 Z8 1)⟩,⟨Z908,Z4491,Z908,Z908⟩,⟨Z1706,(R Z5665 u106 106),Z1706,Z1706⟩,⟨(R u103 Z2432 103),(R Z6434 u46 46),(R u103 Z2432 103),(R u103 Z2432 103)⟩⟩,⟨⟨(R u68 Z173 68),Z3498,Z7600,(R u68 Z173 68)⟩,⟨Z1098,Z4674,Z1098,Z1098⟩,⟨(R u117 Z1903 117),Z5803,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2647,Z6646,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z415 65),Z3725,Z7789,(R u65 Z415 65)⟩,⟨(R u96 Z1228 96),Z5172,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2053 u39 39),Z6022,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2749 117),(R Z6941 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u79 Z640 79),Z4122,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1435,Z5360,Z1435,Z1435⟩,⟨Z2232,Z6273,Z2232,Z2232⟩,⟨(R u121 Z2930 121),Z7221,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3339,(R (R Z7470 u46 46) u80 80),(R u65 Z28 65)⟩,⟨(R Z967 u91 91),(R Z4569 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1760 u106 106),Z5693,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2463,Z6510,Z2463,Z2463⟩⟩,⟨⟨(R Z249 u14 14),Z3550,Z7675,(R Z249 u14 14)⟩,⟨Z1123,(R Z4705 u63 63),Z1123,Z1123⟩,⟨(R Z1949 u46 46),Z5828,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2674,(R Z6690 u46 46),Z2674,Z2674⟩⟩,⟨⟨(R Z466 u14 14),Z3758,(R Z7849 u46 46),(R Z466 u14 14)⟩,⟨Z1294,Z5203,Z1294,Z1294⟩,⟨Z2083,Z6090,Z2083,Z2083⟩,⟨(R u117 Z2783 117),(R Z7012 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4186 u63 63),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1490,Z5393,Z1490,Z1490⟩,⟨Z2252,(R Z6310 u80 80),Z2252,Z2252⟩,⟨(R u121 Z2974 121),Z7252,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3385,Z7510,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),Z4602,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z1803 103),(R (R Z5760 u63 63) u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6546,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z310,Z3595,Z7710,Z310⟩,⟨Z1156,(R Z5078 u106 106),Z1156,Z1156⟩,⟨Z1972,(R Z5856 u63 63),Z1972,Z1972⟩,⟨Z2703,Z6800,Z2703,Z2703⟩⟩,⟨⟨(R u4 Z555 4),Z3797,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1330,(R (R Z5276 u63 63) u106 106),Z1330,Z1330⟩,⟨Z2140,(R Z6156 u46 46),Z2140,Z2140⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7086,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4251 u63 63),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u78 Z1534 78),(R Z5416 u63 63),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2289 u106 106),(R (R Z6333 u46 46) u80 80),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3039 121),(R Z7297 u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3443,(R Z7562 u46 46),(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),Z4638,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1851 68),(R Z5780 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2599,Z6584,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z352 4),Z3649,(R Z7755 u46 46),(R u4 Z352 4)⟩,⟨Z1186,(R Z5148 u106 106),Z1186,Z1186⟩,⟨(R u103 Z2018 103),Z5974,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2728 53),(R Z6870 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z619,Z3858,Z619,Z619⟩,⟨(R u27 Z1359 27),Z5304,(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨Z2207,Z6214,Z2207,Z2207⟩,⟨Z2898,(R Z7163 u46 46),Z2898,Z2898⟩⟩,⟨⟨Z859,(R Z4310 u63 63),Z859,Z859⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5563,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2344,Z6382,Z2344,Z2344⟩,⟨Z3092,(R Z7399 u80 80),Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 Z3307 128),(R Z7447 u80 80),(R u1 Z12 1)⟩,⟨Z915,Z4500,Z915,Z915⟩,⟨Z1723,(R (R Z5671 u63 63) u106 106),Z1723,Z1723⟩,⟨Z2439,Z6450,Z2439,Z2439⟩⟩,⟨⟨(R u1 Z180 1),Z3527,(R Z7619 u46 46),(R u1 Z180 1)⟩,⟨Z1103,Z4680,Z1103,Z1103⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5810 u63 63),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2660,(R Z6658 u46 46),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z424 65),Z3730,Z7806,(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R Z5177 u63 63),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2058 103),(R Z6042 u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2753,(R Z6967 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z685 78),Z4135,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1444 u91 91),(R Z5375 u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2236,Z6286,Z2236,Z2236⟩,⟨(R u121 Z2934 121),Z7228,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,(R (R Z7479 u46 46) u80 80),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R Z4575 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1764 u106 106),Z5698,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6518 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z262 78),Z3568,(R Z7682 u46 46),(R u78 Z262 78)⟩,⟨Z1127,Z4710,Z1127,Z1127⟩,⟨Z1955,(R Z5834 u63 63),Z1955,Z1955⟩,⟨Z2681,Z6704,Z2681,Z2681⟩⟩,⟨⟨(R Z490 u106 106),Z3763,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1302,Z5226,Z1302,Z1302⟩,⟨(R u57 Z2093 57),Z6114,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2805 u126 126),(R Z7023 u46 46),(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u79 Z745 79),Z4198,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1498,Z5399,Z1498,Z1498⟩,⟨Z2258,(R Z6316 u80 80),Z2258,Z2258⟩,⟨Z2999,Z7259,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3412,(R Z7518 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),Z4610,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1818,(R Z5765 u106 106),Z1818,Z1818⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6552,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3606,Z7721,(R u103 (R u79 Z322 79) 103)⟩,⟨Z1162,Z5085,Z1162,Z1162⟩,⟨Z1976,Z5863,Z1976,Z1976⟩,⟨Z2707,Z6823,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z563 4),Z3803,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1337,(R Z5284 u63 63),Z1337,Z1337⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6176 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2865,Z7113,Z2865,Z2865⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z4275 u106 106),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1543 78),(R Z5542 u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2293,(R Z6340 u80 80),Z2293,Z2293⟩,⟨(R (R Z3073 u58 58) u64 64),Z7333,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3471,(R Z7574 u46 46),(R u68 Z161 68)⟩,⟨(R u117 Z1064 117),Z4653,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1859 68),(R (R Z5787 u63 63) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2605,Z6606,Z2605,Z2605⟩⟩,⟨⟨(R u68 Z367 68),Z3677,Z7760,(R u68 Z367 68)⟩,⟨(R Z1206 u32 32),(R Z5154 u106 106),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u103 Z2023 103),Z5989,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6897 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3866,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u27 Z1367 27),(R Z5311 u63 63),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2216,Z6224,Z2216,Z2216⟩,⟨(R u128 Z2902 128),(R Z7184 u46 46),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z875,Z4398,Z875,Z875⟩,⟨(R u96 Z1643 96),Z5569,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2376,Z6402,Z2376,Z2376⟩,⟨Z3098,(R Z7408 u80 80),Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 (R Z3311 u126 126) 128),(R Z7451 u80 80),(R u1 Z18 1)⟩,⟨(R u27 Z926 27),(R Z4512 u63 63),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1734,Z5676,Z1734,Z1734⟩,⟨(R u79 Z2443 79),Z6470,(R u79 Z2443 79),(R u79 Z2443 79)⟩⟩,⟨⟨(R u65 Z202 65),Z3536,Z7641,(R u65 Z202 65)⟩,⟨Z1113,(R Z4690 u63 63),Z1113,Z1113⟩,⟨Z1924,Z5817,Z1924,Z1924⟩,⟨Z2665,Z6666,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z431 65),Z3737,(R Z7827 u46 46),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R Z5182 u63 63),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u103 Z2062 103),Z6058,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2757 53),Z6985,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z696 78),Z4167,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1461,(R (R Z5381 u63 63) u106 106),Z1461,Z1461⟩,⟨Z2240,(R Z6300 u80 80),Z2240,Z2240⟩,⟨(R u121 Z2938 121),Z7242,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3372,Z7496,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4587 u63 63) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1789,(R Z5704 u63 63),Z1789,Z1789⟩,⟨Z2485,Z6526,Z2485,Z2485⟩⟩,⟨⟨(R u78 Z269 78),Z3577,(R Z7693 u46 46),(R u78 Z269 78)⟩,⟨Z1134,(R Z4720 u63 63),Z1134,Z1134⟩,⟨Z1963,Z5840,Z1963,Z1963⟩,⟨Z2690,(R Z6727 u46 46),Z2690,Z2690⟩⟩,⟨⟨(R u79 Z520 79),Z3780,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R Z1313 u58 58),(R Z5234 u63 63),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u57 Z2102 57),Z6129,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2819 53),(R Z7038 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z749 79),Z4222,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u62 Z1507 62),Z5404,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2264,(R Z6321 u80 80),Z2264,Z2264⟩,⟨(R u57 Z3013 57),Z7269,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3418,Z7526,(R u4 Z143 4)⟩,⟨Z1018,(R Z4619 u63 63),Z1018,Z1018⟩,⟨(R u4 Z1828 4),(R Z5770 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2560,Z6558,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z335 4),Z3632,(R Z7728 u46 46),(R u4 Z335 4)⟩,⟨Z1172,Z5107,Z1172,Z1172⟩,⟨(R u103 Z2008 103),Z5914,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2716,Z6842,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z580 68),Z3827,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u27 Z1342 27),Z5294,(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2191,Z6190,Z2191,Z2191⟩,⟨(R Z2881 u64 64),(R Z7124 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4292,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1581 96),Z5552,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2310,Z6354,Z2310,Z2310⟩,⟨(R (R Z3078 u58 58) u64 64),(R Z7358 u46 46),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3477,Z7582,(R u68 Z165 68)⟩,⟨Z1070,Z4660,Z1070,Z1070⟩,⟨(R u68 Z1864 68),Z5792,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2610,Z6618,Z2610,Z2610⟩⟩,⟨⟨(R Z384 u80 80),Z3696,(R Z7772 u46 46),(R Z384 u80 80)⟩,⟨Z1212,Z5159,Z1212,Z1212⟩,⟨(R u103 Z2027 103),Z6002,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2740 117),Z6910,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z3875,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u27 Z1398 27),Z5334,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2221,Z6242,Z2221,Z2221⟩,⟨Z2908,(R Z7192 u80 80),Z2908,Z2908⟩⟩,⟨⟨Z887,Z4410,Z887,Z887⟩,⟨(R u96 (R Z1653 u80 80) 96),(R Z5576 u63 63),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6410,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7419 u46 46) u80 80),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3323,(R Z7458 u80 80),(R u65 Z23 65)⟩,⟨Z947,(R Z4562 u106 106),Z947,Z947⟩,⟨Z1739,Z5688,Z1739,Z1739⟩,⟨(R u103 (R u79 Z2447 79) 103),Z6486,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩⟩,⟨⟨(R u65 Z212 65),Z3545,Z7650,(R u65 Z212 65)⟩,⟨Z1117,Z4694,Z1117,Z1117⟩,⟨Z1937,(R Z5822 u63 63),Z1937,Z1937⟩,⟨Z2669,Z6678,Z2669,Z2669⟩⟩,⟨⟨Z456,Z3750,(R Z7838 u46 46),Z456⟩,⟨(R Z1282 u91 91),Z5187,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2068,Z6074,Z2068,Z2068⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z6997 u46 46),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4175,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R Z1472 u61 61),Z5386,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2245,(R Z6305 u80 80),Z2245,Z2245⟩,⟨(R u121 Z2942 121),Z7246,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3378,Z7502,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),Z4596,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z1796 103),(R Z5755 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u128 Z2494 128),Z6538,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3589,Z7700,(R (R Z303 u15 15) u39 39)⟩,⟨Z1146,(R Z4728 u63 63),Z1146,Z1146⟩,⟨Z1968,(R Z5846 u63 63),Z1968,Z1968⟩,⟨Z2697,Z6761,Z2697,Z2697⟩⟩,⟨⟨Z546,Z3787,Z546,Z546⟩,⟨Z1320,(R Z5270 u106 106),Z1320,Z1320⟩,⟨(R u121 Z2126 121),Z6146,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2836 117),Z7050,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4238,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u96 Z1527 96),Z5409,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2268,(R Z6328 u80 80),Z2268,Z2268⟩,⟨(R u121 Z3027 121),Z7280,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3425,(R Z7553 u46 46),(R u4 Z147 4)⟩,⟨(R u53 Z1038 53),Z4629,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1836 4),(R Z5775 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2581 u58 58),Z6570,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u4 Z345 4),Z3642,Z7742,(R u4 Z345 4)⟩,⟨Z1179,Z5112,Z1179,Z1179⟩,⟨(R u103 Z2012 103),Z5966,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2722 53),Z6851,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3835,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u27 Z1347 27),Z5299,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2197,Z6202,Z2197,Z2197⟩,⟨Z2891,Z7132,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z845 65),Z4298,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1588 96),(R Z5558 u63 63),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6366,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3086,(R Z7388 u46 46),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3489,Z7588,(R u68 Z169 68)⟩,⟨Z1087,(R Z4670 u63 63),Z1087,Z1087⟩,⟨(R u53 Z1881 53),Z5798,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2634,Z6636,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z395 1),Z3712,Z7784,(R u1 Z395 1)⟩,⟨(R u96 Z1219 96),(R Z5164 u63 63),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2044,Z6010,Z2044,Z2044⟩,⟨(R u117 Z2744 117),(R Z6928 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z634 78),Z3879,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1420 u32 32),Z5354,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2225,Z6254,Z2225,Z2225⟩,⟨(R u57 Z2926 57),Z7205,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z899,(R Z4420 u63 63),Z899,Z899⟩,⟨(R u65 Z1689 65),Z5581,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2426 u15 15) u39 39) u63 63),Z6426,(R (R (R Z2426 u15 15) u39 39) u63 63),(R (R (R Z2426 u15 15) u39 39) u63 63)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7430 u46 46) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R u96 Z3297 96) 128),(R (R Z7440 u46 46) u80 80),(R u1 Z9 1)⟩,⟨Z911,Z4493,Z911,Z911⟩,⟨Z1712,(R Z5666 u106 106),Z1712,Z1712⟩,⟨(R u79 Z2434 79),(R Z6436 u46 46),(R u79 Z2434 79),(R u79 Z2434 79)⟩⟩,⟨⟨(R u68 Z174 68),Z3501,(R Z7601 u46 46),(R u68 Z174 68)⟩,⟨Z1099,Z4676,Z1099,Z1099⟩,⟨(R u117 Z1905 117),(R Z5806 u63 63),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2648,Z6654,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z418 65),Z3726,(R Z7791 u46 46),(R u65 Z418 65)⟩,⟨Z1231,Z5173,Z1231,Z1231⟩,⟨(R Z2055 u39 39),Z6030,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2750 117),(R (R Z6942 u46 46) u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u79 Z641 79),Z4126,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1436,(R Z5362 u63 63),Z1436,Z1436⟩,⟨Z2233,Z6274,Z2233,Z2233⟩,⟨(R u121 Z2931 121),(R Z7223 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3341,(R Z7471 u80 80),(R u65 Z29 65)⟩,⟨(R Z968 u91 91),(R Z4570 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1761,Z5694,Z1761,Z1761⟩,⟨Z2472,Z6512,Z2472,Z2472⟩⟩,⟨⟨(R Z250 u14 14),Z3551,(R Z7678 u46 46),(R Z250 u14 14)⟩,⟨Z1124,(R Z4706 u63 63),Z1124,Z1124⟩,⟨(R Z1950 u46 46),Z5829,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2675,(R Z6692 u46 46),Z2675,Z2675⟩⟩,⟨⟨(R u78 Z467 78),Z3759,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1296,Z5204,Z1296,Z1296⟩,⟨(R u57 Z2086 57),Z6094,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2785 117),Z7017,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4187 u63 63),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1495,Z5394,Z1495,Z1495⟩,⟨Z2254,(R Z6312 u80 80),Z2254,Z2254⟩,⟨(R u121 Z2976 121),(R Z7253 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3386,Z7512,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),Z4604,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1805,(R Z5761 u106 106),Z1805,Z1805⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6548,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u79 Z315 79),Z3596,Z7718,(R u79 Z315 79)⟩,⟨Z1158,Z5080,Z1158,Z1158⟩,⟨Z1973,Z5857,Z1973,Z1973⟩,⟨Z2704,Z6801,Z2704,Z2704⟩⟩,⟨⟨(R u4 Z557 4),Z3799,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1331,Z5278,Z1331,Z1331⟩,⟨Z2151,Z6160,Z2151,Z2151⟩,⟨(R u117 Z2847 117),Z7087,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4252 u63 63),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1537 96),Z5523,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2290 u106 106),(R (R Z6334 u46 46) u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3052,(R (R Z7303 u46 46) u80 80),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3445,Z7567,(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),(R Z4646 u63 63),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1853 68),(R (R Z5782 u63 63) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2600,(R Z6585 u46 46),Z2600,Z2600⟩⟩,⟨⟨(R u4 Z353 4),Z3651,Z7756,(R u4 Z353 4)⟩,⟨Z1189,(R Z5149 u106 106),Z1189,Z1189⟩,⟨(R u103 Z2020 103),Z5978,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2731 53),(R Z6874 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3859,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u27 Z1363 27),(R Z5306 u63 63),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2210,(R Z6218 u46 46),Z2210,Z2210⟩,⟨(R u128 Z2899 128),Z7164,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z864,(R Z4311 u63 63),Z864,Z864⟩,⟨(R u96 Z1637 96),(R Z5565 u63 63),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2345,(R Z6386 u46 46),Z2345,Z2345⟩,⟨(R u128 Z3095 128),(R Z7400 u80 80),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u128 (R u96 Z3308 96) 128),(R Z7448 u80 80),(R u1 Z13 1)⟩,⟨Z916,(R Z4509 u63 63),Z916,Z916⟩,⟨Z1724,Z5673,Z1724,Z1724⟩,⟨(R u79 Z2440 79),Z6453,(R u79 Z2440 79),(R u79 Z2440 79)⟩⟩,⟨⟨(R u1 Z181 1),Z3530,(R Z7623 u46 46),(R u1 Z181 1)⟩,⟨Z1104,Z4682,Z1104,Z1104⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5811,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2661,(R Z6660 u46 46),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z427 65),Z3732,Z7809,(R u65 Z427 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5178,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u103 Z2059 103),Z6046,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2754 53),Z6976,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z686 78),Z4143,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1447,(R Z5376 u106 106),Z1447,Z1447⟩,⟨Z2237,(R Z6294 u80 80),Z2237,Z2237⟩,⟨(R u121 Z2935 121),(R Z7234 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3355,(R Z7480 u80 80),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R Z4578 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,Z5699,Z1765,Z1765⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6520 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z263 78),Z3570,Z7688,(R u78 Z263 78)⟩,⟨Z1128,Z4712,Z1128,Z1128⟩,⟨Z1959,(R Z5836 u63 63),Z1959,Z1959⟩,⟨Z2683,(R Z6716 u80 80),Z2683,Z2683⟩⟩,⟨⟨Z493,Z3775,Z493,Z493⟩,⟨Z1305,Z5228,Z1305,Z1305⟩,⟨(R u57 Z2095 57),Z6118,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2806,(R Z7027 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z746 79),Z4217,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1499,Z5400,Z1499,Z1499⟩,⟨Z2259,(R Z6317 u80 80),Z2259,Z2259⟩,⟨(R u57 Z3001 57),(R Z7261 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3413,Z7520,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),Z4612,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1822 4),(R (R Z5767 u63 63) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6553 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u103 Z323 103),Z3613,(R Z7723 u46 46),(R u103 Z323 103)⟩,⟨Z1163,(R Z5087 u63 63),Z1163,Z1163⟩,⟨(R u103 Z2004 103),(R Z5865 u63 63),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2713,Z6824,Z2713,Z2713⟩⟩,⟨⟨(R u4 Z564 4),Z3806,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1338,Z5288,Z1338,Z1338⟩,⟨(R (R Z2162 u46 46) u58 58),Z6178,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2866,(R Z7114 u46 46),Z2866,Z2866⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4279,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1553,(R Z5544 u106 106),Z1553,Z1553⟩,⟨(R Z2294 u106 106),(R Z6342 u80 80),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7349 u46 46),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3472,Z7575,(R u68 Z162 68)⟩,⟨(R u117 Z1065 117),Z4654,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1860 68),Z5789,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2607,Z6610,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z372 68),Z3690,(R Z7763 u46 46),(R u68 Z372 68)⟩,⟨(R Z1207 u32 32),(R (R Z5156 u63 63) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2024 103),Z5990,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2737 117),(R Z6902 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z3868,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1394,(R Z5330 u106 106),Z1394,Z1394⟩,⟨Z2217,Z6226,Z2217,Z2217⟩,⟨(R u128 Z2903 128),Z7185,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z879,Z4401,Z879,Z879⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5571 u63 63),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u78 Z2378 78),Z6406,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3102,(R Z7411 u80 80),Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3317,(R Z7455 u80 80),(R u65 Z20 65)⟩,⟨(R u27 Z935 27),(R Z4554 u106 106),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1735,Z5677,Z1735,Z1735⟩,⟨(R u103 Z2444 103),Z6473,(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨(R u65 Z206 65),Z3539,Z7646,(R u65 Z206 65)⟩,⟨Z1114,(R Z4691 u63 63),Z1114,Z1114⟩,⟨Z1925,Z5818,Z1925,Z1925⟩,⟨Z2666,(R Z6673 u46 46),Z2666,Z2666⟩⟩,⟨⟨Z436,Z3738,(R Z7833 u46 46),Z436⟩,⟨(R u121 Z1271 121),Z5183,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u103 Z2065 103),Z6061,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6986,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u78 Z697 78),Z4169,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R Z1469 u61 61),Z5382,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2241,(R Z6301 u80 80),Z2241,Z2241⟩,⟨(R u121 Z2939 121),Z7243,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3373,(R Z7497 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4588 u63 63) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1790 u39 39),(R Z5706 u63 63),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u128 Z2488 128),Z6533,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u78 Z274 78),Z3583,Z7694,(R u78 Z274 78)⟩,⟨Z1135,(R Z4725 u63 63),Z1135,Z1135⟩,⟨Z1965,(R Z5842 u63 63),Z1965,Z1965⟩,⟨Z2692,Z6734,Z2692,Z2692⟩⟩,⟨⟨(R u79 Z526 79),Z3782,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1314 u58 58),(R Z5257 u63 63),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R u121 Z2121 121),Z6130,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2833 117),Z7042,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u79 Z750 79),Z4230,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u62 Z1509 62),Z5405,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2265,(R Z6322 u80 80),Z2265,Z2265⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7274 u46 46),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3420,(R Z7527 u46 46),(R u4 Z144 4)⟩,⟨Z1023,(R Z4620 u63 63),Z1023,Z1023⟩,⟨(R u4 Z1831 4),(R Z5771 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2572,Z6560,Z2572,Z2572⟩⟩,⟨⟨(R u4 Z339 4),Z3633,Z7735,(R u4 Z339 4)⟩,⟨Z1176,Z5108,Z1176,Z1176⟩,⟨(R u103 Z2009 103),Z5954,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2717,Z6843,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z581 68),Z3829,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u27 Z1343 27),Z5295,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2194,Z6193,Z2194,Z2194⟩,⟨(R Z2883 u64 64),Z7126,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z833,Z4293,Z833,Z833⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5554,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2313,Z6358,Z2313,Z2313⟩,⟨(R u128 Z3083 128),(R Z7366 u46 46),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3481,Z7583,(R u68 Z166 68)⟩,⟨Z1076,Z4662,Z1076,Z1076⟩,⟨Z1865,(R Z5795 u63 63),Z1865,Z1865⟩,⟨Z2611,Z6620,Z2611,Z2611⟩⟩,⟨⟨Z387,Z3707,(R Z7778 u46 46),Z387⟩,⟨(R u96 Z1213 96),Z5160,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2028 103),Z6006,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2741 117),Z6911,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3876,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u27 Z1403 27),Z5336,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2222,Z6244,Z2222,Z2222⟩,⟨(R u57 Z2920 57),(R Z7197 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z888,(R Z4417 u63 63),Z888,Z888⟩,⟨Z1659,Z5577,Z1659,Z1659⟩,⟨Z2401,Z6414,Z2401,Z2401⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R Z7424 u80 80),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,(R Z7461 u80 80),(R u65 Z24 65)⟩,⟨Z956,(R Z4563 u106 106),Z956,Z956⟩,⟨Z1741,Z5689,Z1741,Z1741⟩,⟨Z2454,Z6493,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z213 65),Z3546,(R Z7656 u46 46),(R u65 Z213 65)⟩,⟨Z1118,Z4696,Z1118,Z1118⟩,⟨(R Z1945 u46 46),Z5824,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2671,Z6680,Z2671,Z2671⟩⟩,⟨⟨(R Z461 u14 14),Z3754,(R Z7843 u46 46),(R Z461 u14 14)⟩,⟨Z1288,(R Z5189 u63 63),Z1288,Z1288⟩,⟨Z2071,Z6078,Z2071,Z2071⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7003,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4178,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R Z1473 u61 61),Z5387,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2247,(R Z6306 u80 80),Z2247,Z2247⟩,⟨(R u121 Z2943 121),Z7249,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3380,Z7506,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),Z4599,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z1797 103),(R Z5756 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u128 Z2497 128),Z6541,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R Z304 u39 39),Z3591,(R Z7701 u46 46),(R Z304 u39 39)⟩,⟨Z1151,Z5066,Z1151,Z1151⟩,⟨Z1969,Z5847,Z1969,Z1969⟩,⟨Z2698,(R Z6781 u80 80),Z2698,Z2698⟩⟩,⟨⟨(R u4 Z548 4),Z3789,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1322,(R Z5272 u106 106),Z1322,Z1322⟩,⟨(R u121 Z2128 121),Z6148,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2843 117),(R Z7068 u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4242,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u96 Z1528 96),(R Z5411 u63 63),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2275,(R Z6329 u80 80),Z2275,Z2275⟩,⟨(R u121 Z3028 121),(R Z7283 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3427,(R Z7557 u46 46),(R u4 Z152 4)⟩,⟨(R u53 Z1041 53),Z4630,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1837 4),(R Z5776 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2582 u58 58),Z6578,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u4 Z346 4),Z3644,(R Z7744 u46 46),(R u4 Z346 4)⟩,⟨Z1180,(R Z5114 u63 63),Z1180,Z1180⟩,⟨(R u103 Z2013 103),(R Z5969 u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2724 53),(R Z6852 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z595 u80 80),Z3837,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u27 Z1348 27),Z5300,(R u27 Z1348 27),(R u27 Z1348 27)⟩,⟨Z2198,Z6206,Z2198,Z2198⟩,⟨(R u128 Z2893 128),(R Z7133 u46 46),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4302,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5559,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6370,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u128 Z3089 128),Z7389,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3491,Z7592,(R u68 Z170 68)⟩,⟨Z1088,(R Z4671 u63 63),Z1088,Z1088⟩,⟨(R u53 Z1888 53),Z5799,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2635,(R Z6638 u46 46),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z396 1),Z3713,Z7785,(R u1 Z396 1)⟩,⟨(R u96 Z1222 96),Z5165,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2047,(R Z6014 u46 46),Z2047,Z2047⟩,⟨(R u117 Z2745 117),(R Z6933 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3881,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1431 96),Z5357,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2226,Z6262,Z2226,Z2226⟩,⟨(R u57 Z2927 57),(R Z7211 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z901,Z4478,Z901,Z901⟩,⟨(R u65 Z1692 65),(R Z5583 u63 63),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2428,Z6429,Z2428,Z2428⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R Z7431 u80 80),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35923 ok35923)
