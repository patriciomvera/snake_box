import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s31304 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506485) (lf 91268994875406) (lf 90117)) (node (lf 55528894275619) (lf 1144027564110495822) (lf 8117504242315940200504) (lf 55528894275619)) (node (lf 100344237589254090412032012) (lf 1144009971319865390) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66527500754985) (lf 9371981935014948159574) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1384593) (lf 3408231) (lf 7231970434992514236436) (lf 1384593)) (node (lf 131403519221903) (lf 95668115243054) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085556881) (lf 963883575726948404) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584211047) (lf 1022425976996937748) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027071633) (lf 125354929586181) (lf 6936804518712649908250) (lf 14027071633)) (node (lf 94905178124558541550665770) (lf 136350046027860) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426865737) (lf 1035951066443415606) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389566565) (lf 1044959919931719728) (lf 8389566565) (lf 8389566565))) (node (node (lf 102815008776339) (lf 1144009971924451374) (lf 101166076067876) (lf 102815008776339)) (node (lf 1613893) (lf 112162668904506) (lf 1613893) (lf 1613893)) (node (lf 1585320401323098192) (lf 8486529206778466173004) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1720444884832141422) (lf 6493974566855176880140) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1335431) (lf 3350935) (lf 108861181181966) (lf 1335431)) (node (lf 1035920284480454790) (lf 138547391594580) (lf 114361826410556) (lf 1035920284480454790)) (node (lf 8707854109071898132676) (lf 9298086850338686091310) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789388489) (lf 9371981942711529554020) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403045515) (lf 3359091) (lf 8560172037099036901396) (lf 10403045515)) (node (lf 16174686377) (lf 113260301500468) (lf 16174686377) (lf 16174686377)) (node (lf 14430134419) (lf 1144031961552699444) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 1022431474689376278) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 1105974) (lf 118757591285786) (lf 7748434236364146507923)) (node (lf 855786745484361882) (lf 1080989265498603620) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1117015867454455960) (lf 9371864826031473524794) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8523800663) (lf 12751495230) (lf 8523800663) (lf 8523800663))) (node (node (lf 6241624091) (lf 136347495333895) (lf 6789194543922755797030) (lf 6241624091)) (node (lf 98530627489893313900199942) (lf 131955086458956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827491) (lf 8265105228598277226574) (lf 827491) (lf 827491)) (node (lf 3211529) (lf 96766418878476) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1351813) (lf 3211601) (lf 7674539170375017906196) (lf 1351813)) (node (lf 12416524455) (lf 1035953267547095140) (lf 8117540274411494113342) (lf 12416524455)) (node (lf 131405666967751) (lf 9371972905825460846638) (lf 131405666967751) (lf 131405666967751)) (node (lf 909411) (lf 1022408384273760268) (lf 909411) (lf 909411))) (node (node (lf 9961593089371192508422) (lf 3375485) (lf 7010501420816051503126) (lf 9961593089371192508422)) (node (lf 33538930286613) (lf 136350046027830) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726246480931749908) (lf 1144052852273938484) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057660081) (lf 1022413883174158368) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118207768879251) (lf 15033475168) (lf 7010609512704666730528) (lf 118207768879251)) (node (lf 17114325179) (lf 113261375242286) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 9371909862027747311674) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543863466033208) (lf 15235481688) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805829787) (lf 123154228576310) (lf 8117423167627042734118) (lf 10805829787)) (node (lf 7047028807) (lf 16912449620) (lf 7047028807) (lf 7047028807)) (node (lf 128108474179749) (lf 9372062995410194464846) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211543) (lf 108861046964236) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335877) (lf 3211609) (lf 7674584206371291693076) (lf 335877)) (node (lf 12550758563) (lf 1144050653250650117) (lf 120960238452816) (lf 12550758563)) (node (lf 62128917192781) (lf 927843783054671924) (lf 62128917192781) (lf 62128917192781)) (node (lf 1071986468854513834) (lf 1022418280012775438) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 3288473615) (lf 9060139013) (lf 118757322850326) (lf 3288473615)) (node (lf 93696104730988573316399126) (lf 1135019266887614540) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134471) (lf 1026933971449659446) (lf 14430134471) (lf 14430134471)) (node (lf 2023669) (lf 1044959919126413348) (lf 2023669) (lf 2023669))) (node (node (lf 5973155865) (lf 17046757502) (lf 127554087092256) (lf 5973155865)) (node (lf 12685025441) (lf 15435874356) (lf 12685025441) (lf 12685025441)) (node (lf 1761487) (lf 963882476215369804) (lf 1761487) (lf 1761487)) (node (lf 1040507) (lf 7231790286609372577804) (lf 1040507) (lf 1040507))) (node (node (lf 10805829785) (lf 1035930177802911802) (lf 104465416306736) (lf 10805829785)) (node (lf 15638143177) (lf 131956697071716) (lf 15638143177) (lf 15638143177)) (node (lf 135805324288167) (lf 1117019159478976596) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162407) (lf 7010456380421731205134) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3473719) (lf 8560081961807954444302) (lf 155659)) (node (lf 92370051022980) (lf 117656804573268) (lf 127555697705016) (lf 92370051022980)) (node (lf 114912724082829) (lf 1026916379263418414) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642313) (lf 9372062999808240975958) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1646761) (lf 3228009) (lf 8560136008302017871892) (lf 1646761)) (node (lf 8781505959783715651750) (lf 927837191353778222) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8855446076609906966728) (lf 1144027563506122804) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8523735143) (lf 990873288526495764) (lf 8523735143) (lf 8523735143))) (node (node (lf 1543675923) (lf 131951999639664) (lf 7969840201240773361690) (lf 1543675923)) (node (lf 105016045559987) (lf 1026938373388664918) (lf 105016045559987) (lf 105016045559987)) (node (lf 103972048137830297584074776) (lf 1035953265466703926) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7852564533) (lf 1022424879901212728) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550627475) (lf 113254932578309) (lf 7231979450987862016036) (lf 12550627475)) (node (lf 97926090784102505085681668) (lf 123157785346106) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944727638820388896) (lf 8855473095452583051340) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 14093884496544902529086) (lf 7231844329804901122060) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597579) (lf 3260741) (lf 127552879132686) (lf 1597579)) (node (lf 2751782949) (lf 1026938369496236039) (lf 127555966140476) (lf 2751782949)) (node (lf 8707854107422429315212) (lf 1080959575597416494) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803273) (lf 9372063007504822370404) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624369291) (lf 3506547) (lf 8117504222524730900500) (lf 13624369291)) (node (lf 3691421747) (lf 131951999451188) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369429) (lf 1135030259721961524) (lf 48933972369429) (lf 48933972369429)) (node (lf 9372026984762097385646) (lf 1022405086678351898) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3556974613) (lf 13691297868) (lf 90170691190816) (lf 3556974613)) (node (lf 8389107771) (lf 1117019162029260902) (lf 8389107771) (lf 8389107771)) (node (lf 1728667) (lf 8412643141396086767674) (lf 1728667) (lf 1728667)) (node (lf 7986667575) (lf 1022431477910601798) (lf 7986667575) (lf 7986667575))) (node (node (lf 4093911053) (lf 139646432870407) (lf 7010591501604692099110) (lf 4093911053)) (node (lf 118211393151171) (lf 13825114190) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876195) (lf 9150548944137946316878) (lf 1876195) (lf 1876195)) (node (lf 3326217) (lf 101164465455116) (lf 3326217) (lf 3326217)))) (node (node (node (lf 319495) (lf 3375445) (lf 84672327663636) (lf 319495)) (node (lf 15637749925) (lf 1080989263955099748) (lf 127556100358206) (lf 15637749925)) (node (lf 13893198023) (lf 9372026949020989390894) (lf 13893198023) (lf 13893198023)) (node (lf 614443) (lf 1022425976460066828) (lf 614443) (lf 614443))) (node (node (lf 96217938927759) (lf 3473789) (lf 96767089967126) (lf 96217938927759)) (node (lf 93091568025198314593337364) (lf 927843788423544890) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587159) (lf 1008908577555300406) (lf 48934106587159) (lf 48934106587159)) (node (lf 8892402629997261095088) (lf 1022424878290599968) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 963857191877664902) (lf 15301640199) (lf 8117423164328507850784) (lf 963857191877664902)) (node (lf 105015911243935) (lf 125356003328046) (lf 105015911243935) (lf 105015911243935)) (node (lf 16980353229) (lf 9298167921729048674362) (lf 16980353229) (lf 16980353229)) (node (lf 136905775325369) (lf 15571116136) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805829775) (lf 126452897726518) (lf 7969885243834116915238) (lf 10805829775)) (node (lf 5973352521) (lf 126458199326806) (lf 5973352521) (lf 5973352521)) (node (lf 8707908163813707907236) (lf 1135024762163740756) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326231) (lf 120955675049996) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598057) (lf 3375457) (lf 7231871355800711905300) (lf 598057)) (node (lf 26941189349415) (lf 1294390) (lf 26941189349415) (lf 26941189349415)) (node (lf 101553901283135817486237712) (lf 1080966172666970164) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584194637) (lf 1044959917650018318) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957261) (lf 1294469) (lf 6936696432321592819738) (lf 5435957261)) (node (lf 66524279136297) (lf 1008919576832639054) (lf 66524279136297) (lf 66524279136297)) (node (lf 14430036119) (lf 123151745450038) (lf 14430036119) (lf 14430036119)) (node (lf 2023651) (lf 1022424878693253158) (lf 2023651) (lf 2023651))) (node (node (lf 14563877015) (lf 927837185984806917) (lf 91270471270436) (lf 14563877015)) (node (lf 104466222612640) (lf 17046683700) (lf 104466222612640) (lf 104466222612640)) (node (lf 1695903) (lf 1080976068271833164) (lf 1695903) (lf 1695903)) (node (lf 14020088513050675347516) (lf 8559955859918876213260) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15100813457) (lf 963882476215304197) (lf 118759067680816) (lf 15100813457)) (node (lf 1679563) (lf 131956831289446) (lf 1679563) (lf 1679563)) (node (lf 9076870068535266394310) (lf 1135039055815114836) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408175) (lf 6493974567954688507918) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 101164599672846) (lf 548883)) (node (lf 125355601207428) (lf 125351037140999) (lf 8117423179721670639676) (lf 125355601207428)) (node (lf 130306155323589) (lf 9150422825756193669166) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404901) (lf 9371972933313251541088) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812045835) (lf 3359083) (lf 7674701299961603538964) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 1026916383156109358) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8855446076609906933904) (lf 136347495596084) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8523735087) (lf 15234924564) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403094675) (lf 139648580960261) (lf 7969849208440028119066) (lf 10403094675)) (node (lf 103916399648923) (lf 1135024764445753430) (lf 103916399648923) (lf 103916399648923)) (node (lf 136903762043033) (lf 1144046255204073526) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980549861) (lf 12348842040) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214813709) (lf 8926167092) (lf 104464611000356) (lf 2214813709)) (node (lf 125907840344261) (lf 138550948364346) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101272273) (lf 9298276018015710412876) (lf 15101272273) (lf 15101272273)) (node (lf 3162371) (lf 7010501415318493364236) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 7969669061156398088212) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 1117010363385823237) (lf 8117450202418946539582) (lf 3288670245)) (node (lf 43435743043599) (lf 8855401021365870575662) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855486620552901755048) (lf 9372063008604333998182) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5167521805) (lf 3408249) (lf 8560280123490093989908) (lf 5167521805)) (node (lf 3691405347) (lf 102265185058870) (lf 3691405347) (lf 3691405347)) (node (lf 51133264076821) (lf 1117018059967332404) (lf 51133264076821) (lf 51133264076821)) (node (lf 13577312605488510992464) (lf 1022425977399590938) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83572884127876) (lf 13825515598) (lf 91270202834976) (lf 83572884127876)) (node (lf 1564735) (lf 1144046257351671920) (lf 1564735) (lf 1564735)) (node (lf 53332555767885) (lf 963872580610719802) (lf 53332555767885) (lf 53332555767885)) (node (lf 17114783975) (lf 15235334214) (lf 17114783975) (lf 17114783975))) (node (node (lf 6241296397) (lf 113254932594693) (lf 8560118003799113007142) (lf 6241296397)) (node (lf 8486430125394151096454) (lf 136353267253326) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 8855446074954330406990) (lf 1876069) (lf 1876069)) (node (lf 3211535) (lf 103363488743436) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1368199) (lf 3490133) (lf 7010483405318030360596) (lf 1368199)) (node (lf 1400875) (lf 1080990363332509798) (lf 114362363281476) (lf 1400875)) (node (lf 16040714383) (lf 113254932594740) (lf 16040714383) (lf 16040714383)) (node (lf 1941707) (lf 1044959917515800588) (lf 1941707) (lf 1941707))) (node (node (lf 6420178585566483398790) (lf 3383707) (lf 103364159832086) (lf 6420178585566483398790)) (node (lf 31339772796951) (lf 1116994972773449786) (lf 31339772796951) (lf 31339772796951)) (node (lf 12618104419557713788950) (lf 1144016568389681206) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 958547) (lf 1022438072430329888) (lf 958547) (lf 958547))) (node (node (lf 2214797335) (lf 15435874311) (lf 7674737335355692335136) (lf 2214797335)) (node (lf 12819341497) (lf 442420) (lf 12819341497) (lf 12819341497)) (node (lf 1843407) (lf 9298239979323086733370) (lf 1843407) (lf 1843407)) (node (lf 136904835801273) (lf 7969633027961332547596) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12819095707) (lf 139646903238710) (lf 120957419880486) (lf 12819095707)) (node (lf 14027399367) (lf 139652339056726) (lf 14027399367) (lf 14027399367)) (node (lf 57731273252903) (lf 1080987063388209236) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490077) (lf 7969660050658608447502) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1253511) (lf 3490145) (lf 96766955749396) (lf 1253511)) (node (lf 34637904994319) (lf 1294420) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085573321) (lf 112155823800372) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175177957) (lf 1022407285298987028) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956877) (lf 10604306486) (lf 87971265249306) (lf 9731956877)) (node (lf 94300641405253634983526424) (lf 1117005967889727566) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1777753) (lf 139646433132598) (lf 1777753) (lf 1777753)) (node (lf 1859763) (lf 1022438072832983078) (lf 1859763) (lf 1859763))) (node (node (lf 12416458905) (lf 1008901983103090734) (lf 8560081973902582349860) (lf 12416458905)) (node (lf 1597507) (lf 688182) (lf 1597507) (lf 1597507)) (node (lf 17114521759) (lf 8265105227498765598796) (lf 17114521759) (lf 17114521759)) (node (lf 139104664395965) (lf 6789095450437302304780) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11208532131) (lf 1035940073407561804) (lf 7674692312553558081592) (lf 11208532131)) (node (lf 1663115) (lf 138554572243056) (lf 1663115) (lf 1663115)) (node (lf 9076870067985174806694) (lf 8412724221582542372950) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211569) (lf 7010501416418004992014) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 8117423154432903200782) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 136347495596037) (lf 8117450201319434911804) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 927837186387722286) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789404841) (lf 9372063005305799114848) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9597722763) (lf 3408241) (lf 104463537258516) (lf 9597722763)) (node (lf 1369155862660448272) (lf 1135002774213197870) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 5704933443) (lf 1035945568885194804) (lf 5704933443) (lf 5704933443)) (node (lf 16175194319) (lf 1022408384944848918) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 1089588) (lf 107762474844186) (lf 12013723795)) (node (lf 855787295844221098) (lf 1080987066475348064) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1008925627905540248) (lf 7896125300132025040954) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147495) (lf 1022438074309378108) (lf 8121147495) (lf 8121147495))) (node (node (lf 4093861909) (lf 125351036878855) (lf 114360215797796) (lf 4093861909)) (node (lf 1026932878448541828) (lf 117661435084876) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709890961569) (lf 1080977167783460942) (lf 123709890961569) (lf 123709890961569)) (node (lf 3482023) (lf 7010510422517748121612) (lf 3482023) (lf 3482023)))) (node (node (node (lf 303109) (lf 3490125) (lf 6789095454835348815892) (lf 303109)) (node (lf 7046832169) (lf 1035951068658057312) (lf 7969885257028256448574) (lf 7046832169)) (node (lf 114912858300615) (lf 8486511175887282241582) (lf 114912858300615) (lf 114912858300615)) (node (lf 909421) (lf 1022399588180606988) (lf 909421) (lf 909421))) (node (node (lf 112159649513604) (lf 3506553) (lf 84672461881366) (lf 112159649513604)) (node (lf 31339638579237) (lf 117658348077110) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 1117024657037197364) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074417) (lf 1044959918455324698) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10256632912558071889926) (lf 688135) (lf 96767761055776) (lf 10256632912558071889926)) (node (lf 69823216672815) (lf 11677368366) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321741) (lf 1135009369000935482) (lf 6510321741) (lf 6510321741)) (node (lf 66528305946681) (lf 15235416144) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10478164998019837231116) (lf 8926167094) (lf 103365233573926) (lf 10478164998019837231116)) (node (lf 1646665) (lf 15301640276) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 9371972923417646891086) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195157) (lf 8560145011103226118156) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335879) (lf 3424599) (lf 8117288049742616723476) (lf 335879)) (node (lf 10994520702000933650442) (lf 1144040758115811430) (lf 8117540278809540624454) (lf 10994520702000933650442)) (node (lf 62127843434573) (lf 126450682740788) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958059) (lf 1022405085873045518) (lf 1958059) (lf 1958059))) (node (node (lf 7600842271574514024582) (lf 3506559) (lf 107762206408726) (lf 7600842271574514024582)) (node (lf 30239992635415) (lf 112160789921868) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384967) (lf 1026932871938015286) (lf 14564384967) (lf 14564384967)) (node (lf 811091) (lf 1022408385884373028) (lf 811091) (lf 811091))) (node (node (lf 3825410069) (lf 16644087928) (lf 8117504229121800667168) (lf 3825410069)) (node (lf 12819308705) (lf 688180) (lf 12819308705) (lf 12819308705)) (node (lf 17114603735) (lf 7896134317226884448332) (lf 17114603735) (lf 17114603735)) (node (lf 9187586568371679461560) (lf 6051198665889813790732) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1318945) (lf 963872583764852794) (lf 101166881374256) (lf 1318945)) (node (lf 14564270277) (lf 136354475212896) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563297027211302) (lf 1080989262411497556) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195173) (lf 6124994650483552600078) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253509) (lf 3424613) (lf 7674674278363839266836) (lf 1253509)) (node (lf 97318524510375) (lf 16107421808) (lf 97318524510375) (lf 97318524510375)) (node (lf 132505178595473) (lf 1035940071326974004) (lf 132505178595473) (lf 132505178595473)) (node (lf 15906676941) (lf 1022418280415428628) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715085) (lf 10604290132) (lf 91269800181786) (lf 10805715085)) (node (lf 16711622809) (lf 123155906297940) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769431) (lf 1117010363385823286) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389599349) (lf 1022424879364341808) (lf 8389599349) (lf 8389599349))) (node (node (lf 1269787) (lf 1116988374025961518) (lf 7674674287159932289060) (lf 1269787)) (node (lf 14161584323) (lf 15435874358) (lf 14161584323) (lf 14161584323)) (node (lf 53332555800657) (lf 9371909871923351961676) (lf 53332555800657) (lf 53332555800657)) (node (lf 139104597278908) (lf 8117261023746805940236) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 12013854883) (lf 113255335444485) (lf 7674701319752812838968) (lf 12013854883)) (node (lf 44535388872717) (lf 918829986595897390) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731273498697) (lf 9371954913417183887446) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375413) (lf 7010510423617259749390) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 7674638246268285353998) (lf 155653)) (node (lf 55528894308389) (lf 117653516222469) (lf 114361557975096) (lf 55528894308389)) (node (lf 100344827939109294114947084) (lf 837765192095285294) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642341) (lf 9150666042126304673878) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1646737) (lf 3424615) (lf 7674692292762348781588) (lf 1646737)) (node (lf 105015105904807) (lf 95668115259438) (lf 105015105904807) (lf 105015105904807)) (node (lf 132505178579089) (lf 1008919572671742004) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523751535) (lf 1022431474555158548) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027202705) (lf 125354929872996) (lf 7010591495007622332442) (lf 14027202705)) (node (lf 94905178124558541550665754) (lf 138549069316180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769417) (lf 1080987063388209206) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389566549) (lf 15235153968) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671579283) (lf 8925921332) (lf 7010609514903689986084) (lf 10671579283)) (node (lf 55530505150531) (lf 113262180548666) (lf 55530505150531) (lf 55530505150531)) (node (lf 1585320401323098144) (lf 8855464088253328293964) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 14093884496544902529086) (lf 6789122472035066576908) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597575) (lf 3547567) (lf 114358739402766) (lf 1597575)) (node (lf 1035923583082487942) (lf 138547525812308) (lf 8117540273311982485564) (lf 1035923583082487942)) (node (lf 8117504253868195217548) (lf 963865983540953134) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789388457) (lf 9298240002412830916708) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476787339) (lf 3391859) (lf 107762072190996) (lf 11476787339)) (node (lf 16174686353) (lf 10603888692) (lf 16174686353) (lf 16174686353)) (node (lf 1728707) (lf 1026943867054456884) (lf 1728707) (lf 1728707)) (node (lf 17114718415) (lf 1022438071759241238) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220629) (lf 12482723845) (lf 120956614574106) (lf 1220629)) (node (lf 1548349) (lf 1117018062517633124) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 927843783457488954) (lf 1810643) (lf 1810643)) (node (lf 8523800631) (lf 15235268670) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214764557) (lf 138547391594548) (lf 8117360117232259432486) (lf 2214764557)) (node (lf 98531217785703672605851654) (lf 136353133035596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843875) (lf 8412679181188222074958) (lf 843875) (lf 843875)) (node (lf 3227913) (lf 6936804511016068513804) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1613957) (lf 3244369) (lf 7969687075554907602964) (lf 1613957)) (node (lf 15637749927) (lf 1035953267681312868) (lf 8560262132181328658494) (lf 15637749927)) (node (lf 114912858267791) (lf 8855473078959908634670) (lf 114912858267791) (lf 114912858267791)) (node (lf 909387) (lf 1022418279878557708) (lf 909387) (lf 909387))) (node (node (lf 81605370723237347941498886) (lf 3391869) (lf 7674593214670058078230) (lf 81605370723237347941498886)) (node (lf 31339638464533) (lf 138549069316150) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400518164) (lf 918836583665713206) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132506789224625) (lf 1022418281220735008) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 711652314142883974) (lf 15033491552) (lf 8117414157129253093408) (lf 711652314142883974)) (node (lf 12819226783) (lf 11677630510) (lf 12819226783) (lf 12819226783)) (node (lf 8389369933) (lf 8412724206189379584058) (lf 8389369933) (lf 8389369933)) (node (lf 113643491687329514818043960) (lf 1044959922884509788) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88521357582479) (lf 125353251864630) (lf 8560145025396877279270) (lf 88521357582479)) (node (lf 5436416069) (lf 17046683732) (lf 5436416069) (lf 5436416069)) (node (lf 134705543946405) (lf 1026938369496236116) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227927) (lf 8117504218126684389388) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598021) (lf 3227993) (lf 8117306064141126238228) (lf 598021)) (node (lf 12550758539) (lf 1144050653720461432) (lf 127557308317776) (lf 12550758539)) (node (lf 53331750395921) (lf 102260219002932) (lf 53331750395921) (lf 53331750395921)) (node (lf 1941613) (lf 1022425976594284558) (lf 1941613) (lf 1941613))) (node (node (lf 5435957263) (lf 9060384773) (lf 120956346138646) (lf 5435957263)) (node (lf 1515577) (lf 1144026466142371916) (lf 1515577) (lf 1515577)) (node (lf 14430134423) (lf 1080977167783411766) (lf 14430134423) (lf 14430134423)) (node (lf 2007267) (lf 15235055652) (lf 2007267) (lf 2007267))) (node (node (lf 10268893333) (lf 95666437521454) (lf 6789149506826970382372) (lf 10268893333)) (node (lf 12416589985) (lf 16107044916) (lf 12416589985) (lf 12416589985)) (node (lf 2089175) (lf 1008918473160163404) (lf 2089175) (lf 2089175)) (node (lf 1007675) (lf 7674512144379207122956) (lf 1007675) (lf 1007675))) (node (node (lf 10805829777) (lf 1144016568860000314) (lf 107763951239216) (lf 10805829777)) (node (lf 5302231115) (lf 136354743648356) (lf 5302231115) (lf 5302231115)) (node (lf 128108608413863) (lf 1135033558256894036) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227943) (lf 7969687072256372719630) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286731) (lf 3211577) (lf 96766553096206) (lf 286731)) (node (lf 1026913085091496068) (lf 123154228576340) (lf 7231979464182001549372) (lf 1026913085091496068)) (node (lf 112713566560397) (lf 1116988373153005614) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807456308923179341512744) (lf 9372081014206750490710) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7379454317793767374980) (lf 3260777) (lf 103364025614356) (lf 7379454317793767374980)) (node (lf 8781442908838841073806) (lf 95668115505198) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8265082710607389065360) (lf 117653516222516) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7449927759) (lf 1022438071625023508) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812111379) (lf 136350046150776) (lf 8117414153830718210074) (lf 1812111379)) (node (lf 105016045559979) (lf 1035945572643422294) (lf 105016045559979) (lf 105016045559979)) (node (lf 103972048137830297449857048) (lf 1117018059967332406) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7852433461) (lf 1022425979412856888) (lf 7852433461) (lf 7852433461))) (node (node (lf 12550627467) (lf 113258623778868) (lf 7305766427282834440228) (lf 12550627467)) (node (lf 97926681079912863791333380) (lf 125356808634426) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305049) (lf 9150621000632472748108) (lf 15101305049) (lf 15101305049)) (node (lf 17114783935) (lf 7674566187574735667212) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1335443) (lf 3342661) (lf 5903633724897170210836) (lf 1335443)) (node (lf 3288670247) (lf 1026938371845161046) (lf 7305793463174249873470) (lf 3288670247)) (node (lf 8707854109071898083468) (lf 1116988373153251374) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905372803241) (lf 9298240003512342544486) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7453250302387237781643) (lf 3539315) (lf 114359142055956) (lf 7453250302387237781643)) (node (lf 3959857203) (lf 136350046027828) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 1144037459110920244) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974385) (lf 1022413882771505178) (lf 1974385) (lf 1974385))) (node (node (lf 5704687637) (lf 13690830855) (lf 6789149504627947126816) (lf 5704687637)) (node (lf 8389107765) (lf 1135033560538775654) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 8855364999165921312826) (lf 1663131) (lf 1663131)) (node (lf 17114800375) (lf 1022435875957178438) (lf 17114800375) (lf 17114800375))) (node (node (lf 6241394701) (lf 102263507337270) (lf 7231952430489609371686) (lf 6241394701)) (node (lf 127008023044291) (lf 117661569302606) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892579) (lf 9298122896727891165262) (lf 1892579) (lf 1892579)) (node (lf 3195149) (lf 7969840193544191967244) (lf 3195149) (lf 3195149)))) (node (node (node (lf 581639) (lf 3391829) (lf 6493974571253223391252) (lf 581639)) (node (lf 12416589993) (lf 1117018060839911524) (lf 7674737355146901635140) (lf 12416589993)) (node (lf 13893197967) (lf 9372062977818008420398) (lf 13893197967) (lf 13893197967)) (node (lf 109412288176133264657432618) (lf 1022431474018287628) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113811198713999) (lf 3506557) (lf 7674674279463350894614) (lf 113811198713999)) (node (lf 93091568007182266614972436) (lf 102265185271866) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106488855) (lf 1080966172666970166) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919390896) (lf 1022425977802244128) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 963857191810515078) (lf 15301927012) (lf 8560145022098342395936) (lf 963857191810515078)) (node (lf 140200551866543) (lf 126455514972206) (lf 140200551866543) (lf 140200551866543)) (node (lf 139103322218701) (lf 9371954898024021098554) (lf 139103322218701) (lf 139103322218701)) (node (lf 136905641238745) (lf 5903597691702104670220) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12819112095) (lf 131948911968261) (lf 108862791794726) (lf 12819112095)) (node (lf 7047094345) (lf 131955757547606) (lf 7047094345) (lf 7047094345)) (node (lf 9003056068993060733092) (lf 1144031961552699476) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162395) (lf 127552744914956) (lf 3162395) (lf 3162395)))) (node (node (node (lf 79791760605869320014184452) (lf 3408225) (lf 91269397528596) (lf 79791760605869320014184452)) (node (lf 26941189349391) (lf 12483543098) (lf 26941189349391) (lf 26941189349391)) (node (lf 101553901350691461298454544) (lf 1135009369000722484) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389501029) (lf 15234875406) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288604689) (lf 1294471) (lf 7010483408616565243930) (lf 3288604689)) (node (lf 66524279119913) (lf 1026933975342153806) (lf 66524279119913) (lf 66524279119913)) (node (lf 16577650839) (lf 126450682986550) (lf 16577650839) (lf 16577650839)) (node (lf 2023635) (lf 1022425978204897318) (lf 2023635) (lf 2023635))) (node (node (lf 10805780629) (lf 95663149137925) (lf 6789194542823244169252) (lf 10805780629)) (node (lf 104466222547104) (lf 12482723894) (lf 104466222547104) (lf 104466222547104)) (node (lf 2089119) (lf 1117004865827668044) (lf 2089119) (lf 2089119)) (node (lf 14020088513050675216444) (lf 81373255860236) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1008894837821472912) (lf 963882479503720524) (lf 120958090969136) (lf 1008894837821472912)) (node (lf 13758980235) (lf 136354877866086) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266394278) (lf 1135043453861691476) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440943) (lf 7674566188674247294990) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 8117414147233648443406) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 125353386082388) (lf 8560145037491505184828) (lf 1368103)) (node (lf 114912724033677) (lf 918829987132964910) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835916005) (lf 9298194964217533874272) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2885787659) (lf 3457387) (lf 7969849205141493235732) (lf 2885787659)) (node (lf 1450033) (lf 1035923582410866734) (lf 1450033) (lf 1450033)) (node (lf 8855446076609772716176) (lf 138546787287092) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7449731119) (lf 1022401787874983958) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 11678031918) (lf 8117423161029972967450) (lf 12013707411)) (node (lf 103916399583387) (lf 1144031963700510806) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904298930377) (lf 1144050653250650166) (lf 136904298930377) (lf 136904298930377)) (node (lf 138555110105316) (lf 15235219512) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 4093911067) (lf 117656670355508) (lf 7674728330355460833316) (lf 4093911067)) (node (lf 918844288368394372) (lf 139650460008506) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101272225) (lf 9372062994310682837068) (lf 15101272225) (lf 15101272225)) (node (lf 3195139) (lf 7231862344203410636812) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3342663) (lf 82473304375316) (lf 1089541)) (node (lf 3825541157) (lf 1117010364258517078) (lf 8560172060188781084734) (lf 3825541157)) (node (lf 12322920481182758551622) (lf 9150548926545760272430) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9150634525732254580904) (lf 9298276037806919712880) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9887797105876965343236) (lf 3424633) (lf 120956211920916) (lf 9887797105876965343236)) (node (lf 12550824099) (lf 112160789856310) (lf 12550824099) (lf 12550824099)) (node (lf 64327403610181) (lf 1144039658134208564) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577312605488510992432) (lf 1022431474957811738) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10000416900) (lf 13825064967) (lf 7674638256163890004000) (lf 10000416900)) (node (lf 34638576148527) (lf 1135043456143425656) (lf 34638576148527) (lf 34638576148527)) (node (lf 68725987057749) (lf 1008908577555513402) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114783959) (lf 1022435876628267088) (lf 17114783959) (lf 17114783959))) (node (node (lf 6241624085) (lf 113258623778870) (lf 101166210285606) (lf 6241624085)) (node (lf 8486466154191170060422) (lf 138552290541646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731139018789) (lf 9298167932724164952142) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244303) (lf 7231979437793722482700) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1630343) (lf 3539285) (lf 7231844334202947633172) (lf 1630343)) (node (lf 3959808043) (lf 1080990363466727526) (lf 120959433146436) (lf 3959808043)) (node (lf 8781587041621250719886) (lf 5637586996) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941675) (lf 15234859020) (lf 1941675) (lf 1941675))) (node (node (lf 7600770206283894702214) (lf 3408255) (lf 7231979443291280621590) (lf 7600770206283894702214)) (node (lf 34638441930791) (lf 1135009371282964538) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419557713690646) (lf 112155823800374) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 974947) (lf 1044959918857977888) (lf 974947) (lf 974947))) (node (node (lf 3825410071) (lf 15436144742) (lf 7969885240535582031904) (lf 3825410071)) (node (lf 12819341489) (lf 12482723892) (lf 12819341489) (lf 12819341489)) (node (lf 2089185) (lf 9372026955618059157562) (lf 2089185) (lf 2089185)) (node (lf 1121531563521933528) (lf 78074720927756) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10671546511) (lf 139647037456438) (lf 127554489745446) (lf 10671546511)) (node (lf 14564270279) (lf 125359358771296) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798918) (lf 1135030259721961556) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178785) (lf 8559955861018387841038) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384583) (lf 3514795) (lf 6936804515414115024916) (lf 1384583)) (node (lf 34637770711055) (lf 14362591318) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178595529) (lf 963882476215304244) (lf 132505178595529) (lf 132505178595529)) (node (lf 16980517101) (lf 1022408384810631188) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805715087) (lf 102265185689658) (lf 90170288537626) (lf 10805715087)) (node (lf 11511308765289750265880) (lf 1135020366399242318) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332287348821) (lf 1008923970718318646) (lf 53332287348821) (lf 53332287348821)) (node (lf 1728691) (lf 1044959919260631078) (lf 1728691) (lf 1728691))) (node (node (lf 14563942553) (lf 1035923580733145134) (lf 96768029491236) (lf 14563942553)) (node (lf 4765294659) (lf 14362001462) (lf 4765294659) (lf 4765294659)) (node (lf 17114456223) (lf 8486466156383682871372) (lf 17114456223) (lf 17114456223)) (node (lf 139104127525053) (lf 6936669403027247153164) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11476967587) (lf 1035940073541779532) (lf 103366441533496) (lf 11476967587)) (node (lf 1679437) (lf 139654083887216) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 8486511197877514797142) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 7969732108252646506510) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 8560145012202737745934) (lf 1597573)) (node (lf 127005338427555) (lf 136348368306260) (lf 107764756545596) (lf 127005338427555)) (node (lf 121509793800333) (lf 8265069182209072152622) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835915977) (lf 9372081019704308629600) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403029131) (lf 3441009) (lf 7305793440084505690132) (lf 10403029131)) (node (lf 11879702697) (lf 1144009973467955246) (lf 11879702697) (lf 11879702697)) (node (lf 5704933395) (lf 1080981565829988404) (lf 5704933395) (lf 5704933395)) (node (lf 16175194287) (lf 1022413882503069718) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 1105972) (lf 108861986488346) (lf 14161207443)) (node (lf 855787295844221082) (lf 1135030262003892320) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1117015867454570648) (lf 8265060181606887161914) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8121147479) (lf 990895280369664060) (lf 8121147479) (lf 8121147479))) (node (node (lf 6241345557) (lf 126452763508788) (lf 118758262374436) (lf 6241345557)) (node (lf 1026932878649892996) (lf 123158993305676) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709890896033) (lf 1117005965339295822) (lf 123709890896033) (lf 123709890896033)) (node (lf 3514795) (lf 7969741114352389636108) (lf 3514795) (lf 3514795)))) (node (node (node (lf 565253) (lf 3440975) (lf 6936669407425293664276) (lf 565253)) (node (lf 7046897705) (lf 1117015860944044039) (lf 108864402407486) (lf 7046897705)) (node (lf 14027448523) (lf 9298167915131978907694) (lf 14027448523) (lf 14027448523)) (node (lf 893027) (lf 1022401787203895308) (lf 893027) (lf 893027))) (node (node (lf 112159850864772) (lf 3539321) (lf 6789122477532624715798) (lf 112159850864772)) (node (lf 31339638579221) (lf 123155906297910) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 1135039055815114804) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507191877809) (lf 15234973722) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10256777027746147745798) (lf 14362386518) (lf 7010591498306157215776) (lf 10256777027746147745798)) (node (lf 1432179320012849198) (lf 11677384750) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 8389402717) (lf 1144016568389894202) (lf 8389402717) (lf 8389402717)) (node (lf 66527500640313) (lf 1022438076188426328) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10478164998020239884300) (lf 9060384822) (lf 7231979452087373643814) (lf 10478164998020239884300)) (node (lf 4899528773) (lf 15435874388) (lf 4899528773) (lf 4899528773)) (node (lf 130307766132933) (lf 9150621001731984375886) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277077) (lf 104463000387596) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598023) (lf 3473751) (lf 87970862596116) (lf 598023)) (node (lf 11745452195) (lf 1144040758250029158) (lf 118760544075846) (lf 11745452195)) (node (lf 62127843434569) (lf 131948911968308) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859787) (lf 1022407284896333838) (lf 1859787) (lf 1859787))) (node (node (lf 1187857) (lf 3539327) (lf 7969885235038023893014) (lf 1187857)) (node (lf 34638307581975) (lf 1008918477321011276) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577667287) (lf 1080976068271767606) (lf 16577667287) (lf 16577667287)) (node (lf 811059) (lf 1022418281489170468) (lf 811059) (lf 811059))) (node (node (lf 5972893717) (lf 16912449541) (lf 114359947362336) (lf 5972893717)) (node (lf 12819243169) (lf 14362001460) (lf 12819243169) (lf 12819243169)) (node (lf 15101255839) (lf 8412643151291691417676) (lf 15101255839) (lf 15101255839)) (node (lf 1121531562716496056) (lf 6789068428839538032652) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6509830169) (lf 1008908580038639674) (lf 103365904662576) (lf 6509830169)) (node (lf 15638012101) (lf 138553498501216) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777095) (lf 1117018059967332436) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227941) (lf 7305586271203111387150) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384581) (lf 3457381) (lf 8117396136133673811988) (lf 1384581)) (node (lf 97318524510351) (lf 16644292728) (lf 97318524510351) (lf 97318524510351)) (node (lf 123709085556937) (lf 1080976068271767604) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980484301) (lf 1022420479438716948) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456909) (lf 10604306516) (lf 7969786158045244817434) (lf 11879456909)) (node (lf 136351858360472) (lf 125354929586260) (lf 136351858360472) (lf 136351858360472)) (node (lf 53332287332425) (lf 1135024762163740726) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121131109) (lf 1022425978875985968) (lf 8121131109) (lf 8121131109))) (node (node (lf 3959644179) (lf 1116988374160179246) (lf 7969822192339821985828) (lf 3959644179)) (node (lf 13624729795) (lf 16107044918) (lf 13624729795) (lf 13624729795)) (node (lf 53332555800609) (lf 8412724216084984234060) (lf 53332555800609) (lf 53332555800609)) (node (lf 139104060407996) (lf 8559982881516640485388) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 12013887651) (lf 113258623828046) (lf 7969849224932702535736) (lf 12013887651)) (node (lf 51132727140365) (lf 927837185984856110) (lf 51132727140365) (lf 51132727140365)) (node (lf 57731273498665) (lf 8486529212276024311894) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391797) (lf 7674593210272011567118) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 548869) (lf 3408183) (lf 7969786151448175050766) (lf 548869)) (node (lf 10773132748219717271556) (lf 117656670355540) (lf 118759604551736) (lf 10773132748219717271556)) (node (lf 100344827939107644646129676) (lf 95663149203502) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454227529) (lf 9372026971011221946454) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1384601) (lf 3457383) (lf 7969840197942238478356) (lf 1384601)) (node (lf 96218744414351) (lf 837765198806204462) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353737) (lf 1080977167783411764) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211023) (lf 972858890016981012) (lf 7584211023) (lf 7584211023))) (node (node (lf 7674638256168252850316) (lf 126454441500774) (lf 8117396139432208695322) (lf 7674638256168252850316)) (node (lf 94905178115550791936065562) (lf 139648580960340) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103971162662587912732344344) (lf 1135030259721961526) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389566517) (lf 1022420481854636088) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671579275) (lf 102263507337268) (lf 7674692301558441803812) (lf 10671579275)) (node (lf 55530505183301) (lf 12482936890) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401323032608) (lf 9150611993433217990732) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 1720444884832141374) (lf 6936696424625011425292) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1204363) (lf 3178821) (lf 118756785979406) (lf 1204363)) (node (lf 1035923583015338118) (lf 139646903238740) (lf 118759872987196) (lf 1035923583015338118)) (node (lf 8707800064226900869260) (lf 1026916379263664174) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835899593) (lf 9372026978707803340900) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624270987) (lf 3424627) (lf 108861583835156) (lf 13624270987)) (node (lf 1080961229026295952) (lf 117658348077108) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1728659) (lf 1035951066443415604) (lf 1728659) (lf 1728659)) (node (lf 17114718383) (lf 1044959918186889238) (lf 17114718383) (lf 17114718383))) (node (node (lf 3556941843) (lf 12483338298) (lf 127553684439066) (lf 3556941843)) (node (lf 4094124085) (lf 1144039660281905252) (lf 4094124085) (lf 4094124085)) (node (lf 1810635) (lf 7896134307331279798330) (lf 1810635) (lf 1810635)) (node (lf 7986798679) (lf 1022425980218163268) (lf 7986798679) (lf 7986798679))) (node (node (lf 4093911061) (lf 139646432870405) (lf 8560081975002093977638) (lf 4093911061)) (node (lf 98531217821732469624815622) (lf 138552156323916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811075) (lf 8486466157483194499150) (lf 811075) (lf 811075)) (node (lf 3260681) (lf 7010591487311040937996) (lf 3260681) (lf 3260681)))) (node (node (node (lf 122887) (lf 3260753) (lf 8117261028144852451348) (lf 122887)) (node (lf 11879653541) (lf 1080989263820882020) (lf 118760007204926) (lf 11879653541)) (node (lf 16040730831) (lf 9298194936729743179822) (lf 16040730831) (lf 16040730831)) (node (lf 909355) (lf 1022420478901846028) (lf 909355) (lf 909355))) (node (node (lf 9961593105863934074886) (lf 3416479) (lf 8560036930209727168534) (lf 9961593105863934074886)) (node (lf 33538661720085) (lf 139648580960310) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 927843783054671926) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587536) (lf 1022420480244023328) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7895918115861830975622) (lf 15301640197) (lf 103364830920736) (lf 7895918115861830975622)) (node (lf 17114325167) (lf 117659421818926) (lf 17114325167) (lf 17114325167)) (node (lf 15101305037) (lf 8486511182484352008250) (lf 15101305037) (lf 15101305037)) (node (lf 136905775456473) (lf 14764761180) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805829783) (lf 125353386082358) (lf 104464745218086) (lf 10805829783)) (node (lf 5973286981) (lf 123159664394326) (lf 5973286981) (lf 5973286981)) (node (lf 9003074085041039229124) (lf 1080981565829988436) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277079) (lf 114358605185036) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204817) (lf 3277145) (lf 90169885884436) (lf 204817)) (node (lf 837765199679471754) (lf 11678236718) (lf 120960775323736) (lf 837765199679471754)) (node (lf 62128917192777) (lf 963872580610506804) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194661) (lf 936826794463068174) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731789) (lf 131950455947269) (lf 127553416003606) (lf 2214731789)) (node (lf 31339772813353) (lf 113260301549646) (lf 31339772813353) (lf 31339772813353)) (node (lf 118211661586583) (lf 1117005965339246646) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007251) (lf 1022413883576811558) (lf 2007251) (lf 2007251))) (node (node (lf 10805780631) (lf 95666437537838) (lf 6936723459416915230756) (lf 10805780631)) (node (lf 855787295642878112) (lf 16643981364) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1761439) (lf 1026932871938080844) (lf 1761439) (lf 1761439)) (node (lf 2072701) (lf 7969660049559096819724) (lf 2072701) (lf 2072701))) (node (node (lf 15100813471) (lf 927853682484691020) (lf 108863462883376) (lf 15100813471)) (node (lf 13893214411) (lf 138553766936676) (lf 13893214411) (lf 13893214411)) (node (lf 131407143297191) (lf 1144040757645852756) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260711) (lf 84671925010446) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548875) (lf 3277113) (lf 7010591488410552565774) (lf 548875)) (node (lf 1026913085091496068) (lf 123151745449991) (lf 7674701321951836094524) (lf 1026913085091496068)) (node (lf 121509793849485) (lf 7600896323561772761134) (lf 121509793849485) (lf 121509793849485)) (node (lf 108807751456828358694338600) (lf 8486529217773582450784) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1138699) (lf 3309929) (lf 7231979442191768993812) (lf 1138699)) (node (lf 8781505959783715651726) (lf 963865988372807726) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855378520966094717072) (lf 125351037141044) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7449927727) (lf 1044959918052671508) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812127763) (lf 138549069316101) (lf 8560136011600552755226) (lf 1812127763)) (node (lf 105016045559963) (lf 1080981568917209174) (lf 105016045559963) (lf 105016045559963)) (node (lf 136904298930391) (lf 1144039658134208566) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980582645) (lf 1022435875017654328) (lf 16980582645) (lf 16980582645))) (node (node (lf 837756402512576650) (lf 113254932578311) (lf 7674701308757696561188) (lf 837756402512576650)) (node (lf 97926681115941660810297348) (lf 126456320278586) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305041) (lf 9371981929517390020684) (lf 15101305041) (lf 15101305041)) (node (lf 17114718399) (lf 8117288045344570212364) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1597587) (lf 3162439) (lf 6789077440436839301140) (lf 1597587)) (node (lf 3825541159) (lf 1035945571099918422) (lf 7674728344649111994430) (lf 3825541159)) (node (lf 1695823) (lf 1135002771931168814) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063176) (lf 9372026979807314968678) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1155085) (lf 3252619) (lf 8117540251321749930004) (lf 1155085)) (node (lf 3557187603) (lf 138549069316148) (lf 3557187603) (lf 3557187603)) (node (lf 51133264076869) (lf 1035953265466703924) (lf 51133264076869) (lf 51133264076869)) (node (lf 62129722499121) (lf 1022418280818081818) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 83418980840614172431630340) (lf 13691314252) (lf 7010510433512864399392) (lf 83418980840614172431630340)) (node (lf 16980091067) (lf 1144040759793533030) (lf 16980091067) (lf 16980091067)) (node (lf 120960373571738) (lf 9150512904345811009594) (lf 120960373571738) (lf 120960373571738)) (node (lf 16712130791) (lf 1022438074980466758) (lf 16712130791) (lf 16712130791))) (node (node (lf 6241624097) (lf 112155286749189) (lf 7674674288259443916838) (lf 6241624097)) (node (lf 127008023109831) (lf 123159127523406) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859779) (lf 9371909873022863589454) (lf 1859779) (lf 1859779)) (node (lf 3244301) (lf 8117414146134136815628) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1171591) (lf 3424597) (lf 6789122476433113088020) (lf 1171591)) (node (lf 15637815465) (lf 1117018059967332359) (lf 7969885260326791331908) (lf 15637815465)) (node (lf 16040714439) (lf 102258474139700) (lf 16040714439) (lf 16040714439)) (node (lf 1958125) (lf 1022435872064864268) (lf 1958125) (lf 1958125))) (node (node (lf 96217938911371) (lf 3539325) (lf 101165136543766) (lf 96217938911371)) (node (lf 93091568025196665124454420) (lf 1008908581716361274) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 47834326425623) (lf 1116994970222805046) (lf 47834326425623) (lf 47834326425623)) (node (lf 1085498367650955440) (lf 1022431475360464928) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1253401) (lf 15435874309) (lf 104464342564896) (lf 1253401)) (node (lf 140200551768223) (lf 131953073193006) (lf 140200551768223) (lf 140200551768223)) (node (lf 138553499295948) (lf 8855464078357723643962) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905641238713) (lf 6493893502061884063756) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10671579287) (lf 136348368306230) (lf 114360350015526) (lf 10671579287)) (node (lf 7047159881) (lf 136353804124246) (lf 7047159881) (lf 7047159881)) (node (lf 9003074083391570215076) (lf 1026943867054456916) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195163) (lf 6124985643284297842702) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1106053) (lf 3440993) (lf 7969786154746709934100) (lf 1106053)) (node (lf 34637904994343) (lf 13691502668) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553901350691461164236816) (lf 1144016568389681204) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7315693645) (lf 1022401787740766228) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436088337) (lf 95668115922990) (lf 7674566195271317061658) (lf 5436088337)) (node (lf 66524279119897) (lf 1035941174596911182) (lf 66524279119897) (lf 66524279119897)) (node (lf 135804116066455) (lf 131948912214070) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023603) (lf 936839988602601510) (lf 2023603) (lf 2023603))) (node (node (lf 12416393365) (lf 95666572001326) (lf 7010555471708161441828) (lf 12416393365)) (node (lf 104465954111648) (lf 13690830902) (lf 104465954111648) (lf 104465954111648)) (node (lf 17114521807) (lf 1135019264605585484) (lf 17114521807) (lf 17114521807)) (node (lf 14020088513050138345532) (lf 82472767504396) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2617548835) (lf 1026932874152804428) (lf 127555160834096) (lf 2617548835)) (node (lf 1695947) (lf 139653412798566) (lf 1695947) (lf 1695947)) (node (lf 8781695141208057757862) (lf 1144050653250650196) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457327) (lf 7969714093854136991758) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 8560136005003482988558) (lf 1138821)) (node (lf 56628540203047) (lf 126452763508820) (lf 104466221613116) (lf 56628540203047)) (node (lf 130306960662733) (lf 7896125293534955274286) (lf 130306960662733) (lf 130306960662733)) (node (lf 136905372803303) (lf 9371981940512506298464) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5033271307) (lf 3285391) (lf 8117423157731438084116) (lf 5033271307)) (node (lf 1369121227842846736) (lf 1080959578684653614) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1728595) (lf 1008923970718318644) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 1022405086409916438) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 11678048302) (lf 104463939911706) (lf 14161191059)) (node (lf 105015911276699) (lf 1026943870946803808) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930329) (lf 7600977394952135344186) (lf 136904298930329) (lf 136904298930329)) (node (lf 2023543) (lf 1022421581634715708) (lf 2023543) (lf 2023543))) (node (node (lf 6241394715) (lf 123154228576308) (lf 108862657576996) (lf 6241394715)) (node (lf 8412634141899923931268) (lf 113263388508236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101206689) (lf 963883575726997582) (lf 15101206689) (lf 15101206689)) (node (lf 3293443) (lf 7674584201973245181964) (lf 3293443) (lf 3293443)))) (node (node (node (lf 106501) (lf 3440973) (lf 5903651739295679725588) (lf 106501)) (node (lf 7046766629) (lf 1117010363385823239) (lf 107764890763326) (lf 7046766629)) (node (lf 100949364581849158054887438) (lf 9371909855430677545006) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9150666052579047833768) (lf 1022395190134030348) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 79174300680324) (lf 3449251) (lf 127553281785876) (lf 79174300680324)) (node (lf 12550824083) (lf 113260301500470) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 1080990361923141684) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488510795824) (lf 1022435873004388378) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10201768068) (lf 688133) (lf 7969786161343779700768) (lf 10201768068)) (node (lf 69823216705591) (lf 1144050655398183032) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321749) (lf 1080966172667183162) (lf 6510321749) (lf 6510321749)) (node (lf 16577781975) (lf 1022438075651555408) (lf 16577781975) (lf 16577781975))) (node (node (lf 6241624077) (lf 113254932594695) (lf 7010609516003201613862) (lf 6241624077)) (node (lf 8486466157489772093574) (lf 14362001492) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598678076773038304280644) (lf 9371954909019137376334) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260687) (lf 7969849200743446724620) (lf 3260687) (lf 3260687)))) (node (node (node (lf 139271) (lf 3359063) (lf 7674566191972782178324) (lf 139271)) (node (lf 3959775267) (lf 1117019160351539302) (lf 127556503011396) (lf 3959775267)) (node (lf 1712209) (lf 117653515976756) (lf 1712209) (lf 1712209)) (node (lf 1958115) (lf 1022398488803180558) (lf 1958115) (lf 1958115))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 7674701301061115166742) (lf 7600842263877932630150)) (node (lf 34638441930775) (lf 1144016570537721914) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419007622332438) (lf 963882476215304246) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 974931) (lf 10738229280) (lf 974931) (lf 974931))) (node (node (lf 5972893719) (lf 16107217008) (lf 108862389141536) (lf 5972893719)) (node (lf 12819341473) (lf 13690830900) (lf 12819341473) (lf 12819341473)) (node (lf 1843359) (lf 9372062984415078187066) (lf 1843359) (lf 1843359)) (node (lf 1121531563521933496) (lf 5682263784414951669772) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12819095703) (lf 927843786745823290) (lf 8117396151526836600880) (lf 12819095703)) (node (lf 15638012103) (lf 126458870415456) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798886) (lf 1144037459110920276) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244321) (lf 81373390077966) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646727) (lf 3375461) (lf 7010591491709087449108) (lf 1646727)) (node (lf 91277957943850287122169894) (lf 15033679968) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132506252353743) (lf 1008918473160097844) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177933) (lf 747678910258659348) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456911) (lf 113260301500421) (lf 7010510430214329516058) (lf 11879456911)) (node (lf 11511308765289616048152) (lf 1144027565653999694) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426882133) (lf 1035945568885194806) (lf 66526426882133) (lf 66526426882133)) (node (lf 1108019663920054450) (lf 15235072038) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14564139161) (lf 1080959575597105157) (lf 7010591500505180471332) (lf 14564139161)) (node (lf 5570601027) (lf 15033172022) (lf 5570601027) (lf 5570601027)) (node (lf 1144037465017401502) (lf 8855401037858544992332) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 139104597410012) (lf 7674539165976971395084) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 12013838499) (lf 1080976069681348684) (lf 7231979461982978293816) (lf 12013838499)) (node (lf 42336231399437) (lf 139654620758136) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243941) (lf 8855446079352376918102) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260721) (lf 8560027918612425900046) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1138823) (lf 3244351) (lf 104463134605326) (lf 1138823)) (node (lf 783718705347707014) (lf 136347495596039) (lf 8117459208518689669180) (lf 783718705347707014)) (node (lf 130305886822541) (lf 8486430111093989425198) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835915945) (lf 9150621013826612281444) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476770955) (lf 3457393) (lf 7674728321559367811092) (lf 11476770955)) (node (lf 11879702673) (lf 10603642932) (lf 11879702673) (lf 11879702673)) (node (lf 5839151171) (lf 1117010363385823284) (lf 5839151171) (lf 5839151171)) (node (lf 17114718439) (lf 1022418280549646358) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013756563) (lf 442373) (lf 8117504225823265783834) (lf 12013756563)) (node (lf 855787295844155546) (lf 1144037461258649696) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1117012018962432152) (lf 8412634134196832010298) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121147447) (lf 15235252284) (lf 8121147447) (lf 8121147447))) (node (node (lf 4093861901) (lf 131950321729588) (lf 120957285662756) (lf 4093861901)) (node (lf 1630279) (lf 125358016593996) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 1135020364117213262) (lf 123709622460577) (lf 123709622460577)) (node (lf 3383707) (lf 91268860657676) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155205) (lf 3457359) (lf 7010456383720266088468) (lf 1155205)) (node (lf 11342766245) (lf 1135030260326170720) (lf 8560226103384309628990) (lf 11342766245)) (node (lf 114912858300559) (lf 9371954891426951331886) (lf 114912858300559) (lf 114912858300559)) (node (lf 893003) (lf 1022405085738827788) (lf 893003) (lf 893003))) (node (node (lf 1171471) (lf 3187075) (lf 7969714098252183502870) (lf 1171471)) (node (lf 33538661834789) (lf 125354929586230) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762974726248130400632852) (lf 1144046255204073524) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856721) (lf 1022407286104293408) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84023517546404981246148614) (lf 14362001415) (lf 7969822190140798730272) (lf 84023517546404981246148614)) (node (lf 12819325103) (lf 102266258800686) (lf 12819325103) (lf 12819325103)) (node (lf 68725718556749) (lf 8265105217603160948794) (lf 68725718556749) (lf 68725718556749)) (node (lf 13872496543863466164312) (lf 1044959922616074328) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88521357615255) (lf 117653515976709) (lf 7674701309857208188966) (lf 88521357615255)) (node (lf 5436416071) (lf 16107044948) (lf 5436416071) (lf 5436416071)) (node (lf 130307766132901) (lf 9371981930616901648462) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326229) (lf 8117450174931155845132) (lf 3326229) (lf 3326229)))) (node (node (node (lf 139269) (lf 3490135) (lf 7010501419716539875348) (lf 139269)) (node (lf 12550791339) (lf 1135043453861691397) (lf 120959567364166) (lf 12550791339)) (node (lf 62128917192783) (lf 139646432886836) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859755) (lf 1022408384407977998) (lf 1859755) (lf 1859755))) (node (node (lf 1140973581) (lf 1089543) (lf 108861718052886) (lf 1140973581)) (node (lf 93696104730989123407855654) (lf 1080976071359070284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384919) (lf 963883575726948406) (lf 14564384919) (lf 14564384919)) (node (lf 679987) (lf 1022420480512458788) (lf 679987) (lf 679987))) (node (node (lf 3825475609) (lf 16912523388) (lf 118757993938976) (lf 3825475609)) (node (lf 12685090993) (lf 15033172020) (lf 12685090993) (lf 12685090993)) (node (lf 15101190303) (lf 9150512914241415659596) (lf 15101190303) (lf 15101190303)) (node (lf 1121530463204868280) (lf 6936642381429482881036) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 6509830161) (lf 1008908580172857402) (lf 7231979457584931782704) (lf 6509830161)) (node (lf 14564335817) (lf 139653010145376) (lf 14564335817) (lf 14564335817)) (node (lf 131407277777063) (lf 1135032458745249876) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309861) (lf 82472901722126) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646725) (lf 3506533) (lf 101165002326036) (lf 1646725)) (node (lf 97318524477583) (lf 16912728188) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178579145) (lf 1117004865827602484) (lf 132505178579145) (lf 132505178579145)) (node (lf 1135039063399366860) (lf 855765299705135124) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 14026940557) (lf 117658348077061) (lf 8117360110635189665818) (lf 14026940557)) (node (lf 1531963) (lf 126454441230420) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 1144031961552699446) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121131093) (lf 1022431476434206768) (lf 8121131093) (lf 8121131093))) (node (node (lf 3959644171) (lf 1135002772535476270) (lf 8117396144929766834212) (lf 3959644171)) (node (lf 14161600707) (lf 16912449590) (lf 14161600707) (lf 14161600707)) (node (lf 53332555735073) (lf 9298167931624653324364) (lf 53332555735073) (lf 53332555735073)) (node (lf 1139544861982818492) (lf 84671790792716) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 8338730055520019054755) (lf 1117005965339246597) (lf 8560145035292481929272) (lf 8338730055520019054755)) (node (lf 51132458639373) (lf 1008901980485484590) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528037642343) (lf 9371972927815693402198) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424565) (lf 8117315068041846112270) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 8117360104038119899150) (lf 90119)) (node (lf 10773348921001831055364) (lf 117653516222471) (lf 120958627840056) (lf 10773348921001831055364)) (node (lf 100344827939109294114897932) (lf 1008901980485500974) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500738601) (lf 9298276023513268551766) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1646745) (lf 3178857) (lf 8117414150532183326740) (lf 1646745)) (node (lf 7010555477762724118670) (lf 918829992099020846) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353681) (lf 1117005965339246644) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584210991) (lf 1022435872601735188) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 131951999451141) (lf 101165404979226) (lf 1204243)) (node (lf 94905178124557991190806554) (lf 1008923974879150166) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103972048106303450790821912) (lf 1144037459110920246) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7852564565) (lf 1022421581366280248) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550660251) (lf 112159112134708) (lf 103365099356196) (lf 12550660251)) (node (lf 55531042086981) (lf 117660227125306) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401054597152) (lf 9371972922318135263308) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1720444884832075838) (lf 7010483400919983849484) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1335435) (lf 3195205) (lf 120955809267726) (lf 1335435)) (node (lf 1384489) (lf 1008923970718318599) (lf 120958896275516) (lf 1384489)) (node (lf 8707854109071898132620) (lf 1035923578652622894) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835899561) (lf 9298276031209849946212) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476885643) (lf 3473779) (lf 7969930269934786052116) (lf 11476885643)) (node (lf 1466419) (lf 123155906297908) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 1080987063388209204) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040714415) (lf 15234940950) (lf 16040714415) (lf 16040714415))) (node (node (lf 5704425491) (lf 13690830853) (lf 7010501426313609642016) (lf 5704425491)) (node (lf 68723570860085) (lf 1080990365010231398) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810587) (lf 8265069188806141919290) (lf 1810587) (lf 1810587)) (node (lf 7986798647) (lf 15235317828) (lf 7986798647) (lf 7986798647))) (node (node (lf 6241394709) (lf 139646903238708) (lf 96768163708966) (lf 6241394709)) (node (lf 127008023060679) (lf 139651667968076) (lf 127008023060679) (lf 127008023060679)) (node (lf 811043) (lf 8855401038958056620110) (lf 811043) (lf 811043)) (node (lf 3293449) (lf 8117396131735627300876) (lf 3293449) (lf 3293449)))) (node (node (node (lf 188423) (lf 3342673) (lf 8559982885914686996500) (lf 188423)) (node (lf 12416524453) (lf 1080989262411497479) (lf 120959030493246) (lf 12416524453)) (node (lf 14027448463) (lf 9371981913024715604014) (lf 14027448463) (lf 14027448463)) (node (lf 811051) (lf 1022421578413490188) (lf 811051) (lf 811051))) (node (node (lf 96216999387275) (lf 3441021) (lf 91269531746326) (lf 96216999387275)) (node (lf 93091568025198314593337380) (lf 918836589168787514) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106587207) (lf 963872580610506806) (lf 48934106587207) (lf 48934106587207)) (node (lf 1085498367919587504) (lf 1022421579755667488) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 963853893275631750) (lf 15301910628) (lf 7231979448788838760480) (lf 963853893275631750)) (node (lf 17114325151) (lf 123156980039726) (lf 17114325151) (lf 17114325151)) (node (lf 16980386013) (lf 8855446063959214129210) (lf 16980386013) (lf 16980386013)) (node (lf 136905775456441) (lf 15235514460) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 105014166282383) (lf 126452763508790) (lf 107763280150566) (lf 105014166282383)) (node (lf 7047028805) (lf 125358687682646) (lf 7047028805) (lf 7047028805)) (node (lf 9003074085041039229092) (lf 1117010363385823316) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293463) (lf 118756651761676) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598033) (lf 3318163) (lf 7010510426915794632724) (lf 598033)) (node (lf 1433647) (lf 1294388) (lf 127558113624156) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 1008908577555300404) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389533805) (lf 1022431474152505358) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288473613) (lf 136348368306183) (lf 6493974574551758274586) (lf 3288473613)) (node (lf 66524279136309) (lf 963883580558852174) (lf 66524279136309) (lf 66524279136309)) (node (lf 16577650887) (lf 117653516222518) (lf 16577650887) (lf 16577650887)) (node (lf 2007219) (lf 1022418281623388198) (lf 2007219) (lf 2007219))) (node (node (lf 12416393367) (lf 918829990421299246) (lf 7010510435711887654948) (lf 12416393367)) (node (lf 104466222612656) (lf 16912449588) (lf 104466222612656) (lf 104466222612656)) (node (lf 2089167) (lf 1035940071327039564) (lf 2089167) (lf 2089167)) (node (lf 14020088513050675347548) (lf 8117234002149041668108) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15100813465) (lf 112155823800325) (lf 114361021104176) (lf 15100813465)) (node (lf 13758980291) (lf 139653278580836) (lf 13758980291) (lf 13758980291)) (node (lf 135805189808295) (lf 1117024657037197396) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162411) (lf 6125039686479826386958) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286739) (lf 3309881) (lf 8560117990604973473806) (lf 286739)) (node (lf 125355399856260) (lf 123154362794068) (lf 7969849227131725791292) (lf 125355399856260)) (node (lf 121510062301381) (lf 8264979110216524578862) (lf 121510062301381) (lf 121510062301381)) (node (lf 108807751488355205353373736) (lf 9298185957018279116896) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1006739467) (lf 3342697) (lf 7305766418486741418004) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 1008901984646594606) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855446076609906966672) (lf 131948912214068) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523735119) (lf 9932922900) (lf 8523735119) (lf 8523735119))) (node (node (lf 10134659219) (lf 138549069406332) (lf 103364428267546) (lf 10134659219)) (node (lf 103916399648939) (lf 1117010365936238678) (lf 103916399648939) (lf 103916399648939)) (node (lf 136903762043081) (lf 1117019159478976566) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114405) (lf 1044959920468590648) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214813717) (lf 5637570565) (lf 8560145024297365651492) (lf 2214813717)) (node (lf 125907840311491) (lf 131953878499386) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101304993) (lf 9372026965513663807564) (lf 15101304993) (lf 15101304993)) (node (lf 140204243271870) (lf 87970325725196) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1597603) (lf 3211591) (lf 7010438369321756573716) (lf 1597603)) (node (lf 7046766631) (lf 1080981567373705302) (lf 7969876249829001691198) (lf 7046766631)) (node (lf 44535523106831) (lf 8265105211006091182126) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052579048063144) (lf 9298276032309361573990) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5167489035) (lf 3375481) (lf 118757188632596) (lf 5167489035)) (node (lf 3959873587) (lf 139648580960308) (lf 3959873587) (lf 3959873587)) (node (lf 64327672078421) (lf 1080989262411497524) (lf 64327672078421) (lf 64327672078421)) (node (lf 62129454063665) (lf 1022420479841370138) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83572884127876) (lf 13825064965) (lf 7969741125347505913888) (lf 83572884127876)) (node (lf 16912982202) (lf 1135039058096914544) (lf 16912982202) (lf 16912982202)) (node (lf 1810525) (lf 9371873833230728282170) (lf 1810525) (lf 1810525)) (node (lf 16712130775) (lf 1044959921408114758) (lf 16712130775) (lf 16712130775))) (node (node (lf 4093812749) (lf 112159112134710) (lf 7969822193439333613606) (lf 4093812749)) (node (lf 7896134315035445444742) (lf 125358150811726) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859747) (lf 8412724217184495861838) (lf 1859747) (lf 1859747)) (node (lf 3162383) (lf 8560136003903971360780) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1237127) (lf 3473749) (lf 6936696429023057936404) (lf 1237127)) (node (lf 15637881001) (lf 1135032459483644004) (lf 108864805060676) (lf 15637881001)) (node (lf 13893165199) (lf 112155286749236) (lf 13893165199) (lf 13893165199)) (node (lf 1941731) (lf 1022438071088152588) (lf 1941731) (lf 1941731))) (node (node (lf 113811198828687) (lf 3359103) (lf 8117414151631694954518) (lf 113811198828687)) (node (lf 34638441930803) (lf 1080966175754420282) (lf 34638441930803) (lf 34638441930803)) (node (lf 12618104419557713788998) (lf 1135009369000722486) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1085497268139327664) (lf 1022435873407041568) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1677910037) (lf 15436128358) (lf 107762877497376) (lf 1677910037)) (node (lf 1144019321196232862) (lf 139649654702126) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1843415) (lf 9371972912422530613306) (lf 1843415) (lf 1843415)) (node (lf 136905641107641) (lf 7674485122781442850828) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10671579279) (lf 138547391594550) (lf 118758396592166) (lf 10671579279)) (node (lf 13490512069) (lf 138552827412566) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 1035951066443415636) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 7010429358823966933006) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1187975) (lf 3473761) (lf 8117360107336654782484) (lf 1187975)) (node (lf 26941189316623) (lf 13825720398) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178595533) (lf 927853678659469364) (lf 132505178595533) (lf 132505178595533)) (node (lf 8389501005) (lf 1022405086275698708) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436219409) (lf 10604290100) (lf 8117288053041151606810) (lf 5436219409)) (node (lf 11511025036863824265240) (lf 1080977170870698062) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076770979996205891734) (lf 138546787287094) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859795) (lf 1022435873809694758) (lf 1859795) (lf 1859795))) (node (node (lf 14563877013) (lf 963865983540641797) (lf 8117360116132747804708) (lf 14563877013)) (node (lf 103366442483872) (lf 13825065014) (lf 103366442483872) (lf 103366442483872)) (node (lf 14430101663) (lf 1144026463994544204) (lf 14430101663) (lf 14430101663)) (node (lf 114852565098911132447113276) (lf 5903651734897633214476) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2885984291) (lf 1026932874287022156) (lf 7231970454783723536440) (lf 2885984291)) (node (lf 1663171) (lf 136355548954736) (lf 1663171) (lf 1663171)) (node (lf 9076843046387410583718) (lf 1144052852273938516) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178801) (lf 87970459942926) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 103363622961166) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 126452897726548) (lf 7969876248729490063420) (lf 88858040197222780681601030)) (node (lf 121510062301325) (lf 8855355985369596788782) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789404873) (lf 9298240000213807661152) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812062219) (lf 3375473) (lf 8560145015501272629268) (lf 1812062219)) (node (lf 11216124826914795094032) (lf 1116988375703683118) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5839167571) (lf 1026938369496236084) (lf 5839167571) (lf 5839167571)) (node (lf 17114734831) (lf 1022407285433204758) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403111059) (lf 425989) (lf 8117450182627737239578) (lf 10403111059)) (node (lf 105015911211163) (lf 1035951070201561184) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454570696) (lf 918836584202731578) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8523817079) (lf 990895278759051324) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812111373) (lf 125353251864628) (lf 8117504231320823922724) (lf 1812111373)) (node (lf 1026930679425286276) (lf 13690896460) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709890961617) (lf 1008919572671791182) (lf 123709890961617) (lf 123709890961617)) (node (lf 3416479) (lf 90169349013516) (lf 3416479) (lf 3416479)))) (node (node (node (lf 172037) (lf 3457357) (lf 6493947549655459119124) (lf 172037)) (node (lf 3825606697) (lf 1144031962157006934) (lf 7674737351848366751806) (lf 3825606697)) (node (lf 12322920481182758551566) (lf 8412724199592309817390) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9150666052578913616040) (lf 1022398488668962828) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 918813498284261508) (lf 3473785) (lf 7010456384819777716246) (lf 918813498284261508)) (node (lf 102266595197074) (lf 10603888694) (lf 102266595197074) (lf 102266595197074)) (node (lf 51132995510293) (lf 1117019159478976564) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192074449) (lf 1022438072027676698) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237015) (lf 1089620) (lf 8117360113933724549152) (lf 1237015)) (node (lf 69823216705583) (lf 1144052854421438588) (lf 69823216705583) (lf 69823216705583)) (node (lf 68725987057741) (lf 1116994970223018042) (lf 68725987057741) (lf 68725987057741)) (node (lf 2039929) (lf 1044959922079203408) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020239933460) (lf 5637586949) (lf 7231970444888118886438) (lf 10478164998020239933460)) (node (lf 8486466157489704943750) (lf 15033172052) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076773038304280612) (lf 9150611994532729618510) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293455) (lf 8117423153333391573004) (lf 3293455) (lf 3293455)))) (node (node (node (lf 204807) (lf 3408215) (lf 7969714097152671875092) (lf 204807)) (node (lf 3959775243) (lf 1117019160485757030) (lf 114362497499206) (lf 3959775243)) (node (lf 53331750412365) (lf 123151745204276) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958091) (lf 1022399588314824718) (lf 1958091) (lf 1958091))) (node (node (lf 7600842271574581174406) (lf 3473791) (lf 104463671476246) (lf 7600842271574581174406)) (node (lf 31339772698647) (lf 927853684028194892) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384979) (lf 1008918473160097846) (lf 14564384979) (lf 14564384979)) (node (lf 974899) (lf 15235022880) (lf 974899) (lf 974899))) (node (node (lf 2214797333) (lf 16643981317) (lf 7969930276531855818784) (lf 2214797333)) (node (lf 12819308721) (lf 13825065012) (lf 12819308721) (lf 12819308721)) (node (lf 15101255887) (lf 927853679062138956) (lf 15101255887) (lf 15101255887)) (node (lf 1121531563521802424) (lf 5903624713299868942348) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7010483411371519295630) (lf 102263507550266) (lf 8560118009296671146032) (lf 7010483411371519295630)) (node (lf 14027399365) (lf 131956428636256) (lf 14027399365) (lf 14027399365)) (node (lf 108202919607636519910162470) (lf 1035953265466703956) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3277089) (lf 5903633721598635327502) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1187973) (lf 3391845) (lf 7231952420594004721684) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 15302115428) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709085573265) (lf 1026932871938015284) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980484325) (lf 1022413882368851988) (lf 16980484325) (lf 16980484325))) (node (node (lf 14026940559) (lf 10603888645) (lf 7969741122048971030554) (lf 14026940559)) (node (lf 16711622825) (lf 117658348077140) (lf 16711622825) (lf 16711622825)) (node (lf 53332287348809) (lf 1080981565829988406) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007157) (lf 1022418282294476848) (lf 2007157) (lf 2007157))) (node (node (lf 7969822190145161576596) (lf 1080959577006932014) (lf 7231952429390097743908) (lf 7969822190145161576596)) (node (lf 13356277955) (lf 15301640246) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 9150548943038434689100) (lf 1843297) (lf 1843297)) (node (lf 139104597409980) (lf 7969687071156861091852) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 11476983971) (lf 1117004866834595916) (lf 7305766438277950718008) (lf 11476983971)) (node (lf 51132727140421) (lf 139654889193596) (lf 51132727140421) (lf 51132727140421)) (node (lf 66527500755045) (lf 9298167937122211463254) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309873) (lf 90169483231246) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204359) (lf 3309887) (lf 107761669537806) (lf 1204359)) (node (lf 8486285992611741450374) (lf 136348502523988) (lf 108864268189756) (lf 8486285992611741450374)) (node (lf 130306960629901) (lf 9150512897748741242926) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905372803301) (lf 9298194966416557129828) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624254603) (lf 3482023) (lf 8117450179329202356244) (lf 13624254603)) (node (lf 16174686383) (lf 102265185058868) (lf 16174686383) (lf 16174686383)) (node (lf 1761491) (lf 1135024762163740724) (lf 1761491) (lf 1761491)) (node (lf 16040911055) (lf 1022425977131155478) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 1089590) (lf 114359544709146) (lf 14161240211)) (node (lf 846779546229620890) (lf 1035953269224816740) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9150593986187843141784) (lf 8855355991966666555450) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8523800679) (lf 972881979761164350) (lf 8523800679) (lf 8523800679))) (node (node (lf 6241345549) (lf 136348368306228) (lf 127554355527716) (lf 6241345549)) (node (lf 56630687948871) (lf 126457528238156) (lf 56630687948871) (lf 56630687948871)) (node (lf 1013430876934635680) (lf 1144027563506171982) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3178761) (lf 7969786150348663422988) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1220741) (lf 3490127) (lf 7231817312605183361044) (lf 1220741)) (node (lf 11879653543) (lf 1135030260460388448) (lf 114361960628286) (lf 11879653543)) (node (lf 14027448519) (lf 9298185929530488422446) (lf 14027448519) (lf 14027448519)) (node (lf 892971) (lf 1022407284762116108) (lf 892971) (lf 892971))) (node (node (lf 9961448974183116652550) (lf 3219847) (lf 87970996813846) (lf 9961448974183116652550)) (node (lf 33538930286629) (lf 131951999451190) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974708232082422267924) (lf 1144050653250650164) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507057856689) (lf 1022408385615937568) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10256777044238889312262) (lf 15033171973) (lf 101165807632416) (lf 10256777044238889312262)) (node (lf 12819325087) (lf 112161863598126) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 8855401027962940342330) (lf 6241820749) (lf 6241820749)) (node (lf 13872496543863466164280) (lf 14496325720) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88521357615247) (lf 117656670355510) (lf 7969849215037097885734) (lf 88521357615247)) (node (lf 5973286983) (lf 16643981396) (lf 5973286983) (lf 5973286983)) (node (lf 134705812644005) (lf 9372026966613175435342) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162391) (lf 107761535320076) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204805) (lf 3178841) (lf 7231862348601457147924) (lf 204805)) (node (lf 11745452171) (lf 1135043454465704056) (lf 118761215164496) (lf 11745452171)) (node (lf 53331750395977) (lf 918836583665713204) (lf 53331750395977) (lf 53331750395977)) (node (lf 1663147) (lf 1022413881966198798) (lf 1663147) (lf 1663147))) (node (node (lf 2214731791) (lf 95666571689989) (lf 114359276273686) (lf 2214731791)) (node (lf 93696104730989123407855638) (lf 1117004868378099788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 1008919572671742006) (lf 119311441649815) (lf 119311441649815)) (node (lf 111830139851395718072385586) (lf 1022425978070679588) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972959257) (lf 17046741118) (lf 120957017227296) (lf 5972959257)) (node (lf 12685090977) (lf 15301640244) (lf 12685090977) (lf 12685090977)) (node (lf 17114603679) (lf 9371873843126332932172) (lf 17114603679) (lf 17114603679)) (node (lf 1024123) (lf 7010429357724455305228) (lf 1024123) (lf 1024123))) (node (node (lf 1297089471455625232) (lf 1026922976333217799) (lf 8117423173124600873008) (lf 1297089471455625232)) (node (lf 15638077641) (lf 126459138850916) (lf 15638077641) (lf 15638077641)) (node (lf 135805324288199) (lf 1080990361923141716) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326245) (lf 6125012664882062114830) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1253521) (lf 3359079) (lf 7010609506107596963860) (lf 1253521)) (node (lf 131403519221927) (lf 17046945918) (lf 131403519221927) (lf 131403519221927)) (node (lf 132506252353741) (lf 1144026463994478644) (lf 132506252353741) (lf 132506252353741)) (node (lf 1957999) (lf 1022421578950361108) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 123155906617440) (lf 96767358402586) (lf 11879587985)) (node (lf 34638710399003) (lf 131951999451220) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287332377) (lf 1026943867054456886) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121131061) (lf 1022435874480783408) (lf 8121131061) (lf 8121131061))) (node (node (lf 1270046982567772170) (lf 1144009971790233646) (lf 8560118002699601379364) (lf 1270046982567772170)) (node (lf 8338874188302428700867) (lf 17046683702) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 9371954907919625748556) (lf 53332287299617) (lf 53332287299617)) (node (lf 2089087) (lf 6051252709085342334988) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 1117005966212005966) (lf 104465953177656) (lf 1351717)) (node (lf 100344827939109294114947140) (lf 1080959575597154350) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454243913) (lf 8855473100950141190230) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473717) (lf 8560036925811680657422) (lf 3473717) (lf 3473717)))))))
set_option maxRecDepth 524288 in
private def p31304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x257c48c8947129e1a4419c87230e0a19ac10a91671f32419c2ec81b10edd26be9d589aea0d30cfc47448078b4221d43fc85b7058e17cc17187548bb30aa42d088c9118e227c45a8885100e17642ea82dd073a17cc2d982c320d14ed638093b38cd61da63af8768a74f16ac9d353b18e56426a9d7c5f305261b1a9d6d18721160b0c8f953ab807a010c23f842aa753065c75449c18a7627023b5c75f0ed549e61299278a74f18543969390a74b4e7410993a3852609d29d0d05b273f3e3c0cb90f088eb1a6423a86caa73b18549cdc6950d8d4b763b48783a5ba1e0a905d20b242520f644f883ca41716cc90550e9a7323e140cb90e8a733063c0d18f728f3b1e7440851c7a38e174492753978ec6094c199830090f721ec44f87fea6d717549b58300a72b19643655393a5b6205a850d08d058647d2114c2291de5426e34b878ea0d300fc02190692136174485051ab8d2e0d1c3c751638082010c8b191b10b6646aa9c8c6950bd54e3e298928ea71b1cbc2868752a7171a6c14f86c6910716a49c5483b910622d441d538b8e1e187c2e25389a46a16cc8c85387913e21ea060c04501814e1634485d28f4722b43d1806aa6bf4d7c035538390f222d4463536d83be4db42845367a6d24d9c3ab538190be1efe45e87bea6ff1454045536782e24d9a451c8c511461b7a3dcc8bf0f714df61938b88a6f72da41938b92a6f30f1428547b7852e02fc3fb88670f6d4dde084813aa6eb05a40a15373890e022a9b8c8b5100d4dbe38488a5916a229436f47fb918a1fea431c8ad10c51ebe45e87aea6db218c45687d4a6d74d1440b485b8e4a133c42d85d2908321043d5c8bf0f554da60b9936781fe022a9b2c32712314d8e080808aa6c3212425e47a580d61e94432535f8f4622b4421535d86ba1b1a3edc8ad0fb54d6e07b808aa6b305d4045535785460a8404553558d360a329a9c49f06fa0eba983c2b505664c1a988c6a526214d46398869d0f1d21c63b1833510e14cae995878e90b322d442c534f8b6646629a6c17504964d2e081808aa693208c40d534790124d1644f8884a5cb1d8c19a92e48f07233c40887610f061b5c1805343a53623029a0c8c510d54cfe1cf8f30a5cf168c973533d8e3e1a243c0533b81ea034a99cc65b0dde14b299bc39f0ba54a5694a8318a66b19cc3bb503d832a069c81e533387ca1082998c3db01154c26935831f24da0acc98452918ef21dec37392908f9722f43e5532f8f4a01aa935c65f04c2098c935480f90ce203a996c6750d894cae3768318a6531a0c3c0532782e20bea449c69b0d95192e449864a8f2f1e5c461479d8f3a23043b4532584ba0cf418e532384ba19823c3c7610f0d4c86131818b063d4c7e041808703d54c76347878690e31c8c3c2479b8f3621c297bc1170295146e34192f68a2f145c043851aa6371a443b0872306721e0a98cc7610ece4c5e3cc93158ec21c7c3448782a627168c2ec531186961e3a987c243047a171a986c5ab0b5e087a448c79d1122192a984c2b507e24c22985c0a903124c261f78030a60f0fac1f38030a60b4ba446a53038b5a16bc018530188ba48fa97fc7210f0120de44f8836a5fb061c18e52fb8a964be633d877aa5ef1c8c3c052f58d664bce46188c511314bc69388896a5df1a0c976c7610f054bae33c8660902716a438886770b8d1fa68a6909903463eea3ccd2dd119d10c62d18813102e1e5c3cc87e91102224c13b85d90862192a974c8b511054b9e1cf85d890b7221444f885aa5cb0abc18052e384a60abc18352e1892e133a96fc6550c9a4b7a3c0c7610f014b7e38885c6a5bb234446052db913e1fb296cc21d0d42088296bc2f300d620343d2c8950f49082e020823d04154b5608a81130de902d634d80bb016a19d404f825f0cc104d601f8134a2af135c26d86f4a2a745448a983bd22ad45461df83c922a14b4e01f816d01154b0e2f183d525854b460f88208841707c4105437b80a60dec1f283aea59f16a42d68394a59b19e433a8630889311241bd83aea4d3112493452cb8d3e0f9433052c380a24b0a964c23705dd0c5e0c683170a561982097c11102da04ba963c3e90cc14b16041808100de4b0e110802f0765138627384e10de94b061e8843f09214afe8b086af22b54af62d587310de94aee088812ea5730c340c652b7807a02d23ecc8bf0fb14ace02892b2a56b08f402881f104414ace110801901154ac6028823f0445001e0068007000201ac1d0879f105b22f441652af8e564aaa956c47b01154aae35283450f1d4aa633b87110eed4a9e17b82f901154a961ef808aa5474a8c3b788c10f3a204445083010c8e1b7a951c63b0c7e1b7c18088a5116a2052950c10f02654a7e03f8518830b125c27984ce8307060c0c28030a53b0fbc1d8529b91a2204294cc761055e1c8c183927d0f05123e940858089131224041848e8807115c1f18402a52f194c94ac6e70eed4a4e22b8584a523194c18c528f89e61602946c5a90b894a2e3e188ad0f654a261f4852ca50f19ec1f4877d250b1b94296528387b21d4a940d27110d149fe1c78030a4fb234c93dc8c5102549e61558300a4ef115c2c05275855e0c12939c377079e1c3c1cb527191a2233a937c79b11b149b629686f3063d49ae29684a3094a00c2934c37b076d18be1f1839f086518b631680890c5d) (ReplayFast.packedGroup 6 0x16d49e6c4b910a221f29e5c537279319bc3b353c78cf615243ba53c58e664aaa317c4570c5d4f0e19692a8a78303dc06b53998cf61dda9c2c10103d54dde3cd8580a68314cc94753378e1a1d52971c24d0c614b4637e84fd0e794ae63d087f705314a8e2f985b4a5330e1c2da52798cd61dba93ac4f90e7949be1228208a22f093431a508f81ea035a468c377076523163c88794900f13d439e479d8e12201a218c79d08610c5e0e883168f6f03843db48bf8ebe4a8a45ec04d24dd216e2d1885a816b00f405a48b580824b422e2c5a90b8922ce3929336915b0cd494c462f8d1618ba0a0c141268122ae0d39116915306949cc48a78ec649e2450c04726ed227e2d19384913b1cbc847489586664b8a445c09b2571175e2d185d68b6b16842da45d38b46174a103c039040d081601c8204871700ec1c5438980760e221c6c03b071902ce01a80b2827b011c09e413b808e04ea09fc047027d04e60238138825b00dc09640bf808a02fa061c0450185031602280c48433012410c42178092085a444c76324e90e8e02583a2874b012c1d243a180960e823c2c7610f0917562d185d4909723144254877918a21da3d3c8d10f4d21fe468887e90ab234442a4829912a20a23f2c8950fc921ce44a888a8feb22543fa47b5912a1ed2422c895108920c644a8830904722b444447e3915a1f8a3e1c8ad0f85200e411880290bb21cc42e485190e6214241cc87310711f4643987d08c97227c325488f913e227243cc8b511651ff645a87fc909b22d4426482b916a21e2410c82110552236410888e908f20844234833904220ca433c8671119207e433881e8fef219c3fb47dd90ce1f723c9c8bf0f25209e45f88268f9b22fc3e64259917a09623c8c8bd0f211f8645e87e08dbf22ac36f47e791521b7a3d4c8a70dbd1e9e45086de84b31f9c12c406b8f5201aa3d0c7a700d51e7e3d0806a8f2b1e7c03540138f2a004a3c9c7930025206e40d8823277f236c976531d8ec24c72180c76306010c1e3b1830686071d8c18143058ec60c123b3c75f0ecd1dbe3af876e8edb1d7c3b645b78b4216da2dcc5a10b7110e60298438a76f01349db52dd8b5a4b729bac04f26e94cee026933aa72316ac9c848858cea22129d5c67527554d4e0299352a5b3014496c53bd81f64ada987c5a9261d4bde02792f6a5ff1a3c97f526980a649a2224c053089104be01f812ea587090c96152bb807e4aea9ddc09b256d0876028821c843f014410f422180a20882112c05104490ece02983b2876f014c1db43b180a60ec21d7c053075d0ed602983b48447014411152878a924a1a05cc03d017107f62d781fc86ff16b41bf4133807e04ca06ac04d01a9036602680d88be316ac2f852a1807e4a820a2c04f0289051e02781468297013c0a54149809e052206bc04d01ad034602680d081a7013406940b7807a02da05dc03d017504c601f81308287013c0a145c78b52171a2e5c5a90b9517be2d585ee8bdb16ac2f645eb8b5617aa2f4c5ab0bd10826020820884230104108420d80820832107c041041d0e5602183948727010c1c9439980860e621cbc043072d0e6e021839a8b9316a42e445cd8b52173221ec04d087941a60209068910719c4441530d80a24c32967c043259d49ce0219272a53b0fb433047918f22004a937c0d10146029605286608f131bd40908788907f4514910857f24491e2632e865b01564c0a21bc7610d1e10dc3c4926f107d10f607b843d276d10e621c929ca7731b8c3748752a76f029406953b3809a014414553af8e1e187c3a9537fa03a09bc8e251c7a38e49522e2c70f250617129b5d0ff03223e823aed07d031e441a3adc75b0dc21d727dbcfb7212a068c8a453418942423a96ec3d307b20dfa96bc51326fd445e0c781a31ef1423e28884eea0d301cc010820c9f0f3e1c82881b122913ef628985270b3d270e7e79091085e423a4e0c1c10b3d26ae29f8387213e445c0cb8fbc910b1a6423786ca90231a6423c86ca88e71a6431484730d8901b603e807b00ee01e44ae806d2716185440889c3110925960e481ea918714bc296488580fa01ec03b807900da4e2c30a8811255e257448c894f124a257c382891f066a4c5c02188832766251a408c29f0d36097419e92b305111e7648f8913066624922ecc5a30d1a1c9c8344431929e247c48989250b461a34393821504a64daa036c95d0bb2010c44189c300da4ec42188963132e26144d3866b0e02094c3ce443180da25742ec89c308611e7619b89c088634ec421889130bb21e74199833913c510c621889648b1316243f6d341118510c69d885d90f3a26ac19b89d080db25742ec89c30ebe010c441806d003201ec1988811043a4e9c4428963132e26144cd85a10cd6094c1578301042a1c9c34688170862227c3f6898a910b25742ec89c325ad1fb63f688850d3209d49d785d4a5af0cc43cec5d90f3941a610a85d493874d9449249c18d221d7c96e49af82b24b5a408c5d910211e76382875f0086220c4898925128e49e4335879c919f234446793149023260c198875f0086220c38289ab1386259493c866b10222344460876f0a8614bc4d789c08bb301b403d8019043a4e9c021888320d24ec448f85d9007e0104489895f1232253c19c821522ce0b1483345d980da01ec00c821d0ebe00fc01e80411226)) (q (ReplayFast.packedGroup 6 0x22c315875aaaeb1c8c9765573848e0842ab8c6950c2a1b12ab7c6972aad55b6a1787808d9f4d5c366c6cf0c9a1b32ab5c67508fe1b12459c5a3116555a63869334aacf1bcc291852924d60c82ab2c76728061cf2ab1c2a90e521e9aab0c02b0439557e38693c6aabb0f8c219555b8c061cf2aacc18706354b2e2d592caaaaf0d043c7540d8e7a50342e955558ff622c2aa9d2ed0c8a0c02aa8c7fd10f2229416484a90e81553e30886950d8955362da83ff2a9720e443e528387360f6c941554984920842aa3c3db0735551615487a6aa870b8c2788756aa830e7c42d553f8d0619a423086b0aa7b1a0c97892ecaa770fa49908429084203f495b55398c0616d2a9bd27125d954d62fa85b4aa671c141938768aa634a043c0552f82de1462a96c49f0de954ae19a8c04a5e34bc435855298a661c0c3b354158c3a50542f855278c5601b404555258e961d1437a5523a5aa5452102c2c3040954860a3951f8236046437a551d813203c495b551b821204b2215c64d0cae1092211c42b0ca2108aa8cc41f081a1982a8bc2b304c20c7aa8ac16b026116ee0b3824105f510462dd84110729544e2a4832e8d6f0f7c24986bd0d6e1982a88c6710c651f2641987c8aa1f12d41b98388aa1b040c249451f80fe147aa85c4170925542607e8490aa0f04e400782168f63025c3d894d4aa0b0f541da55038c9a195c2135501aa0213f427c8bb4aa032efc2798bcca9ff05cc28f54fd81120204248438b8bea0e2aa7dc7510c6953e608b9374a5eb199c97a54f787821e8aa7ac40908321982a79c2330072011c0a9932ea9e3093c1f087510c6d53be08e86f48b7f092401592d50b7e0832a76c23d043953ae3a882fa8f631ec405954e9887e13a41d754e7813602da3d8c7ab0f61030e04780c2a9cb026407880d28da71b4c36d94e3a5da49f418054e1848a083297ad2f50ecd537e38185330ed54cc6021933080234cbc03587c5106604f400883a0a9bb18e497654db8f4e22baa6cc2af117d535e9c185b4a267038406f9132a9ab025c06054d381da038c7f454d1806e00ec01c905ea99f0f2479b4f2b9e563bbc2e88f3c90cf1e84433860ea99b500c3b5542b8e0a50aa468c3cf11a1532e43c88d4a9934a34a0488d0a98f010c01e8424a98b1e1ca61d2810b0953060b78134a97f05cc28c808303d552f63cc876ca9770ad418f54b989e604aca5bc497097952d607c80baa96703cc06b54b18d3e1982a57c0f1017552b634892eca9571ff416454a98ca60c7aa53c2a9294b04ac1644d7588ae35d2a51c235265d4c461a5825d26221bb419054a18df21daaa4fc31b063a1bb432c878ea91319b4a44549d84ba0c82a4dc12b098152669979498a8a30d2ca28549990ca141a701d4971b8a13f4701549789f213cc6f34841908202caa4ac66f0ed9524e08b81449a3f34ac22b8d1ea9231c5ca40548f80fe04c2647c70b291e323a1d6c69f0e6a0eb42f4548f8e0e32baa46c2a91149514e381876aa6570d04196945326561ddaa45c66f174152261c385b8a90f31ec22b8c84a90b0b8c16f548386221bd2a40c7670f321e12a3fc84b11a551f639a86f4a61f1c3c987547b9096215aa3cc0990061504e3829412a8ef0aa4382946ca8eb13d42685463855e518aa39c4f5097137fe39387291bfd51c60b18142a8df1c9c10a85d9268f4d1c16e546d8b461c9c452546b84c60c72a34c32b0e0a1daa97bc14b25ee046418d54678f4e2302a32c089010a14829e5c6f92795518e1548c68a8c30abc181545f82d20522a2ec0f908493546a2e8cbb064a3542a2ec32b065231a2a2dc8030dbd51661208222a8af020404281eaa8ab17cc2e3532b8c9a194c99554538dc21b9c3c7865906315146352825d26552fc65b1832b17e1513e0b881eb01020beaa26c07f0925512e0b28142a89319e41cb544785c61d02a22c72109e61e14a21d2810b0551063f685828577213443c88a5097a0aec3a0535fa6be11a2a1fc8d3287b1e5c3b3543b8cd61c043b35439813a4ada987c72d261d50de37a837907254fc619e93f0a86b21ac434879724e21d9c31c8780a8670e7426754318be60e742f454298a461bd2987c6130bdf17a42f7864d0d424c3ca14821ca85f1e643b4542d83ea0822a15c12b065613043b78851119550a60f885c6a84f145c92f542586ee0eba29bc5372796115ca11d3771195508633684f30e0e125c298838709720ffc41b884e8a97152c9eb541f8d3a1cc41e983e10bd1507634e87310be217a41218636818f097c063828ca8370d149a85419a2b645542178feea82f090c10e541583f20872a09c32b0edd50461c4882100d5503e33b87110ee9503643f88aea81745748aa84cb217d171631285c4a81319e41c8928ca7bb19dc9ee540781420342a02c70d266e0f843ab54038f2e22c2a00c11702ce050a9ffc02d07614ff60f492a6a7f7093c31853f98df617dc39f53f7849e18d29fac28d051e096c11053f382da04c29f8c25d06314fbe15b93ed804e06329f5d2d502614fa68b0915d0e7644fa3fbc7a10fee0a5a9f3c5f7253319b494c53e5a1ae132c92253e3870e494a9f0c13d27bf1efc3ca53dd8e224a329edc7110cee4f662a38774a7af19ec3ba53d58142034a44fc72511ae227c46a53d3853a0a6c045489fa68a216444f84cf0be64f46278875aa79f) (ReplayFast.packedGroup 6 0x3e405b55f7885e11a2afac0f9256d57ce1bb83cf072557c6127808aabdf054c11d813905e657b640787c6abd7023c06e80c0abd3187c33886c6abcf0f4c1d754f7809653daaf2c017003e022aaf1c015003a022aa7cc1cd29f1578603f80830a41577e350828ea6eb547c9ba55dd87ba0404245443b8b2a10ec41455db9146220498955d980960dcca0855d7849e18caaeac09d013e1982ae9c5c1072922d613980be847b08f445a55d1885e0302ae7c3730ba20e8a420c03d01f2022a234c3c301c60fe4047884108d120be1dd837307420e24413882eab9b1be43b455cb86f20e6213dc27b05021982a49c1cd29251e862c781ea89c71e8440782ee8237138c08d81448897112c9db55c9876a0edc041802901a9571e0b78130ab8b113c1d7529f81064a7aae1c24f048e171aae0c44f27a90016418932f000a0e82473c0eb11cd56fe248848b2b7b19d421455bb814609ec06a52a582064a92adcc27d043e009c06a55b787ae103c1c94f55812e02fa454c8a91eaa064c7ae4e459c8a06a40c98e3aab6b132c7524f059d6a15fc7594edb9ce23b6c78282c51cf156ce06f8e66ab5b39bc0ad8ece9baf17f46eb4ee1829e042409c4d8b8bea362a658c5a90b5632b465885fd195d08a6ad682291dc156c60af81571d0d3abe078809901a1391675781911c893b762d485af29c139ee0b78520997303bc0708e66996f32e465b4e719dba39ec15f8e709dbb0b041618edcab5f105c05b55ad846a08bc76c55abab5606940c98e6cab5739ec0c78eaeab5303940768e4aab4f106c1cc55a5803a01bc05b55a381320352780d5a31e0208ac77955a3847208bc7724a4d87a62932ad0ce870afe3a0aacfcecd031e3acaacec6c327f5566e0b581349bb7376c2fa8de0ab3335ac6b385f71ac9565e09d93810a0956560888132997317d465c559381ba4cbaac8c7af017d562e2d485af0f49562694d87f8aa170f249b654e9804a02da3dbc04904de1eda764c5b31d914f3e0a8813aa6db03ac95c52c58dd21bbc2d585ad09de10fc1d852739e923d0439d8f12a02309241064ff78cda0e1c9e74f099e4e12d47a04e8b8b5216b41cb4a4d8b5616b426c83b294773d0479c857f1dad28d620783d7072928a616b8e948bcb00fc2f24a279dc23a341618f0e943b05b409a4a118b5216ac03a80730c6128365068e4f03463a2a506c1a7035638da503cedb0b663c222f3cf43032a179a4d0c2210511266607e950a91cf1e8c526482981fa122a3d2c24704190ab67618ebd058639ba092c125055a0b222f3ceb91e86069c0d58e8d1ca21796088809b2605170e2d485ab0b77021c04286308abb0f7c36184ed82061242272c7110ef9137e341871725d9015602380551fb9058e3d2850480b71934329828c80b30ddc1cb405580964084274805480af20a4432405580aa0124800804b20424b0c8148057204a016c0438089079e05240a3901f0056045c08782211fca3f5402c84b5143a281c27c8a0d03ca063c7f7405b80ae4094025902100924004961902900b6051c0a5816302ce3f54808875b0e76287451a84b509e6407c51d855d2849016e02a804b204200b4015810f07663f5402c8055009240042dd90110e7628744d084b50586407c7fb85c3072d01660259021009240042f286e124e61c3cac4901f1fee12d42d98a1080af012c810804920024b0c814805502d20f4c0a3851d021e49cc3a7870f1faa407c808820b1fee0b0c2d9899880ab0124800804b204239ac02a816909be0f4c0a3802d2a3e179c1d940558096408427480492002015c12082430eb6404481290290e76287402a8fef02ca052451a81e509e6289a02bce6b00964084024900100aa3fbc0b280592022015c0a3802b2a3e179c11040578092400402590211cd6015c0fc82212b1616ea02cc0551fde0594024900100964084735805900b613b4a8f81e30285016e0a392c50bce547a02cc0551fde05940249001009640847358059044200ac0fc8057028d016681280492002012c810804f1cd6178c2f3958b2052547c39d814711ce0e9c045405789ca13b437a405583b20124800804b204239ac02c84e509da1bd4a8f81f900aa08841128085047e09040a1834306d901560259021098a4094a7480492002178cac5902900aa1cec2dd901080ab015402b805b26d9016681280492002012c8108a290b9e178c2f3958b00b240a2526c7d503bd0166735951f29d20124800804b2042015402b805b00b216ec808873b143a051c04381631faa077c25a87d5203e208c1bb860d0b620e5a514d02500924004025902111a2407cac892b525863fdc2e590290b66284451484f514995646961959102ce1d6aac8c147258600ac3ad958f84820882513d025009240040259021144e283427a8a3b2b16234480f84b51faa56360878163028d562e2f185e70ea553a602490010096408473585770afe408c1e8843f29d213a422483b5005a00bc2f185e5028e021403f821d2582122c33a86c704f255eaac4c20d041609242f555878566098418c54178be2505c2f455858b9a09249465583828615940a3546b831651aaac0c16f257554e637d9538aaaf1cacaab557f8202040c1b5545d82025172abec675090603e4213553189fa1c5ca988582a80f03cca03557b8d821aec33055798d9a0d8c3ad5577a54e))) (q (q (ReplayFast.packedGroup 6 0xe4ab4bc029005a0632a3ac71b28e95a5623d8396ad270f9421352c78cea4b1aa46c71d29195a4639a9390ad1f168cb474e3387c61012717d0871f5a068c8a14e2b835e06c48a14e239c66388c2fb8e2a883b180c717440b88161074330568f842a590ab46c88f0d695a2e0959086ad13575405b56878f4e21d289bc0fb017541be3268657084140de1ec83969f6f41bc81b81a71f6d41fe095907ea20b59d4b3b8392a1cf00b4099504babaa4ef27dbd0370336439a7c3cfb71f0e069c0d58f5ea06f40dc0ca904aa1fb1c6c27a8740a0df44dc837818f21f941ee446860c9f4f41ec88281971f4d0eae02983ab00615a16120821ead07022428e568181fa4eeab3fc87f112d59f614482870d4e4f52710c5fd1c4159ee37983110a590fc62d4866107da0fa41f883ef2cf60e4c11e85ccacf70a2499d8290a5bf08f42f085c6a22f1c4433b9677222e49bc96f56798c6a171aac2d5850c6a4a32616c23d185a4b7ab3bd67501120f6c10485c690bb1ca42d1839f2bb61f9c16d885d09a959d62e6958504110d2612e8349064159ce04d80b89013094c157821505ba09d496d8808ace319ac38085b6acdf16ac50b9302a55b1204956566d8ce6426c3708776acd719cc5de56698e561e3a9a3c215268e599e2fb85d8a74b4e949d356658e12180cb2d56638c9a1b843c756618c060ce4b2d94cb09bd50bea1792eca6e712149b9565f8bea1762b2ec1e506860daa6ebc6031bad596e173871d0e7d576e2d195daaa4f18a4a93543f8cce50fab28c6672ca1000e1df8002ac0b0f14b0255d987765762002c04b00095056376941490371c8c40d565380fe4aea02bc3bf00ad28f638b8a3c8f6303743d85471821e51c2a64c67929911b4e32086d2ac331a74b2955758d0655d29b1c04f26c539f620b8e7cac13038cb0c55d181c65742ae7c3c72b9d30b6121960888770fbc6164409881210ea3d0c1c10f4156e607a95b8aa1f0efca87420584660812a7dc24f29f54fe638c93f8acb30f6428e563d87aa58f2208c3df082111061ea8440a9d7093ca7555d387b6574ab01c2432c0557762ce95dcaa731994a9c55c1839e5702459c68b1165553e338954e81870374061513381c644caa69c0ef29a5522e333948a82831cbc0a048a1829e228244ac7631129564607082972b221fbab2bc16b25750156022805480b30f3c02c55a381e2568ab2ac3d91d1550961e7942488730f4421c481b866a206c97256538e62505aa1fd43f2ae95946a179574ac9f57cc2f4564d8a921deab25c6390c7e538ab24c1872649591e20b86caac8b0f84290535984964d6202bc15506e6132c1c680570a0d590e451880505b9590607e80ba80230f4421f83b48007012c2658011000a000c3e2813cac7f011c0aa87a2ab771c3c2e340a581ea0354add80a4ac7b178c1d8563b81ee111cb1cc1cf27a958de0b087a2ac6b581c098563381f64eeaa0ec0fd082e539a952d41d0c591fd601183968faf1fd43eb40a9849a4a92053c0a9014e1982b18c103049a1b0c152562f8202124a220c5db08820ec2a76c1f129d958b6223962b81ee122ab13c69907ca589633a8660a6c705949b15605ac0a0e22b10c733213509ee13d88bd81ea22f2b05c3e307fd4bce97986b4abbf1c342a555358dca1bac3ab552387a20ec228fd4d5021a582a147c0830a3d0a1e1478659050d4d4e2d186811121139633b84e49927072c649935315f1524e46d8786a6ab14b424f8574a6a7324c0e593318a822c6a73ec41901364ce4aea4def8c2a1d6a6f4d449084d324e29a8c929bc71994a9a4ddda6524a042c34d9d81e64f5208dc11b292614b2649c53b192535b614f93549a7305ac09892bb022a14b2649c1cb160530b6014802d094628fe0c6852c872303e49dd41cb8722072c0f28541176d28f637c956c895f150c2a08d62839707940f0852f147a374c51f853f1afa0fa40e585652c4637dc37284950dd61bbca9181c10ad615a4ab38e1b1b66352434784af09e21464b1083d307c2193433a86790bd2385c70796251c2512be3908d050ec20abc19a92ed11aa30b473e9093095e2292616c19b09624442456c25311590e4629785390a7614d41c88d6c94474adc211439187d2588c37584950aca37240e58a23144207940f081e3039215ac2b495671bde367469c87210d1e589c1c8808b26a637742f9824d048633bc6498335064a4bb446b88d3268a49ec45988a71bc6577c6164ddd8e421bac24a81d92c5237ac27c92ff11aa236442c879b099e161c1cf845d1bc637a434a85e887231c843b08495144607840f180892c5637a433a847d08420e449988ddd2c5216846f586fb25fe235445282af19dd58ae347872103b24ca422e88d711b24d143cd858709f237acb1485f30c3622cc6f156298dd61b943a956279b9213c428c962107a60f8432686750cf217a46f48ddd1bc658961cf85f510b5588e0e0852cac4314641ee83d9084153be99788650a11047e08f94eeac3f0f1c997561d80760f0c997561b87a6022ab0cc0972ba1585e397929eac2b07140f55613889e0724a7255af81fa56bab08c1730a41583e09e960d8f920e92b05d28b027158262ee821f0d3618d2b03c025256d581602b8504a9d705d4a7556038bc60882b00c3db072d57fe1ea83b2abfb106c05b55fb82ea1d441f0851cabf3) (ReplayFast.packedGroup 6 0x18e45c48cdf287e15ac55d543f99be50fcb5d856b16355aee2b596f891135aec44456f9960e125cb7c88c728eb216443c90fd05aa51d2b7cc6fd286134169a885670ad62c5c5838ae9092e1a2c42e4cdfa87e1bf4b7c8d0519e6341c55d9431118249c497f856919bd5be619a8bdcad6b19c4308938aa87f158ca1f45d59192231c9a288790ba950fea1f8565157550fe19a863ea65b11bc996543da7921e6497f53198aca2b322ead6b505a6175231cc6390ac65be231ccb890c725d24bbb87370a2e1bf4922931909ea50f46fc8df5262f1504a1f463997121bf4ba18d051a0e1504194876b262e230431c927109be340aba1cb892eea0abc38e86fd065250c446092712536554c31f5319ae860abc38e86fd0a820ca445f964b263237ca98bcd051a0e340498b9430ae8b0ca4ba29430aeeb159458d57439bf21504a40c329117d50f6157871d0c721504bba46398dfa18e468394310e2e230493892ed0d1e158466f46398dfa1c7431c863f8aca2c7231cc2af29025c8c31f86390ece230419497428c7f4bb4bbe88d30c7e50f2a40c6950b564b1c12885412efa18e4a40577d8652206a268c28704864fd2168c4f5092e1c7497f88d510b221e4bb882d109a15d36338974cadf31cdc28b96f924895d2639b9748a87f1a0ca1f57498a2e5d22bbcc0e125715dc637e9770aeeb1cdc28b86fd178a5dd4bbc577b84a62242bbccbdd178a125ca6e5749ae9233cabbbc7371bee145cba4577589ea3c7abb9d59502660ad418d42d185a243f2bb8c49709ea3c7c45253e78dfa4f9a93ed27d060d5dbe1218222aedb08542ea54dd8ebe228c45288d3118e5372bb5d47300615da638b9328aecf319c9958caaadcb1bf424b96e4aecb16ac3168f48adb7125cb6d55f9813657e2bb1c2ab05995b66171836c915f1e9c42488af2db15d8646a8780aebf21ec166575d89ea421205ac29f0d364e2c3659601090602d421440598d3211bcb6980590841224e14f8892aeb7566c1b657598e364d82b63c4f5092e1bf442688792d8e12fababc18f215d538e19b869104a6538ab63d6c7100d5d56053818ca6c31bf424b84f50f4e4d822dbcb5d0573180c33287170dfa235c46a9539270e21e42db82b90e7d54e630185a10e2e1d8437e88d711aa4e1c43c953911495d4e339877aaea32134b5d574f8d1e4bb2ba6c6110d8d224634983e311215abe25e96af05915d2e2a09468a8631504a1854dda9ba1d9aba4c4f524895d1e1c7837eae8b2304ba1d2712536554aba0c76b2d4f0cac5ae568b8b465a9a989c6892625133e2a086fd1632199c3b388c7099e3254195968aae7f1bf46528df302565a6a706c6031c1950c6194876a899f1c6c27a849710b221e42679431100d54ce15594672a655cf637e90fd2d6a37cab3cc2092cee59e2adcc23f2b715cee07980d2ae5f5cbc63a5739a1665cde0958aa6ae6b14f49e45733a44a48a439d91f2ae63551c1cd83d70d91171e38885c6ae5f329c22c8c82ae5b02e4b39809f0a595cae2b18d06ae53590489b86caae4f1ccc37a57258ce61dd2b91c4af0a7e35f2b90c2650cc15c7eaa888c6ac9f1a54308964f25195c76aa3839b07ae1b12b8dd0b324ca12d49295719914a0abcb7d5717830e0d22b8ac67f0d061a2433085ab17d11b7e3b086deab7f1d8c93d95be84b74ce412d852cad770654b5d56d388de5b4cb494c1b8d22306ab89d53711815c4640a97108dbf1b4c36f88a526925c4646a95528da7191c369570f825642ca066c0cd01555c363418a3c98371a3c60d570b8d364c8ab84d225243612d48455707811e037405957058d4a4c8a981c18b03124c0ab81c7110b995c069038a1d21655bfe8af90b303463f22b7ecca9291a3412b7dcc67291a3322b7cc4f517895a3e157968eadef11f41cb56f586261982adfc6db1145096e25184a504b61982a63c07d008600f403b95bf298d5a4e33a846f2d255bce3989390ade311bc1f28424addf0f5c1cd56ed8ece50ec3378d7aa8ab07fc3889454add706bc7b756e98756505aaa2c8af0e3a5512b73c69d0bd15b9638d94db100d4f361ec839a916f14c427e86fd2d4a180c9e693870daa22dc39e56e3808601042e653cd8dfa0e1c9e696a4ad37125cb4d56e187d2109ab6fc73d095a16d2b6ec21327215b6e27a96d9900e5b5eb6384b8adab200c46656d3aa3a114ab68d5d501715b3eaf9928cad2b109cb4a8428917f0abc38188bead9b0f34a7747dd8e061d7c24b87dc8db7191c36d8300917f125c45f56cb8e1e59d2b64c12b134d5b1e2f9838125195b165f385f517d95b0e39685e8ad831b9c3768758ad7f19e4add56bd87c6192a45fc729117d54e639e84a72a715aee0c784bcad73014402985f08fcb085c3f287c4a9b31c74a6c55518e3a0aa4aa845d58d0217f438c85d4ad6f00dc01d84c0ad6b17f438c873ead671fe42d187250f4d59feb3f86b28fbb168c3ee54e980fe53a2b58d2d502655abe428880084b7097c12d8030ad5b4d1445956ab89721f9e42887e6ad53168c345864aad4f1a2c4485473805e0e3cb3a48078dfa201a87ec6fd21f94a7624b94728d4f1a9c94e56a5870e54e2403c71b100d5a8e04380850c6d5a862aa843aad3f199430186b0903f207c3e347dd8e4a2292009c7dd00255a7634e87310bd55a6e27a84bcaaa31bf4aa8569987b2)) (q (ReplayFast.packedGroup 6 0x5b8cb3c947300e600c242ec25d0b5219c414f869b19e64e2cb8586a72e9a0a343658621087a201424542b99e3e504a02cccab0ec20ae402c97230a9a30dc19c924680b332ac15c87610e3a02d437e83e900b229d40c3856510ba14bc6d0852d067233fc24a8f2125be523446a40599b620c8c65582b900b215949354db187d232ac15c8db114e9385e09590989c1f0ce45474db1816a061c2b2831b10ba1bcc46142b985725c8c2a68f452e461bf45ed8b5d2dda4d1c46342b9816a49fc38e86fd07d233cc53a97172cf615a42978db10f02234c3cb97411c1e32a415c8e169b631a0c3478db0a5bf32a498b8ca6a4ff02d493ed325030e29d26d9c17103d533ce14f927c85a31d8439b85170e3a1bf42b48cf311a61e5cba08c3b1bee36cc19c82d08bdb19c434a861124fe1b8496f96e328e617b40298030a4ff5ae42f594ed043a172403d927ea4d71c7437e9319151e33fc46a88d30f2e5d0493553198e3a1bf46d08cff11aa1504935cca905ce0aa498c4cab8dfa386c655854105ce0aa4a34812b06563c7ea5588c69c272a3c67f88d30f2e5d0458d438f8a5e54ec1c789430061016638e80b510ba14bcb918da127ce19d41f48cff2cf6235c02c93bf268a531c0c38e13064214b434a926b0dd65ae242ec7610e3a1bf461b833919fe217446a88d30f2e3c7c6fb84972df94f9e1f480b50a5e4efc0c3831b0de614b29dfc3e90cea01642ba527d8cea0fa493e53478ebe0b9c1959550a4fb097434d93b305125c2c2d785ab0de20884190807b2605490e39a96dc9e3f51a4a1d8ca2986f30ec61b8bfd1e3e1684173832b2e3d3c7e61d943b186d384e6d085411c1e599c7094da18a8230ea61ccc2f1872125c2d188ae99ff0ce4a564cf398361e02457c4f50dfa22ba2f7d28d2be617ba62bc5a328b502d605a8bdd0c7315ac53a425bad0e5a9205ac0b50c72096c68186831b4233fc62b812b157619dc38887170aca5d84b638cf29be7127ca3e4da184b602d468197690572315a12dc25b1ae32d74682c3250da70b9c19a82af0e2e1d8cb8886d32aa1335e65387431945329619a82af0a5a05e493e87848e8754e426f40b5816a1d0c31c825b0ec635c46528cd718ae3404b95853f0556168c38c8cf319bf04ac9b04ca58dfa18e412d80b51ae21d0c3b1871d055e337c1738ca52552503c78f83230a5e341461e8c392c42168c0959361185d34161578333114e4c6440a4ca584b60abc38e86fd0c7202d46b8876317ba58846828ca49ae34f1c5ee86e12135337e655856b154d02d65ba87170c721d0c12d86fd055e0cd405a8cdf268e329612d87370c721d0c6b887370a2e32546528ca31b4213d42fb95472485337e39b80b50a2e096c19a82af0e2e1d0c31c876307d215249e397530dca0c8c2968179060620549a4977111b637cc34492ec816b096c19a82af0e2e18e43a186fd016a337c9a3d2a906462d741738f1f263220544538b46a6331ff4a524f1f8ce60a7c34d938b0d961344310962c99bf18e412d8717016a0cd439b874319be35c66b88f1f17a547ee10a881526e20b7278fc2e7055e37c65ea9347168d35c6339829f0d364e2c8fd86cb07be18ccaeb945706d9337e31c825b0e2e02d419a8743194a328c63a868927ce54dc43a40b5893e0cd4157867307d215242b293c72ea61584a07852d0dc60c8c0bc843b060602d49a48c1b277d1d0e9a8874317b9276e2f9938a8e871d0c5ba485d8e6e145c2d08f1f09ea37c23a1c9db0d2a16ac31c86730e860fb4330825110ba35c4388861119be4b7cb6785ec9ae31cdc28b825b066a0abc38b86390ce61d8cb8e8da126322054bb88d70a633096c19292e49ae335c46f883872469368639b8517192a31d465184f5070e48ba42ec549110a5a4c15194388e87276c34a86390ce6096c39b8da10e860a8c42e87110c22337caa792df2631217639b874305460cd438b8b5d10ba125c5e2485d85ce1bf45e982af0d2a1d8c2d0885d2c8617cc10986c5263317b41e8848a9b431cdc4ed851704b60cd415787170d2a16ac31c87630a924b1cba9825106464b9440a93492ee2236cba78da093b7159453a485d8ec616843d3887525322e6a3a1c6950d8e1b2c30b86190e86122a42dc02b03191d0e03f810105f60db212dc25b26a235143a18d470ac634f427a84970d0217f442d839f0ace349a3a1c63904b61dfc66486fd213659b4b1086e1064634f4bb39725092e13d417382a90a5e04acb57425b999218e437e8d4b04b61d0c98c8d3d092e276c6a2868919920ce46078acd0ec20a7c8fd888518ce349c154885ca3f719cc14f869b0d8e1b2c40284d107be2776067848a8e8733246a5825b0672303c3b086390dfa4c6469e849709ea1d0c4edcd47092e5da4a3a88d48e871a8438e8673053e1b1cba685f318ce350c17385a12a8a1d0a12dcd4b04b6351c3b084df11aa4c6437e87370a2e34f424b84f51e3e5bea12dcd4b0c7219cc4ed89dd23f635143fd8c0f053e1a6c9c586cb07be134407b8acd019e122c1f48549039e096a402c08101924fd23fdccc918ce0aa4173871d0dfa08549a382dd1a86201495487fb064652928fdccc90c7219cc63382a905ce1d8438e86fd0e6e1a5498c85171a7a125c27a8f1f23f6228cb2188b104261d0c2f986c70bd60d74370933499bf19cc388964e8c73) (ReplayFast.packedGroup 6 0xc1e38e86fd055e0cd4ba283068b6f32541b7430790ba30bc1838b150b6e2c5414f8555066a1dfc5478aad069e287451c4b158e6e32a40f38b1505f6093c2ca86cc962b1dfc61b8b14995315541b782e3066a0abc38e86fd155a0c9458b87f924e24a6c976864525c928e6192907e860f0cd4157871d10ba1bf418381e51472125c36f832515590c1e19a82af0e3a341437e8cbb193e125c18345b783ca566c1b185b6994f194432b86c68b6f16dc5564ca38e6a1a842f54c95810201fc17d40cd810a0332183c76109be1b7c46a88d3114a49ec3238ed503260c1a641c675112530ee0ce8f8e9873159453e4c37acba29f2617c54f10b92c561b7836703ca0d3a583c47f0d990e9e30b87350d2a0e9c2f44a8f86de0da414f834e9473341464f48ad8b420e1cb5545a78d2222b2158c5a705621e9a45fc6fd2db5217602c8b748ff719ecb26425b8dfa168412d45b785ce04ac192907287df592ca1742cb9182191494d92e480b31fec1f793c30ff60fbc02c833105960d141a392a9281e0c8c2978563151e2e241578253060220544268bc52e6e02d2165c2cb17b90fbe165805910ba0fba168c6fd05a10fbe02c83ef068e0d1419887370ac6145c2db8acd0ec622fc27a8f3f112922fe02c8347160d16de2db8c3a87df0b2c02c83311a96386c1948541117e0fba461c25311851fee16580590ff621761a08bdc8ff70b2c02c83310ff60d1c1a18d4b187a38443b185a1112a15946fc47fb80b21fec1a7856310ba168458a485d80b20cc45478acd0ec6225458347fb859601641a28b1c8b6f15046079481185d0b2e51c82cb065a4aa43fd85b70596016419f885c8b6f1fec02c83310552329c65185b709bd2a9e2d58df28ff70b2c02c833f0ff60b2c02c833d0e3a2a9c67f8b46954f28e4165832d266a1b849548059067a1c7419886fd11aa4dc443c8b5d05ce596c16e85f304264e4438e8df117a51fee1548aa685970b2c15787fb14721c7402c833118720d0c6828cd717fa30dca714c3994720b2c3fd8c3925520c8c3698aa698730abc42e42cb8ff628e402c83311a8e137c46b938705961bf433b867b1a86346c30192988597016419887fb1a8e137c46a88790ffa28e437e8c6705ce0aa4b32965b02560b2ca2a8d42986f0c8c95447fb8e3a016461c8343186e1fec67f4c37981e34145fe47fb8ec21c7437e873711aa1fec28b8c83092e13d479f97188ff7016451c8c39186e17cc46a9371068635c438e80590662303c63387fb05ce0aa46a2924305b930e651c86730efe01641a7938b0be61d8438e8331186e4bb43208c3919065b941578acc990732546828d3c98730164198871d25da1a3c56685611a0a320a61bc6fd11aa21e4b2d8b5c9473016451c833f14e928e661b8a39195130de02c871d06621bf45c482af2e8930b61738b1782560c94164489584a60abc38e86fd092e229440a8895060206840cc9360947334146a449718e6a18449c841198232052a461c30126861dba45dc6952e99217602c833116321d0c58a463ba9ba18ec32097130ecd18fe46a8f3f11491756328852c87e319d4021803d2de2531a02cc05916e902d637e969a80b302d402c932b0baa0fc465482e70dfa0aa4191812b0592200c45d90fd0ac637da2eac3f1064601642b585630baa231c2a0875f0e3a1bf43b7863b16ba2f141548cde8bab1bf43fe8aa705ce529a267c6670ecd0fc605a8059293e02d40c3885d118617541f880590dfa1504ba088c710f2133c31f82e716b9133e05a81872ee61a743988527099d230e2b180588bdb0b9c55343f1816a061cac380592c424d4429385ed044a0fc42a085d490bb02d4a2880588c7f43f4b9e8df48bdb073497b45d5816a01649958b1a87e3491c87182db23a1016602c8bdc87df18fc6fc40cd80fe0a9202cc737016a01641f7832d0ec2561c38e85d50e2219dc27296772cea14bc1f88bd70d0617b418e831b0cb2098c15386ed0de60ad406695f3282e59e43c0808511ae2354ac18521268a21342778c392eda5cfa066d6e328e603322f6c0b500b20cb42ea852709c90fc6388832d2b0e19dcb3b825d264a061c1f886a1222e30b4b3c80812cf9175605a83ef0baa2f5c5a3871d19fe16dc5e945d5816a0cb493e43ef865a561c339933525524a54373820f04ba0c6caca8b47067248548c89099058a2d721c7c5a128ce50ea168c2e705520caca5240cd986e5ae401840599956033402c97230a9a491c7a2833918762ff49a388c728d101660668cab00b202d41f48679071e061c2b282d10dca5b8c4a19566871f0e3c19180cd24d632aa1c7c059019a32ac1f480b50baa0e3c05a83ef02661bf47078e1725bd0e3e05a83ef07d20e3c2eac1870aca0c6c37982d191860b421f7c2b503120c6a1c7ce0f016a51acac386790bda08948e283ef071e1b9cb71976a871f02d4a3595870e3a1bf41c78e1287df28e410a8970871f19e4297838f008654ea066c059016a097406697230a9a175418e83210dce0accb3d865107de44122eac1872b2a5ce2066c0b500b2217412e8cab0b521cdc1f486790cc25c543508cf3064617540c397170dce0ad4159967b2cea30dc20d80cc8bab2c6c37e85d52ca22f5a2eac6fd16322a9c58b85410baa51a2679c5a907d2097433c86610d42561ca35932527e206243738c378cf2)))) (q (q (q (ReplayFast.packedGroup 6 0x19cc58a86c485630ba4158425b870217cc38e82af0ec60fbc9ee8c9704b617dc2d98c990db2466a44ac33311291e462a981268db3082cb7944a98dfa1c743a082e70ad62ab21f7c71d055e1d8c64f82e70e8222c479f88a2871f1cc4a1996e685d317f42fb8cae856332b465d8cb484b7326c65d8c96824f36c437e82c7024e1b6424b825b2862231c9a38ca084b70b1c6d88127092e33cc70584fd09522174650854705ce5c02093c25b0d561bf4163871d055e1d8c61a83ef071e3414a1888c71182213443c88a528da4a6c15896b7097a12e43a0873d0c8e16941e382e90c16221c4d48329024e0c140be879087df30d416388af186a36c439b83ef1e7e3d142a3851687df1bf4163871d055e1d8c3d387f907de2da261ac25b1b621bf4163871d055e1d8c27a8cdf1c160e3ca1883291bfa231ca6c946d06663804b5a8c3499bf13f442e82c71b6213d465082e70256151cb804cc1858e22be6ad8cc084b736c4163825b00b213f4457849719bd22fe2b48488915f1bf438e82af0ec622fc45288af19af231ca1848bf84b6016427e87371b62145c79f48af84b6016427e86fd058e1c741578763114622c43a082e71982096c02c84fd0dfa1c743b182af114a21b46f996e5058e22fc66b8df70e2219dc4574df79b0e38942308580917f0abc37e87630e3a1e9c42488a3116237cc12d80590cf637dc38888be9bef13f437e871d11621d0417382c7055e1d8c65e4df384b6016427e8cf39b620b1c66fcd5b194122be27e86fd1146337a444c7110cee22ba12dcdb1058e096c24b8df684b71bf4163871d055e1d8c6f9825b19e6231c460884d114a4a6c3238df509ea3d1479f85991daa0ca44444df5858e36c45e8425b9be636c4163871d055e1d8c12d84f51bea37e67a2858b1e7d37d63b182af0e3a0b1c6d88df304b613d437e88a32dca22c466b90fd05ce33042a38d79a81e32ca12dce0b1c0a35e42a3825b281e37f26f9c6fd0e3a0abc3b185451bea37cca184df78aaa2c4a6fac5451e8a37d427a86fd058e1c741578763114622c487e82e719821514a078cbc9beb15146d886fd058e1c7415787631e8a32843d387f907dd37ce4638f45114936c62b18db09be319dcb714d71870e35c26e4c07f091536c6163854f00b213f46ad8565155d36862b28b309ae3115cb054d5b8dfa1c7417383ef2aaa1d026a4c68508ba1ac26a2c6810d6134f61c085f327b9341638e82e7064e53343a04cff855e4e5a679c7672792199c6c74cdf8f4e22c442496d725a1335e37e8603115a363a65eccbd196632ee2d094db0e8532ae129830099531a1422e969e90e313e46e4463f88ba1ad2255c4610cd21ad2163c4ab10e20b1c2bb8bc10c7e30e45e74ca58d061ac25d2c669174930de22b955c962b11542c04aa582aa565a547c049008e0b823bfc66f2d790c1e2d0866d0efd0b1e25582c705fa0c1c2558bc110e30ca461b477f8ec61a44129864a8e871becaad46df88ba11846ad44df88c231ba255c4ab10e229c2255c871194a1b7c42e84fd0c7e1bf416387fb25520cd438e82af154a12ac3bf84df0e86235443c874105ce158464b477f864a2aa2255d225279a12aa36fcca510ba13f437e8871058e1fec95483350e3a0abc17e86732ea614bc3bf8cab0d325c74255832514cd12ae36f922524365304255908a8eff13f437e877f263a337c46a81d910f2511c5474871858e2c5443892a9066a2ef426f88d510f232a2438c569194a2c5465d463f90ba13f437e871d0e6e0abc3b184c5092e145c31f887099772174552c2c7255213f437e83350e3a0abc5528c8509be1d0c46a88790e820b9c5af4b158ad232ec16393350dee4aa419a871d19ae2d6458a92ed0d1e2ea258ac2e7066a1c741578b1499770b1c65d81d92ea614bc652885d09fa337c2b48caa99bf1a3ca984cbb99760b1c99a86f725520cd438e82af19ae2d641738871162b23549b8887905ba1d04b2d82130be62c5266bcca5176d32ee1639753194a217427e82c70e6e15942938517244a45740c9912099570b1c99a86f7066a1c741578cab0e820b9c5ab4cab90f25c441928b56994b0b1c19a871d055e1d8c2a392a92ea61dec3bc854f0ca21b9437b8871194a23543238879114a32ac5de8ca999522ee2655c49717961d0c5e34ca9acca2d62009c013040d32161928b62985f115c29c8c2f0805320e297859e8c8311fc64142c7858e19041918bc1186f1c7437c82ca985f06442c24b158e6e2ee4a8093f92d222eea163c641058e1bfc5ac42c78c822d641918335055e1c74b8888790ffa538c32082e72cb60b1c2f981ff162a204c5dc966517792c5646d8b428da7575495b46418c820c8c36946db8d324cb2369c6fd0db61c7443888d318722c52320c64100b21c7437e84fd06460cd4157971110f21cf42f986df092e1b4ca718b3911b62a942b08b5a954b1b4c27e83350e3a2a9446c879b16c62d5c29a8c2d88ba1602552c4df25da1a3c64248db8ce64e2a36dc71d05951906191854f0dfa0cd438e82af0ec6155432092e50db6191497688d50ffa229424b88da8c8320543fe864111b70fbc5524641a692236c40a86fd066a1c741578763092e229432092ec962b0cd415795bf092e2f3a1f7c6fd055e30b2165c2af066a592c3b482cb07dd28e6845905b032606a482494e71ed5) (ReplayFast.packedGroup 6 0x1974378864f0dc628ec1af8777063259769bd8f1cacb716ac2d49651849e18cc04382faac9f578c95b53a9a75259360d181911cd9592e1279554ac8f0934a3356438caa193c1ae86caac371954327935ca6f74dec5fb538f8caa193c36552438cd6490a784cf091d211cfe9c7873eac17090c10f53a9a75239baaf8c3e128cd3c2e2d585af05420a7c10f4ee98dd21b8c3ab4299846e03ac14c4ed99dce17447854ec99db216cc7744ebd9d923af277cce77096a3be2af4cee31e260b0c74855d784864c32ae6c5a90b56565e04180810c614f662308bdc9c6316ac2d693d89c4316ac7104e298b5216acb624e219c42180c2fa8e309c4316a42d58e211c51560e3578f02aaeb196c2d4864f0b5a0f5cab5c427073155963ab83e125c555761f08630aab75784aacc3dd092137566ea8bd8aaab0f7ca3355538ca619643634dd590ba3752aa8d55121e2067c7c75551832a06ac7be5241a482416c0d58f6aa483069c920535b87ba4d6a457d33d260a22baaa5c85d17b149060d88f8ea463425492084b5246155168af92650afe4982a9dc74f22ad54e67298e9103463b5aa6cd4d91f9154c601f803d008241947cb81a3225154a642e8a0aa7bf0f1c9ef5507a28a06ac7d854fb8afa15ec92f54dd8c5e20ec45954db8c5218ac04554d9a2be068c0c890b32576448a6edc6f91bb5533603880750a31532e7e2911f032e42aa6fbc68f1bed531e2b28518a96f1a7439896b8a7af1c349eb54ab8c2a5b0aa53c32b288d1f4619594692daa0b320dcc565165d06de095942111961f440dc80af016206dc463884d11924e1c381866f070e490c458942b098608d41e682010932126c0af88c4a91b0e1c84f548980a6586aa40cac106722a5aa3ec7070a6222b2a22c193288951d690c9087096a488a9c9c68d272551ce095909e8b8f18442e3546d87a20eca973c72525cd12a694d8cfe880f1c9c2544401880e18f420054678b5616a431952f584764bd2a2ac3352ae951469e383e90a924a12a23c6670ed1206646c8819055e1c8caa95393866633fc10a939304e950fe12782fa84c30acc1308320a5cf1a2c97354338e1604ac166543182665654a5d54218a8619bca09540d90ea49c49775403813600c270cd3471c3213cc70453f9875a2ae290bd085096e485a9f3c5f711654d3638d839f0d164d3293ac71b24e94f7634a9416a7b30f541d8409d87d219d43658425013a4ef26b8c66d10da14c46b853c98ec65dea240c54507d24bdc214848127754efe33a847f25ef0fa497b53ab8cb219d404e93bd2c8d4e5e36286c70206122a9c8c65f084136760df8d9ca71f500cae64cdd858e33729b0c5f326814d362fb940c99d334cc1638ce8a68f13f442e53438cd61c5c2fb933d11ae2354469938710f21e5cb6f943aa6831a54ab5532d8d1e1a44606531d858e2b0a98cc7172ed2532c3a14d71aa9635c2989c4f3296d4bde2a284209823163c2964c0b98160cd460852df8a82150c6b5486b8be218ca425c84b10d54b4631986cca533125c94c520ba416460a94cc4f309714a562fa8b28a4ff13cc703527d8a8250ea3c3c6830f0d49ae2fa88b28fdb1174a9487ed2681490e29e886d27061dba8fdc2a506d90b2e39182ca986b1afc33047838d22094c19b83290f0630d288bc0370076130a87ec33f2ab141fea0188949f6f19d4b854f1f8d4a1e3a6f3c4dd0a2d376e38c86670bfa55926eccdd91bce17dc6ef4dd79bae376a713c5fd0bea389a788c087010a18c43ad4e138e1e384a76ac61f0d9938ae22b83e32841384e34b872b1c25389638693d89c370f4c1d94e138ce2187caf493af0b8a1b149a687549c230f7caf84e0f88ae4e3a702d29f07dd380639093289bef1c5c3c048a385521c2c4514df58be621b26f9c3df27f536c611f81f704f208726bcc7c30fc6541a6adc08f017d34160a481430e5e547a679c70d0ee9337e8a7915d096a416a66bc2b5064133063dd812c997b02e405d9673226e52d4012807f02623eda65dc3e508de1082657c0b92ce6098c18f4cad804a523a29bc4f90a6d0d2633a83490de24c1cb854c9face24e0ca1d41278cea049a64cc813047a17aa64bc5a92ec930d638194309803068c7154b158cf251ca4d4c7212e9d0fc69d583f091631c1ca4448af8e3e4c4a44ac7032e69222633a96f090db1c1c94c485787c253ea3d2c1f50f490aee37f82ba8f2319d436346d98bee3892320c38711264e2c22a85f32c16552c94c44a9855e47ec67f43ef87ba122a174c7312dcd0ac623f84270846540c1f396012ad5049e23f86ca80b3049c02c82c7024e0ac43b182af0e3a36c41f782e905ce154c29f8c7e85d313d424b86fd0e6e0ba21f7c12700b2154c6fa42b1824e0ac402c42e9a1fa22c44518f111e7e05d4b4182fa8563154c09380591bea13d409382b10a823302158cdf509ea356c093852f281e37d427a84970dfa0b1c38e82af0ec635e465e85a10c822254600425b8aa6217202cc53500b1049e6d8879100b213f409384971ab62d6a093cdb10e3a1cdc15781270f22016428b84fd1e7e1bf43b188a519ad049e0938db10e6e1e4402c851709fa3cfa093c1271b621bf438e8737055e1d8c45187a7116221243c880590a2e13f4968874109720b9c12d84a90dfa228c45892d10be613f442b88a510da22241c782b10d2e)) (q (ReplayFast.packedGroup 6 0x64475a556b9e4e1cec5ec85a90b5a15141cc4eb39d064aec7594f05826e3c9c7de8a351e0a5684a93c1a3026d3c1609b8f271f7a28d47458087257606447824fbd9e4e3ef4a9355659c7e562c72155279e4e16a42d6864f2a4e196cab5555581da03ac7838e311df9549e79386ef1d16196c296808327753cee79d81a71d0d533e2d485ab0c0617f452141638996058a775c04b00923baa6d1cda31e593c360ae8f0c9e0f03b4ad94dcd9b9e17dc6e64e299e7a56d47974cb79dce38a47834cb18b5632c465b88090c0632d2a36c10d15493a8e1f98398826f04dc76b8f271d4639ac74581c9263d3a8e793946d0b1e39aca8e8ea2a8f3560c7a44ea38c9e196c75141c38b5e16b4026809900621bbc37881c3037e048265bc5ab196e32c2a36cfbd1e4d500e0269356a7671ba432a835b0f1d4e3e79b842f1e5d4d7e0479590a2a316a42d59150a5a70efcb1b51518d864b8a751c42725a5368e79d84cb1d45210e24b84c0826f3c9c32d86ef026e210c9af8da29b6f16a42d695a69b473aa402280bd0dd2195432d85a90b5a1b8c71e80352752067c06e96551da23b3c51a83cf143a454476684531d960e64b008ec30eb210bc1f98ed302c21cec6db4843826e3c9c2d485ad271e4ce4b2a8a35079e368c42196012766500c78e819d1ca5500e37486e3143a0d843ab8f25a4e62fbc749cf492b063ce2421cf27017a010c37486ef0de21b8c421878900ea3a2a421d339038a163c4214da39c76037401a8f27267228d47598045017a195432d84531d6210bc6d18e8b1e4e010c37486ef0de21b8c03a8083010e1e246d2c58f2c29368e7588a351d66595475a83c90dd21bbc2d485ab0b5a0e64b0092a107e63ae42778e9302aa132c6d18f251b494ece32a864f0d894e3e79381370cb61bbc9afd2d3083614b299fc757261b19542d4864f0b5618b4b2386caa5a716a42d68398a4870b54af741379e4e04dc7dec3d71d1539ce7378ed1036238f2710c591038204043d0c17303d504de7938ed7026e0f3e1e78a36826f070409b87a110874c7c74547a18b1e3a2c03a95751ce6045c75341378cb6195405e845303821ba437785a90b5a04dc74583992caa020c04383b9263e0fcc27787a10aee38847988f3901c610bc233884310c63d040aa84cb1e8e14142a08daa9b7703e40f54db78b5216ac6dd8db71e4b17d42fd935e9e170444745808702613be637486ef009e014c2774eef809a51e276fc2712b213a7e3278e9e9d7f105cb204e9f8dc61dd274ec5ab0b5a51b274cc505268e1422739c5af0b5a00f4a01423f847e09f49864e3181324ef210bc22d05ae085a716c29118920a3236cc6550c9e3c2c36c95d70d8d1b6636c864f2716224c623c2432aa91b6637486e314b21b62404c5f70bea2fba36ccc470ea9093e02680510521092e1258f1316fe202416985ab0b5e093c404833104961b647a486550cba16a42d58c4705120a7c688862c9c530b6c74e480990122dfa688c6e90b5216ac37195650ea931262d585af047e08824b0c9611d851b6612586e90c9e1b8c2f9938b0eaa1b62404cf2310122d3c1a18a7e988f16ac2d78c4184860882514c1d528e1260674c8ea50ba23a7a4b0ca291d7d20261338809042a4e3a404c5ab0b5e093e1128ef48497093c7a4824f0caa193c7148c47130238a462082e30cba1bc42d5829306ae0c641258e2d1a22354c393868d06662022125c24b1c6205d417d8c410dc6193c3bb824f0caa1b1403683dd12c24d5a4c0ce291892092c718817505f62fcc371864f18821ddc718824f0caa1b149c582a300da0f744c092a6989338a4327824f0caa311e3638bf29883093c7a48a591dbe0d441ae824f2c36310477a967d1e4531062d485ab188e31242fa8c409c63093c37486e30ea639cc7184edf8caa19741ae8351051139ce127864f0caa1b1c378961b0cba0d5c18c86e3266a5972718c6d91e9138862d485ad0dc6152c1cc4a5b94b63b2a36cce210b5216ac5f786d91c5937ce6f983cd07963cca6f9d4cf1e7928d62d485ad1469296e75f85d11da5274e4e98f4894b316ac2d7958e946f16ac2d683b30ac20ec2500cf250b663b7a4e9cef50ba23cc24bfc707248511d677c8efe849f16ac23a965b0ea216a412793fb07be37cc1af85c3026a167c2938ed71d22063c75d4475acb616a42d5824f27f60f7c6f9864f0dc61ddcb2e865d0de20c6418f83591f79093eb2d87510c9e1b8c127952708ea0be415196432ced11d637486550cb61bbc2d5804f009a014c52d845309de280499f8a36849f596c3148df30ea216ac2d7824f0442195432786cb08ea38c49d9897f0b56013c4e98a5b13024b1410a8a371dde3a642658eea92ff596c9d986291be6195432786cb090e16ac2d7824f04424b4c95389d114b225fc51282152d9239ca9d9cdf30caa193cb2d86cb090e16ac2d7824f0442197437193b305120be41a896769be737cc5ee55278b5216aca934df39be659c2a93c3df2b3937ceb2d87510b5616bc12782210caa19742d4864f0dc60be46f9835706a20d649d9828b0eee28ec07b83df2a4e4fea6f9c5ab0b5e093c11086550cba16a41449665053e37cab3ec26d1e0559de3bb9526ace34e3c2d585af049e08845bf8ef5042a2d3a9c7c5ab17d94d9e12786e90b5216ac37193fb26ce4e3ab32d65b0ea2) (ReplayFast.packedGroup 6 0x1ec03c82fb134600fc095907c92cb49dc4b0d2811bed201e2fe8a408e7f1be416282c30e7d1fb633885cc8f9316849b743b38cce1db212dc25b255e257a1a5c6670fd9096e1a5825b0f910d367ae904f032240ea12dc34b00f2006c03e825b1436154c2908a0b11f215c41a68a0526a215cc27c8a15076625944fd425b900e096c2a98bd884b7096c403c079003601f42bb8521100e159c4b084c5075e260402c89b31392506c4e349c989fa25924c0c07d003613141d784fd13aa0d149a889e112cb0e7c92d496192c24f144ec496180b2158c4df4807939a01e403b8017003601ec03e834525564d4439992b314aa0ecc0a38a3309e6159c4ff839f2392436c16d92388697257c988807b0d4a0d2c12e8019100e0a449a88220905f273c4d182e714bd201e03b8015039e159c06947c993a22894531805913c5166e3838ff68aaf41fc40344758e2237c2233c035008a564a221c081010a58d20e1c0e32c39019603281c32c82036c11fd2b70caa39f20e1c23f00ca036c2ab8467088611d401e81370702193ca5781c325ee36ca233c0db026e0e0432d86ef0c9e1084a73852c888708fc03294b5026e0e0432792f70aae16bc2d4844329c208fc06d846703d60d841ad93b31db6092c37486e30aca166c28c83e10eaa145a2cdc6f10cba0c6409b83810dd21b8c3ab8f0918a632441638c6288cf110c6248065047e036c32a865d0c9e021c04281731c620d6c23382910d8a0a92221c55700ca1bbc378844300ce149c0904557847e019406d96072a2911d61b184439972397c0718efc80cf00f42d785ad1ddd019672980e700ca110c03385051d3a155c77d8e9b01ce3bfc26580dd1cbe026476080db08ea05ac4b2447581ce037472f80991d82036c09b83811cee11d40cb80b11d5620bc0df842d27a9155e03384430a0a3a7404c8137070216a42d58e6d0aae31241b18e951d9e3b4c52d8ecb099637ecac58ebc8aaf019c22180990aae31243748e6d0dc61d642828e9d1dba49cc2d485ab1a16343c67c8a011c51155e62489610aae3a9c16b8ef48aaf31241ad8cb68a0b1ba437787c909dd019e0338e528887394c0748f3900ca394c07380dd01b608fc2218e5f02e62592221c23f00ca394c06e8505088639aa282c3630a0a39b462489810b36155c7348e630ba239722cdcc490b52010401f859b14023b644cb83611ce1166e01f80411de6289c78782d71305141673683dd0b5216ac62483630a0a155c020803f1482271c4cd8a27026e0e042d98ec9140e0b5c74b4557809a05cc1ee93692806111ca7e4505826e16a42d58e571cd2397473082d7139234244e385b326d2091472d423f81323b5a032ce5300ca1644033c0e91e71019672980e90dd21bbc03284ef0aae39e479c40659ca6026462c8df300ce08fc03285951d2908fe2ca8ece80cf04dc1c0865b0c9e10a42cd8ed680cb15dc07380dd0132019403381370b5216ac2ca8e591d823b2c736823f06e6132c52d83a51ae637ec416838710be14126f9cc591ca603a404c81370702196c32784251d9a3a847948f330996163c79981371e6a0ff42568d6098b3394c06e80e90b5616b474e83b7089e399a3e4c3d12589074e0b581ea8133019c09b80e501be37cc04c95a91c6a39b411f8e511c82110c72483730ba2074c71c963b1c76043462c8e3f074a1f249e74e3f8886392426284cb1c9a16441ee952e98b3026407281d31c72019cad480df1c6a37cc11f8e411cda39442218e490ba23a0409b8373009a036c2d58e371d1a132c72683dd26b23b747218e3f05860b5c62c4e8dac1a2282740c1370b5216ac0208a410b6638fa0e9c09901ca37cc06f8e35047e3904ad48e6d1ca2110c72485d1026e3b7471f85b30b5216ac0e98b1e8133555406f80991cd5110e2218e78813358ec04c4a01826e0e0450085d11d91026604c865b0dde56bc2964e798b5616b4a914e6d87be454272ac37307411f963f281389be703ac7814db7877a4cba51ac3c1265d04de79396551e4e16a42d69601026d119e37486e3267d08a62d485af1e02538411443cfa5163b8209bc137044e39e42d485af041a296411441379cf23c9c7de81370b5216b41e784672b4e05b475a8e4c88cf0f3c7938fbd0b5216b474383990836549c72643cf879e3c9c2d485ad08ce0e647938fbd146a04dc2bf841b2a4e392a233c137079e15fc73c8f271f7a28d42d485ad2b42569c0b68eb30322392a1e7cf270b5216b47518f271f7a28d409b8ead1f7a3c9c51a8df31cf23a341e784671d7204dc0af82e31e0a36dc7758e5300d6211c0c88e551d0204bc7584e55946a39540b692bb1d7539562168e831cda11b421786af1caa39dc783c0f52c7136de6db8f269e0b3ef479385a90b5a549cad38e5288cf3ae409b815f05c63c9c51a85a90b5a3a2c1cc8087083656a4775806b108e119c725819103463aca775c039006a559275cca591dd53ab606d8f072b520264afe43cf879e3c9a746cead1d1a3942756cf271b6e3ef273ccf271f7a16a42d68e791d5a569c7284ead9e4e3ef473c86e90dc61d6409b8a350b5216b41cc841b1c9a392c721873b0afe15145ec4e799cf23a3609b8f27034606447468f0b1d7139e609b8f271e0a068c0c88e791e163ab2782cf05026e1ba437187591e4e3ef4a93956b1d0e3a2c0438eb5a576))) (q (q (ReplayFast.packedGroup 6 0x9ac1378891043a3bb2049c65f084901e638294a680db159c3ef401b802e267410389a700ee006c03e806d132a01e44c988ef068e15cc9a8849113160ebc4cd845d073e495a03cc207134e15c4477406d840e269c2af88ee802f005c1fa806d0c9a024c10387ad065d005e494807b00f2081c4d3843105f6267c4c18033003208744b1801711d21f6c4c2834126a258844cd8147042a23e44cb86712dc523e603d807d0b6217dc31990c522c60b548e147db80b22642218c2070fb5024e103809308621f6e4d3872b0fb510c61fa806d0c9a10c44ae820726ca24943d6d55712bd10c648f83f512ba0aa403d8033003208749d383f500da1934021888300821aac103875f12be244c4e689472aae085421891650b6646da049c959123201ec03c87df05f601f43d685590abe147449b809305ce23e2049c03f137226fc049975c91f300fc839812b11f124de1fa832b12b91eb603d807905f61eb403d807905f601f429091f305ce26e49a3922491d31b8410389a70fb746ac47747ad8fb61eb2403c25327250a5614a880687eb1f7c49b83f508eb0d1c47443f58fbe1cac386932b07ea11d403c8017003201ec03e93b126a21e3c31886550ea60adc8ab8518926f1f7c99589251252267c4c88059130524a61fa807900fa14844ac83f52a521f7c01f8929025613f485749298ad623e246ec12b0a6a13f485647df840e257a267c6731c490fd6103855312bd0a5630185f714a1096633986970d8d081e46e820704b21a444d18959052a133c19683f4899f1c340218777243619ec4948387126d0a563ef820711ba25643868259099e268c4aa866512321a4401f803d00860c8c16287771ed6428c33d85b312520a541fc92f08fbf00fc01e804120ca3e5c3ef81af230d1f7e10387df123123761038475123e251c26782590df62554b308918905f0c943b2481b832e43fa103c20712b91fc61618fa48fbf0cb4020803f20ca0964a98835523220cdc09589d68fb700fc02082bf058241923d6c03f00824604162907c8ecb0aaca7144cf840e1d9449284cf12ba246499a97530dce24dc03c8077007e271c87e854703d604ac51c476584b21d9448c895905561c5c19294e28ecb133c103956912b9133e103895d0ce60c8c12c869112320cb4492833704a60aac45394e3102e1c5c38f92db12b24e944a743f5924a094c40d891e840f081c33386830066244c48f893712321c8c19c8703065650ba14ac033052a244a1f8c703262d0eb609580b4852b4c6c48f4207840e24da12dc6952955081e48f8033040e25dc12d8bef263623543fe82d11339096e019820712ee4c6c4698797112a49f44fa4207840e09660198912840f4c6c4698797112a0964103931b11a61e5c44a88d90f3600f40218987133e0fa433a93bf084a0fc4aa5934708aa14bc2c04207a636081c98d88d30f2e225412cc2590eca01b212cc6751251081e4ac88d50ffa0b420f7d329036f1e642674095a4e2146a049c12b130500ce019893702562462019c03305fa24dc4e4870304b615041948093099e23049389455123d024e49b89c90eca20bc01f804313aa2554036867512520e1c1979080806724dc4e487030eca20bc01f803d0066010c2a088dd12320cac04989d512aa16c4335806d2826194433a88c7125221341c38981036e13047b0854d02f2064424a8c1120a5024e4e7892504ba24dc4e485410e06096c03b803d008601f435586830cce07bc2678093125223241f4888f012a10a4212854508aa124435886a70b6604da04ac9c9126e1c0c2a084cf118e21344e781ef1252024c01f8043012a17cc2d985f5213e210c4a78545082a24ec1d68941213a11744984095939224dc381825b0a82133c463884d1192223c4e781ef1252199c35589e3194a15144a0931308ba24ec2b08930812727244ea866704b6273c49b8703105e1cdc133803f007a133c46488c1111e3dac93886830ec2096435986b5079608d4074809301661eb4411933d0c19024e11a800b01260254103935320f61f7a12cc23101ce0a543f987f10fb61eac103800b016507be12d89c90d0624dc381876104ce00fc01e80430a7a19bc26788c9111e3dac8518e8f07ea0fe432586b5012607bc12c823101ce1fbc14a49f5948a27d438789fa939f00fc02090649393257450289c9105e1c3419687770cf60cf49489335126e24a41c38a0712a92726492891f13fe096c49b882f12ba28144aa88db139e17cc4a78689140221d443689c893ff27fc49b882f12ba281438687770ef219ec4948387140f151c49486ab00ee010c03e89410926118492849ff93fe28164d1895c93ff27fc49489c712b927fe12d8683066a2574500887513fe2462500c25b066a1c8ca9b49ff905e24dc1c3803f008621b42f985f50256253c846872d06a24cda4fdc041008619e42e649e3807a010c49489550846115465249e18d061aca4ecc67319e527564178043128e220c4aa49d18e5a18543a949cf8c2a236a4e6c955274e253a417c937105e256448c854128d2231c3fe82d1123d26ce34186672ad920be41789b3139324a44e3c67b0a9200f402183e9085126ce41789b312b224dc1c38079007e0104021807b123e0164492832d05f62464173907722ee0b148f749b3905e268e23a8946930300fc0218947070e51ca417ca21105e) (ReplayFast.packedGroup 6 0x219428582db120e077c0f2834322990006011894d073e1a2438f92ff11ae4d142e985f3085a0014000805d00c6018401a86ab110619c49c5860f11a2221c7e087af2b4602fc81044d585c61d6a16cc2d909a9142e02f806309aa134c24b850a8c4b0ce44b3446b91ca101628687430a1a1cbc9d7870f0eae1d4c2f984050c4a1a244c3933d08d61c0c382898e88d7199c46b88d3111e1e5c358876708aa320a202c55b120d008e011854f1461008e2dc8a5d007600dc50c87030aa227f42a98a6125fe235442688de800b008c4a688fd11ee19b44e7887d107220ac463885110ea21fc3808577006a00ec48684050802275432180052842263a002c05d00be018c030803b006e445c26085090daa2194422800508d617d42e9490d8a7a153c50148f78cda273c43e883911ee150c4ea48f78e0219b44e7887d10a224344fc87010cda273c43e8851121a15a447b490d807600dc29e88428047255c01188fd8b7212fe2aa890c804700ec01b866b0e02273c43e8851134a275c49a802309e2143425f849711cb155447e40238cd61c044e7887d10a2151443a887f007600dc011847b0b3e07942a788fd11bf150442140238b62253401188df133a23944ba854f0aa225bc935896891cb1d6c2f985d91396153c2a889bd24d626c246fc94d11be2394b2f88e0804711fc2cf81e903ce264c0118397277d267617c82f7130e26742cf49d78cd6273c43e88510e02279c2a0803b006e210c2a789e8934b253433589cf10ea275c95789f1065626924f8d271267927b601c8037064e5d8a2dcc9570e1a151ca078cf30ef2198c191832d007200dc48b894512461c24155975f007200ec38485b893c721343fe96b70dba0b324ebc66b276a4e0c4e749d5806a00ec71949cf807200ec4e6c7010b7127262a49752938f054c16a89592bda4b2200ac01526b526fe00a936693730054a6d49a7802a52224d1c0151c251b3e00a86ce869300541a4499f802a5ba20c1c01503050eae00a83aa933b0054956499b802a59ba4cbc01526e5265600a9362815300540544993802a55da2f3c0150bcd264600a9566931700549e94987802a4ff23c4c0150f11261600a92d6930700549b44981802a4d5a4bec015261125e600a930a80630054018408b802a022a0b1c15502c5259e10a896692ef302c19c8337199925ce380927892cf4b9c98289a892c7088ca2c82430eb5257e34787210f024a04707495d802a0f749a5495982a604e204ec65901392226025888884d70aac135495580964b4a4a7c70726851bee37d934c928f217467449198d3224623efc5350fbd10ae22c842a838701140e1494182ca585249dc1651b49206619a8818926f1bf494e44078666101a489c70b122524c61dd8e549253037c7aa492581ba356a0dfc1bf280d247e0b6816f0eb519063838640915b1c1c4564317814e0c5a158c675056124661f296d28eff1d7c3bf491385562c5a47cc70b2949000e0aa800291df00ecaec48e98a8250aa461c01507c209349b448bd846e239a444c0ed1b6d20ee0ce81a9035e44548a69657213120c61228366903f006c7dd47df8e1652e23edc01526064ce23d6c64d0ca2114a3b4c6e10dca13ba3a1c053009e127c39784ee8db71b6c23783e50d3216b42d581372bfe0e04229951d11111cfe26e945e8e3303ccb0a46d18da24d1c5ec84f3161d1b4657c8af709f22c021bdd08f08a222f201ec67504b64e9c2d5939d2ae200f46d8837b2af5186630c939a8d6b0054953443d887a035c06984910916028c34d962487430054708400d8f6a20c4060800d07411a4e0ac82c305dd0e361b983bb0719185e0e281428abf00d406e8794898704e440f833a89771dcc41f44338ba620ec219448da9861e1a23ac037006a3d5a21ac015260654b2218c71b09f21d0a215c3e30d0a10ca1fac27104de470214ad0071ffa09b480c4269802a4c1c991421fa116068c7d84207963a2aec19a8acc81ab00e4a51407d82aa04ea03dc46108b2349a03bc70d0be617d43a9872d171901b626186d10975010e00a808b26b209343aa40418ce2187cadd403f85aa3b8201ec6750d2a11f4019c6170d89006ea5a8019a26e0daa00bc0772051005610387df00360fd4019803f008209a42159351002e0064036801512fa259c4b98667007a25e438c90b50e7e467a00cc0410086172cb3185c8802b005c00c807b00661f7c2159351043e01dc00a40178fbe10ac9a880170032010c03d807d0c6218d4b34864d2d9501de924827323a501b63ef842b26a209a41038017052a01dc01e8a550bea292a01ec42b0fbe01b400b803c80ef27c42fa89ec802b10ac00a8077006601b406a901b003201ec01987df08564d4410f801500ee01b406a801b007e01047ff8ff51fa609b416282c3201240541ae900e885711d43ef426b8e0a09aa01ec077007a010c03e96690c9a195c21584290b1a1242135c327118509a600b8954840f01b449880331226005c1fa895512ba1164334807700fa005c03683f3091a006c01f804100861d7c38282070ed21d9c13483fd23260b1484e4269807e00f40208f63058a3e52103c4590cd21a4c1f1807700fa005c03683f3091a1f7c00a803301aa006403d88c9118220f444786b50d6217cc10384351cca0e7444882e904d2087c7fd420788b219a4019801900f6)) (q (ReplayFast.packedGroup 6 0xcb44158b8d10fe20142f982e103c21c349e38b8110da233c43a487f85c255a41968b930aa6557c2b1856717122e045c38e2b17052016339938b2ad20cb44158b8d103e20145b582151679219e43385b32141219e84b82c323f920ee36686c70d320fba40fc6730e1a17e494689d90a8e41a410880890102021417b89930a321cbc99b48058ce61c3417085f9251a4f1c9c581e10e6e55a441589d90a5e000419686ab0c7644dc1ae836106a64ac48d49167225a470c7cc91bb047603940ae85b3078e277c433463b8bf21c349e389d90a8e19cc9c581e10e6e55a4415852f00021aac36686c70d3218ec245808100fe036c07b8101044604d43678351266e585c3ad46cfa2ce44b48e191bb20ce3fe411a85b3078e055c02288668c77021c04483dd026a088c3ad8351237e46ec25a90668bf31c349e389d90a8e19ccab485f910264f341cd875b07ae0d7436645f98bf20d74937875b005e5a622fcc6cd0d8e0f5c34c8393091600bc04082088b4f330c1548c5e893733441548c6c89330aa45b542e1aad20b361968b8483c721fc3ce41e1866220ac0f08499066e0cd40f18c0513760b8455b41e390560cc40f08499066e0cd424d81e30be627643868547278e0b945ba8b6d14d21a6c14f84d11ae2033c5b741e38c52187c55e8c09138a078c34d829f0599126e339938b16751266ab4832d16d60784ab4832d10560cc44ec86730e1a0ce45358b3d0a8e4f1c34d88db053e224c2688629100a27720f0c331276255a41968b9306624ec45bf8331276219cc4158333093218a45a7869b053e224c268804d01ee26e435a836d03c229fa24cc33306624ec4339938b169d0d265bf8333169d0b9619b833516750b8634d88db053e18a40f182cd900a1ad41b642778ce61a6c46d829f112618a4b15828c84eb23549b88a8f11ae4d1496d82150bb20b74170827504ee17ec2fc81532ef109561668b8b04aa0cfc53b42cd84aa0cc44888be714ee0b941a18b7716921c8c16382af0b4e538c5f183230e1a1de4166852f17a62ee42b29445178d0b965f2891117ce095453b8b7706862d2412986912ef9078e0f081e313710b26196883484ab2ddc4888be706922e2c5dc825517ca1c0c19482ca84ab0b943868b7712222f9c1a48b8b066a0954191883b2732207a12ac349171624445f38b7705ca09545f0945517720cd4790894512920b221a4c2e506922f94386832d0eee194c24c831c86932ee44888be716ee1c8c4a58703059a2f4c299849916be0aa453b85650ad22f1c5d784970696257c31d8be1173a0ce41a48b488933061c53b42e5859a2ddc4888be717c61c8c3b08bb9268e29dc2b28569178e145c5af8baf092e3cfc4438df6859b155453b42c996be1c2c095801284af07a40f382571372144c2ce86ce84af07a40f3899313721214abc425592222f9c3918945129220acab48bdf16be0c8c19685a30d122e2c19a8bb902561c2c976801385521c8c3b088d511a61ff4452927b05920b3424c849b25ca0b9412a8257002524462b58a7683030ad40c0831a921b2fcc9ec8ba6920f0b9c38e87409203240410e4835906a0d9a480c24104861d5245cc7790ef61b9ca5444e5865a4be2159c32d05665d4c272890126561fec3bc877b0e1a194ca188bc3174e2fcc5f38bf50a7e04ac1c386032162551c84f42b3a6562f0c159932b27862f9a45bd37711710ace2a4932b174e0e1c2d8932b065a0acc99a86e7120d0ace995854717ba2404095854904960cb45f98461116e1c3448686ed05664a0cb58820f2102427482f9641057e3d8483b81a9033a414c81f8101030e36ca486d32b065a241e87e8a7e92034cac5b448b797862f9c5f988b717e923f619687fa91ef5a3446b48e5810e5132471c66908c235120dbc1b71c0123869388e0091bf5ae452b437987b60de41cb48c381e65702457c155077e132c74c450982aa14243f2d38100f902fe2d4870f0de9002e1158d790f6602fc004800b0fc9228e16a813e913f0cdca5648879146234a43ec72d0c261c3c3aa4845853a1ad441ac70d266e1d5c4618368905755a4339872d0c2a4e741ae93368fbb21243fc870b0256244caa184bc8fa31a5433986608f9f19cc365464387be124a307c5e1256916e619682648a1702e465680ba897f2c54018405f806a00e401d803720c63d6420d905e8003000402f895b007200dc48b8705123a0aa43e8446b8e0a1f42215c7df0e1610aa200c667297a38020ddc70513d9017e191832d2abe24d44918039007600dc48b870b0556017c166880110a201b441a87cf006a00ec01b81bb127e249c2bf84008857125c3f34405807200ec33589cc85b3467c8ca85d122d1018e395875680c3026c0c6405f807200dc4f1405d8e0e378a011c0fb054900062dc84bf000215542a98910800b4b54ae34001800215444974001800a00042aa890080032534011846b073e4bfc00089b70e1e1a2438f88d7268a174c2f988e111a61e5c46a8859109a1c0c24b96b725c2225444f852f09e226b4a04899c80032534011846b073e1a2438f92ff11ae4d142e985f311aa216441e88af080a1c3c0028035006e1894000805d0856017c4f388e30cf25024a64928d1f824294209891f24ae1abc8f2898b12d5017e42c849705b21f7202ec57700ba017c03180610c1e25d441188730faa) (q (ReplayFast.packedGroup 6 0x115c34d88db09a202f421b40a58042003c5a8882b16c21c9c40f81e10e1a1d6c3ab85f30e562da434492ed11ae4e1c4368b588043003c40f85a105c21d8c0f089d90a5e55a419186730e1a0aac38480af025200841a8875b0eae17cc38a886d03c621d422a929b0f4e224c45384971689008640f80af070e04dcab4832303c20b8400782ab0ce6029434c83ed0cc20944180929b0041029640f80af070e078400789170b6202943ad95472469029640f80af070e55a419181e105c2003c26789170b622764297835f038617ccaa380a503c6451c917857f1285070e40f85b105ee0844ab4835d06be276400781e10e6e20ac29780010d5618ec2fc80492466451c91791dd231208d41e6815f26d9029640f85b105ee0844ab4835d06be0be4057838706460784170800f122e1cdc41589d90a5e000435585f32a8e26e40f180a5228e48bc8ee918901b60f240af8231257104a640f80af070e04dc4ec9569122e0c8c0f082e1001e16c439b882b0a5e000433986ab0e1a1cbc3a1952d0ea61d5c94187a50be60d7c1a8835d024a451c917918903c602948ee815f0406542a092c47306ba204435a40af94e215a45d483e303c220ac5dd84cf122e20145e1931511ae1a2440f866d0b420b843b183070c962d0c128834304ed008643a87f910da244c2f984d4801f008409285f30ce6276440f8917001e1684170852f16aa2d5c3368b5910da190443a93c91671008609481250be6207c0f082e10042245c4ec852f2ad20c8c33980ae8253070c40b8129110220ac170881f122e003c09285f3040a2e7c59f85d916d908169c387630cda21b45d48b4317760f8c12996a8838704942f9881f03c20b84010800f122e27642979569064619cc4538547015e2cfc5a08b471ae22d0a094c1250be6207c0f082e10042245c4ec852f2ad20c8c339927b10ee229c0578b3f10da2d0a057c8930686115453681e314e10296025804912662544495868b0bae220443b886d12710086386882b2ad219cc4ec81e1103e245c007812500420d842cc8173296a577405281eb01b603cc365865511264ec43a285b12a9218ac05793cd29821cdc29780010d5615d49ba8527098a1364111820502520bd40858109216d04a615682f50252477491691f5237648ac869823102b201241de8274825304a411981c302b246f491b90d500920eec13a42f593862d5a094c1291f49070e1e1823302b20bd4406961d038653cc0258fda855b459c8ba905d231246348608049045a05641e1827585ae4f82102c205231246347c8918b2bee3fc2102d0a1040a1fc47af420582520b0c4e1909108d23f3a094d1f723f2440c806842f07f21ec2052c1730b3218a4a634021804220acab4867313b2078440f8917015e0db4a609137024a0a7c48e800f0d720294314858b0aca149c28c816903ad0086ab481e1122e2764a60882b0ce6207c057836d226e049448e82a327621d14314862b001e0cb4386858b0aea1444a9689812bca008415b4125922e04a440f85b105420844ab4913706a60d840f093cd298204948c84129905655a433989d903c2207c48b80af266e1cbc3668597253e20ea057c5b1279a530439b852f00021aac17b94eb06be0d441ae821127161b34a2c96410b2e20ec06d80f70d9e02bc092c129024a452c2d991468253425c2d9908c824b04942d981a31f6504960d18fb8815f01248c7912720ba45b48c48ff1078e08e40ab826f0fed003e33995690d32003ca75935c801f19ccab489170d325ca440f85b1279a53040f0800f0d8e0a841b08353042202bc092886720ba068c3f88f90824b44ec89382c320a102be057800f2ad21a6433986c706a60d8448b97292982207c0f08b590b620e1c9e68fb3211a068c8a3400f8ce611cc278881f05c207844ec852f2ad20c8c2f9862b0e8a1fa422a86c308f20494336800f03b20db413a82050e0e21b41c3859b10ea553436e8128840b0b8410282af18a509d62f9881f05c207844ec852f2ad20c8c15581e3040b207c17081e10e6e55a441589d90a5e0004355880517762f0c38f868914e24c541a18b4316e2094c13a41e38e120aac336886d070e21d4aa68129a53619241804125922e207c2d082e10ec62764297882b0e1a02bc1558709125a2e7c0458511172e2e6424b872501631e9c3ee40af922e2d52007c00f0fd211e4315867308e655a4a6081e1015e0d540b9899520ea26e4817805112420b5c83340af801e530482d400f93b21fa43618745103e16c4aa485f30ce655a448b86992e52530417081e10e6e20ac297800106461c340f18355001e08141568709055619b41f6866104a20c0440b881525364e1c3fe879d10da16d41618201040624e41c18385024a02bc0588129118908162f984f116b221b42cd88750dba4a6c0cb8302801f3e0c7bf815904660b0c17a880b0f721f6448a812d001e081248ac5b1070e5cc47c441e38cda11e436187450be61a641b68173137201342688921122a254c48d82af0bb251bc16181e28fd319ccab489170d325ca4a6081e10d960d841a987e8923b3b1c73f81a31c8d245e2a489d8919f00b401782b6910f0224042851890ff1a3c97689a9262a1c8c67a481f84aa187c40f8040900b27642a3870d278e55a439593b10d2e158c2b3835106a61d5c70287ce85c3201430f82552ad2) (ReplayFast.packedGroup 6 0x6c3bb86530c9e14bc9cc800f176e2f5c1c3812b07aa2e2415994310ec22dd41548723070a4a0c846908106062f14a9683150ac20b9481f8489175a52d40ce84591ec50f565db812b04aa1c242d0876305560c941c283b9a5065ac484043858e2a1cbc1818bc486eb486cb7792208693057445e4303892e1f9c42142e5a5065ac4840903f0326414a170c46105b10b7eb588a1d026a1cb478842dd8422552417b875a85b3123c3c342c983ea083a156c01b0e1a4e6414ec02116a90a6e23b84710115078e383870b1965033e5b883351709006e38687790a8e0b9416f83310e1a4e643bb864d2cd24aa400780cf03c60a6c6428255053a0b24052801b055a4d3a00dc70d06624e6400d87770c9a59a4954800f014a0ab492893cd0eb60d8c8ad81a91f890b260079263014a0ab64868461066a2dd214ec2e50e1a1ddc32683312cd2078c067829b001e0b7c9cc801b25522394a8683dd07ae1d6c1b1829d22c206a47e5429d84aa0bfc14e8fbf0352453a14ec5b3233643cc95d9065096a0a7214dc1e305ca0b7c198870d2732006c00791871f6248a401c823505365434244834907ba0f441eb83b9085a099c3ad9225243e486c1b1804b228a03940af94f700d61ecc41980c32b9e405c13e91b88537078c91483310e1a4e6400d8fb105be461c06782e50eee1934b3492a9001e4884156921b279a1d4c14d872d17ae0b742fa8254855b0fe42d98d87066a336214dc70d0eee1de43ad83630975078e06782e50e1a1ddc32683312cd24aa4007824d03c618c439696b9108a084a0f1c3e107be0f6c0f18087026a0a6a0f1c3310e1a4e6400d92211f62486c1fc81e285371c343bb864d066259a41728293019e1de49cc82fd0cc6003c17f852705350a765e1833516e10a6e88c9049224212d4156424f83523df2067c2e506621c343bb86530ca20b2412780cf2b0e0c6437686f3056a211414e83d507b60dfc14d429dab0e1d4c96e829ba8d600c2067c2e506620b2414e829b0e1a1ddc12782df2732006c3269669001e0b8417c83630d6a033c22a864312ba0f5c16c91871f2e06a489442d9a5520b647df8fcb0b66095216cc70d0ea61cb45c692a917120c0c12a8b8f0bea06a491440cf85ca0b841b183310e1a4e6400d837505ca0cc4164829d0e1a1ddc12782e10d6a0d8c17c829b05260b7c9cc801b0c9a59a49548779001e01ec1c280cf0e924f344d385e90f5a149c5c6827d238e0b641c185b31a8634742308d4c870745847e581912249033e007870d0eee1934198966905ca0a4c17082c9053a093c35a83850cc64aa43a98b930e2a1cb45c6868904aa033c1ce8b8f0bea59fc2e940cf8d120b94149870d0eee198c00787ad019e1e0446b83830bea2b3a1c2c70d0eee198c2f9861b17262e34344871f0f02235c1c1c88f0d662e3a170c2e506620b2414e829b0e1a1ddc12782df27324aa40078369106a1cb4170875b25c6190c98f83830ad201ea1c1d1992442480c15f8b5285c31cdc3a294c113060f7498f856905c201ec86f90ab24c6480c084924285931c3419887770c9a59a4329827506321bb41c1807305ee0b221c1c00f05ca0a9407f800f0e1a4e643bb864d066259a400d82e5069209d41598125070a0ce45a68383168d0e165ba8b7b070711841bacfc5244206a48ad427584ea2e4a183c083060d0d26abf950d060f022415243038e1a1de429792a9273216144378869111e49c499e8d531a42353c03b88e285cb1c343bc852705ca0cc438687770ca60c74181865306620c741b5864d2cd20c1a03dc07b1a3e351a03dc07b1a36117468a430786622e4c13a81c900b50c0e53582e58e1a1de42a382e4860343fc88f82f58d5e4492172c33106ce0dac386877705ca016c07981c91b650b96198870d0eee1934b34821285c3071498f42df86624aa410882f710610b7668083351c290ab65b88bc3066a34d434183350e4634cc68b932908c223da127c6530c9a093a13bca9d06722a0213acb3d06722daa109c2e50691081601d8039006a3e4a101c2031a96341c1998c3c8407080c60783391991080e19b8335180d078e38693990249078619a8a9a824b02945c08b6d05660cb419c8a6d2c922cfa052cb6d066a0ccc05240218042234c93d8125001e2e845cd82ab03c20c8c6558b3f14da0d0c2b48b9509124c020f0d27b05560c946558a6d167e0d0c90a4125824a0aa45b641258042235c9a288d5001e2e6c5d08b8105660cb43b092a916da095439187090f920494376872d27e22e7cb2f8b3e824b0acc5b687230e1a0cb43bb86630c9a4aa40078ba104aa1a0c46a937111ae223c9a2938703c60b8c16f8125042607842f58b9f0bea597c924833d167d078612a8927174224ac2f994f10b6a1acc3588375045603bc23281e1094e0554a0841e183c249120f1c92d0592078619f8a6c838707642c141298e5a1c3433b86130bdd049639182dc817b07d42e640af8e5a184c64c40a5974e4abc59f4021801e2e840108787174d00862b58a6c801f1c34415956903c2245c0078021014a2e7c5d393150042245cab4832303c20b842678b550556234c93d88a706022cfc1288a6d068615a413b40a58e564ec41a887568043008426782e103c255a419186731056246c5b08b5116ba1c9c05282e306a20d74092840727622d5c59c8b6907c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x343409587dd0e523a243d341f9824a016ca07870d0eea19ec01095cb03f2084e9f1825483f3006c19680ce824b016c00d83510e1a1dd43269669065a049429f863a824b006c38687750cf60cb45c0870d0eea19ec052805b85ee006ca078211143a1c343ba867b0042572c1a8835f1f0e59ccb208cbd0192095402d853f0a7219043a885d7024a59aa02dc00f00360cb4a07870d0eea19ec02e835106ba0d7c50e82f70422193401084950dd6572c7c38cbd295e016cb3980c904aa02e401389012c820b8c14e859f0ea217ac2eb8b810ec604946b48c8f19b6305c6c48dff2d1d049617a8195257d03268a49095031e444a010c01b06a21c343ba864d0cf6193c50e835f05f2017419680210e921d4437a8125017207e428c83d30bd203247c341f980361c343ba832d0c9e00843a486510dea049414d8555147d0496013843681931c343ba864f00421d2437a801b06a21934329835d05ee0324144801b065a0d4438687750c9a59a4065c21304e903260fc82208043006c1a8870d0eea19ec3288a1d06be00847c396730a590086007805d05ee0be400d835106ba0d7c3868775281e008432787470dea0cb446781250cf61934b348653056e0324acb80bb08d20a240fc8c408193003c00d832d00ba0bdc17c835106ba0d7c38687750c9a59a401087470c9e503c37a88cf024a19ec328861b2d721ad40649415075e14b4ae2843f2ce60412064c05b019603242ba42b78e1a1dd432786f50ca619443268203051207e415b829b823e14b2092c7470c9a167c1ef93fb2d720e8414d80f7075e016ca0a402180361c343ba867b065a1d4c396839b024a00842688649814a2e02268c0210e1a006c1a887750c9a59a450e832d0c7614fcb8d40218e1a006c1a887750cf628741af802109a23e1c320d6410b3e2eda268c53f2461008638687750cf6006c50e835f06a200842cf96411f0d00860108c74824b1c343a9872d0736006c1a8812509a214d492344d18aee006c1a8870d0eea1934b3482f7281e084433d832d001e2f0c2fc8b85177a134412a45f9804231c2092c70d0eea19ec092870d0ea61cb41cd8a1d0bf2006c1a8870d0eea1934b34832d0c77033c5e145f98a625c6a234c01b06a21c343ba864d2cd219ec1af82f9065a536429a8539178611a468b439b80360d4438687750c9a59a433d8653281e28741af835d05f20bdc196839b0732020c1eb802f0176167c11082890bf218ec320853929b1190638687750cf6049231dc01b06be28741a88f868bf3080c7c345ef85560abc62e45d7a47a46342d9922c8ba700ac09845c58e461c7c3908cf48b2f15fc88f45719792101c5a2455996722d845a8840716a51266155849889ab15fc85544cf85ae147a253d05b209206447b543d5a23e0e3e0c790aa859b44fc902857f240501762a782cd094e15c41ea83f300ba1cbc00d832d001e1c342678351071e0ee45e18bb707e64a0c5de8255019e13469c484ba899f129c2b8805d178601745db805d001e2ef439793370be60b341ea805d097754fc44b927128aa2dc2166c05d059a006a1c7c677071d129e02e8a7087ab0f54aaf854f057903d607980f506d911de1f284738d3e114a238c337151511a619b952a83f707ec1328437804a0ada1eac05d2abe31c21dcc2112a920bdc99b438f893e1cbc38685c5017a02fa1c2ca1d0ead0ab6095870b0e1a4cdc3a982e309e25aba02ec38500ba04ac156872f0e1a0c569e382550e1a4a0c15e8387026e0c521c2c2ad04aa0174397801b065a0c8c386854b271a143494185f30eae0b8c1a88a1d0ab20e145b58b81055221b443d88f8870b04ac2d0870b0ec60aac48987ff0ff24e1c4368ba716da02943919093211a129c3d342ad8e5e006c196870d0b5219dc2e293c705590b9619a8e16857b049401042adaa5a02f64679105072602f202ec56514cd006e007870d0ef21ddc9cc92a90c9e151c12a82ad00ba2d745ac8b63070e118400d872f25065ac48519251243659040d78fbe80371c343bc8547055a4aa412a805d16b20e1c383800f16c62d7400d852f16b613cc24b929916a2166c42487290be617d4938885516c24bbc1c78b6880bb0b9438687790a8e0ab400d87770cc614bc007805d177a118415e856317860e142f98ca5112e49c4977872316e10e16397875309e20b6215ec05d057a0b9438687790a8e0ab40078bbd08c24aa412a87090b42006c2978bb516e20e141dc8bc30ad629c21dcc7290ec24bbc16c88d509e24dc4452875b099252121c2c70d0ef201745da8b710e520b942a382ad001e2ef4230801b0eee198c2f98a710ad654f45e142bd85522dc202ec2e525520954384870d0ef2151c156801b0eee193c2979399001e0e1c09583d5070a017436e86d7055213044278849270e49c445882bd07721cac5bf92ef16f50e1638687790a8e0ab495482550ec21d8c159843680bb0f54095870d0ef2151c15692a904aa0e1c384801b0eee193c2979399001e11a41c285a10e2a1cb41818bc91796503402e446987aa04ac38687790a8e0ab49548255070e0b9438485a10eee193c2979399056610dc19283b90e2a1cac1818bd0886f2e1c5c98e2b0ace2e0a1eac12b0e1a1de42a382ad255209541c387770c9e4e643978385a5060c56b5890a285cb4aa412a87090b421c343bc8547055a) (ReplayFast.packedGroup 6 0x4ca6093c70aa64a0c94f8519017616ec34e807b053a26ac4884095ad2e154c2b383af0a32170c2dd811f0d3a4fb4a0b4013812a0004010872b280a4cdc3868757255e017400d832d001e004c03d40958002154c386805b06620004395940f0eea0ee433d834700421d5ca60933700ba003c94f85f90c862edc29c8aff08c242a48cb920105862d6203dc72b0e1a1dcc2c585190b86148c29286f500ef07ec330401380420004395805b068e006c00993370be64abc191869d15162adc67f8817268a176457e405b8042000439594050e1a1d5c957805d001e59a43268cf30b164a7c28c808502e647ea009c01b065a2e1400d832d16a60084000872b00361c343ab94c100ba0cb4007812b278e154c2b5856717124a7ca5f848900f614d405d90a920aa3d8c0c885272081000600d832d00022e4caaf80950002006c19680130a7e2e02009c00f00360cb404a80b10002557c0098b8102560292009c00100360cb402d809501621c2c095807700262e2203bc01b065a000402e8b8680031c34000854b01620254095805d00360cb40078077173214fc052c70d0a96151cb508775281e0e643278255019e523203bc00100ee4f6c12a407780ee1c8404a8497000202c4155876302561c2c3e488d503c61c342a58551172a02944d441e38b4214fc1c3830280ef1c34000854b01620aac3b1809502561c2c02d802100ba2f445d384970cd214fc9ed82550b420e1c18184c10e2a213c99b93872545000602e800117a2025424b800101620aac3b1812b0e1600843868bdd0a6a13cc9898849278e0af40f187150e4a4cdc5f685f310fa01dc12a41e38f4e51f42d1825510fa2fb2000c0b105561d8c04a812b0e16016c0108001092e1c8400981f9114a23540f141f98b42168c12a887d17a9078e5ba8335135229d42b48bac802714d4700947f2625000639b801b03c6503c297802110fa00042d880b1012a04ac385805b00ba0c8c49e8bc90b462dcc009945483c702c404a812b00ba006c191800f0e1a0c5438a86e90eca033c5b98b4514e60cd41a1909881631c34058854b16aa01745ad801b065a078c0588555153d078e010809516d21c8424b853f01621d845a882af0a8e503c12a85a10e0e22b43d484f1270e37d43ad40b180b6017404a8b69016214fc5ae846116b604a6279848f1c0102c638693c716a9025602d80950cca2f0c0588bb70aaa29c2067d4c105bd02c600d832d019e2dc45c283230e1a146c40c88d314e21e6c41c927b28c24f1c2b48b97185e2ea204ac01b065a2e1402d80210e1a2dc412a8bc3281e0cd429793c70a8e2e5c5db84bb08c217cc9e882d880ef14fc2cd405b80b6003c5bd405b80360cb40078b8f001e2d8c007805d1796003c5f98729001e006c1918021065a518c5de84970e160cd4adf88d300b64c545f4405b8e521c2c24b87630e1a1cb443e93370be609542d087a7278e21d44368ba08043017400d8323001e0b8c1a880210ee6016c04a80b10252078c03b8b6283c7003c04a8bbc80ef244c3fc8bcb0e160abc24b872900ed04a66768cf718b6244c40088510fbe151c68140b1a55e4d4405881258ad62afa058cdff0162377c6218cb51226562467f40b1855e1d8c2d18407185230c45ff8913092e1c2ca2d409580b61d8c00d80210ee614bc50e835105c60174191870d012a049438582ab02524abc395935101622dcc5bc8913092e5aca058c571092e1ca40588b4b09521f72058c2ab0e161d8c2d180b0825304a45bf8b73122623843fc412982520b945e8412985561c2c24b872900ee1fe448940778ec64a6c3d385a10c8e168c12a92e500ee2fb2092c09500b60084297801b06a20b8c02e832d06461c345a88b5b024a2da419a8547278e2d7414e84f305c1049695793510ab102be2b58a80812b016c00d835105c60c8c04a8b7117864abc9a88b43080e2eea04ac01b065a033c010801b06a2003c3868547278e2edc2fc8461247e22fc53840778e1a01da02dc01b065a016c5c240778c2602bc987928d0d3e509202dc0210a5e006c50e835105c60174196832300b64abc395966926a2516433f86a316a62e1c095870b171a125c392807716d612645c18215073e39d4aed4077892e300c60682a911f20ab43ff85f32d59016e00d80210a5e0174196800f00ee016c6368c6518d22384434854718ce1184947405b80ee0fcc02d82e300ba006c1968323001e1c2c0928761012a35346658d3f28c604a4391849711f2315c5c6412580420b8c02e801b065a0c8c6a0849b11f2200442887df0a8e352a04ac2e300ba006c1968323024a331c15488f9012a1fe2092c01b143a0b8c19683230932049203bc01b065a017403b82e30646078c6a0849b1a4223e4aef88011a9621443ef41e380ba006c196870d03c64f1c68c41e380362874171832d06461c3409293c70b4d049639084970ec204ac38588f90ff23a3c3d340778e1a4f1c62f405b801e006c196805d0042016c38693c71701016e2978b93170e2e3c5b58b530ec2125c39082a90e0e168445687a709e221d403b886c8043016c00d870d0eea19ec1968649024a016ca07870d0eea19ec01095cb00360d443269669065a078c5c98213019d078e092940f0e1a1dd433d80212b961bac24a801b06a21934b348a1d00ba07e45e193e303c617bc3b18cb31bfa)) (q (ReplayFast.packedGroup 6 0x6e00d87078d564a7c2b395588037145c95788870ad6517c000929f299a52fc00d95fb02ea1ad409a941f04460e3c1ab835d0ace1c1c3ff8801213240cc16d906a9003063c0d2910e8fff4514878819920b5006e28b92af253e221c35582a50ad652fc1b6878d0ace145c39588870f3a53042b594bf255e1ffc94f801b071e0f8495b8029004e5754af39417259905660a7815921991ffe2b594bf0eef530425344a3a512108cb7084a307b251221c7c74506020e3c0c787768ff30ab41cc47898dc61bc437787888f633d1c76b81951d7510de07584368e8707ec3a187b08fcf07ec0c781a7224507ee0fd90f0894f129c3f3939e8fe3065c0cc8fb08fd3411c0d78f7a8fcf129c0c781a31ef9133e87290c90d5e437a24ac4cf0929054e8f391cd2406437c0a990228fbb45a483591c52366431c3ecc2c3007d054e070815300151f2616d82d723fd190686b90c705a64332249c3450549006e2a986410a2e124c00d854c892753042b3856b0d564a7c24987c90a3a17e23e4c5930ad652fa334c669042645123d8d2270326448a325c6690c96450a021c0fb00851ea6123942c8c8319043d447ad9f423f2c3578fc48f4f1e9c83847a98aa6145a3d3d0b50d5e42aa320d4c10c811e9693091eb0d5e499a320c5530ace1902249c3dd09251e7635585ab0b52557474946418c821d96000854c8c8315ac3ce851d0d5612242fcc5f90c821d922fcd1590bf241523cec72b00b60f841aa835f0eaa1e3c37286570a591e1e124942c85cb49041724777a0e21abc85a4765a23a42a40c791588e93567c7414641834e065482043d587aa456a1fac74722710b96172915e871f0c041c78744852b0fd414a864123bd1d1e838818f21fd1d1695f91388e87069c0d6819520751cb6a1c95188e4f054c23440938ca6024a38fd6550d9d1c56211802907d637a2386c5e90e0d1c261f580aa8e0f2aec561866d956a2ae41a58ab68cd319a43368fad0322442a334c193035a19a236fd10d2112065c7d746dd831e068c7ba46cf8c9e196c21046a58c9e196c214469f8cba38b2320c273234517e60cd90ec8a3b169c2fc845915d111a616b800a88cb011c234445b810601fc28e42e9a83e1904174431588b6119457442e5915641140c88f6685c30c5417082e52dd640d234ecf71034640e2344c3250656333a2c4c41d0982199c2c4876c8cef4ea471e964d1c6e063c71d466d835606547b9466983523de2325cf8d033a43ba324cf8b036245621fac3f50529191e526807a8c873d8c0d590a88c835a741d7802f043918ee36f8daf0dbe11646bd461b944602da2fec63b0bfa186c7ab81b520b118ee31d81a9034a06b47b3463b9c5e069c0d58f5c8c3706cc6008f8c8bfb3e14600904e8ae3180c2fe8d8089a313442b843d387a60ed2304c1971f15041608295e28147009c05189a0864f0ad4018430397f611745fe42c594d60c9c53e42c186062f6215fc2bf058a420c1619184857f0b1416082bf20c118163338ba4883b389c20e8e1e858b45e483c82c523e117fe01b803b006a3d82234c04b08d115c62b8902b02a641322fcc5a715b5137e355972f08ba137a2f7c037007200d47ac45d98bb22c8c2fe8b1e8bd7181430485ff1c3917a62f491f921aa0b5c8de45e98bd2432c16990c28bd30b5416d91ac8ae73abc2b995a28bb3180c94a45d78ca64e422e0c237045644aa022c0470089133e07584ce8b771a949fa4495892a133a268c15709a1125607784948abf08cc11d91708187157c3d780c2808b01240228fd88b630734277459b81d2037481144c189822f622b8c15902ae053c85d421783da085a25dc4bb1fd203747c045598ab2166c2b845a788c2117456b459b81d2038c7a545719f1603747f5455981ca03b406f8f4e853b0adc14e4519a172437c7ee960921b913460ae8151205903c602680f10115133e89994d3200513062fe8e0c8977039406f8f4c89531714976449ba76a1c04a6b449982a640ca0adc15702b512560708fea8827104cae9448f8c0617d45f54469808a3f6a21bc0e101ce3d2a0b1c04702c5056e0ad814f217910960a8815f206110560258a34880f09b41388fcc87ff19d465d43fb8e1e4a321fcc03b28210ee6327865b08490e861d091d5046245f21d0c233046e45ba1cdc39b074208e411591b087430e6c8d0822f23ad0e6e116823b046e46921ccd1b304564762177c58d082a239201fc14f05aa00fcaf682ee869b2acc19c8a86862b0b840d488a886072fbc230845d1ab90bd639a84ee85cb06640ce8f5685c343a41a6400b84de002a0e3c1c729650b7e16f82e11f920fdc7df42e187f20fec92942dfa4a23f141fe926085b3402c21791e4857b3d4c2178fc0856f3f5421790a4855b08cc11b9172853b41f47ea9049206641ac0a984ce8537206c7d0427591363522134c68b2a81051e0a381d68427457c0da8f8e83f7457c0cd905a83f319a4447883707fe34f435841e38e16526a067c17102020e82058c6f104d100560268014814b07cc1044095821a0f24a3693470a1101ee32d865508a501762e0820a80b705cc28c40218ebe54ca009c9611859003e55f82e717dd0006386801b065a0084000872b280a003c2d48677281e4f1c05e9428801f1c34007801b065a017400092af0e5600843ab9337280a016c1a380950662) (ReplayFast.packedGroup 6 0x2c35585610ac61b4c18a86a9031e1e5413390b9220e43e487987e1042d04160c6809b02090fee39780090e960c4431386790946106c2e6942d2a590c4625194c1071504160c680a10209063608f818d062254b21c5c527094d0026355838b001224521c5c56509460e2c48b94c10a4e0e3a1cdc19706010e2e2b284a30f5a0024af087a10a4e22f2117c4f12bc2252c9db80d701a611742c0825f10de198444786630cf217646a440098d561444004822f124e15bc9c2422f801208bc3d68565122d0036450800d0f8908be25194c10f4e065c293830082a30d7c3aa40d58a2203cc2b281ea80131374004404b80961e7c035882710660352060c23504760e6c105916a800f01543d180070f2a1ecc41680c11262407a06ac37307160e92059d0a503463f02004c4a32982143c35584c500121d1485f89990eca103c23a80471f1e416c8b09139229e053c450823901ce4f7a004c0d509461aac3b2850f133253041178009102e41c2004c50f298213143558999001221147e5400981d6054402386ab1332103c2ff83f304720fec7b590a3078e1e7c3ca87ab0f7e04ec00480b287f7054402388a103461f14b0f8fbe845f530445440d5a9821e9c01b84cf02a2011c26288a10f8a1efc1fd91e723da03b41e5879501aa08bc8b9823d234d0fee26784c5094653043d388a10f8a00dc0a880eb1076133c023841524c61d9420d841f07f64954b0e823704624824ab9919e882b08e43578415265e495c1e387e7083657ca45ec8bd0e89128e35584a3126a3a4cae6813707021b3c74f8f472672539cac08c93105524d62518565128a16a42d586ab0bb2325a294c4d91e61128e2518529126a0f84b08494d9f8a06c48554935926a128c4a695e12775253629484a32c8a05bc0fd493d8a3a054a49ac529094659140b7882a922f03e43d0488b91160db2428c447122d14a625185652bc21e8449a852909461d143d2893d02de214249ec7450f4a5784b1a88508a5324d425195e10aca1e84294493589461aac48ac5612ab5215624f9288900b201421144a3894621543a585110aca3412251c93d10aa1d441b6874b00022514288872f0a1e15942628c9303d603e407994c10c12127c251893505be25347e48915204d21564a287a5127a0004649836d143a21524a6d0b31142438a49ec355128a1cbc2b2849f298221543a581fb127a20aa4a5cbd910ba2be224dc66b0935228e0a888a28e33059438c49498cce3522349c2330d2520c60a7951a8fa30474418469f8caa1a7a2afc2370abd10960b58dba82af055c21245c78ce6171a345c5ab0fa10f9e1f39746848f091c10444338d1610ca15cc7050571251e39a899e927336d422c8d7e8947128c38a8938928b158428786ab2a12249c4a14835acf60c34a9d883492875304415493f832a0644727493d8dea047c4184939823e520c0c64935a59e5a64a41843a9267144468244d789ae4a22497cc95277524b633d866092571c3c3138754924f0f74491c1010921075e26e81d692432f644a38dd4923f5604415491da3c2432416a91d8922f03dcaac49158f821eacb834911a2723fbc070800a8fcf49543f391e2921b42cc90391eb21c6491c891919d02160b0c4e345438a862b8429f8b02900b503c1ec8805279922fe4bb88bf1aaa0ccc68948bf92ee312a2b8c571117d1f5e3eb81de9203199cb8648f7a8720c82471d6330bf9106620c86d283c32a140f08a828bcf179c7694649a9aa57ac7b746438c86192482a46438c86068c0d38fc2864f0cbc130832691c300dc4d748cfa8720c72462d55122be3f240c89122917f362c6c248bd83220c0241cc3e12b0a18b2383c7071072416a383c1a70e0d21d607180ef2015054e43a815291631eb43d381b10f49123e247825491572bcc5788ddb15d9087e10f9144907720ec3a248a99eda068c81948a7846608b48b44881a53e0a9225dc001065d10de21b84ba90f706a40d28f6a90ef0cbc1b745438a86150456c46dd82ae0544819469d8d3a06440c78f5a8c13448c85981971f910ba617490410dba43b2174c2e90dba06447b142e98c12415200dc2e92b02006a43ad0df239a0b5c9014869814a1982433c1d106d521563d2874510a3069c3d34845834642d2174c55305d2145a41dc7ad03461e9a174c55305d120e60d6908a8e0f06cc8a242e98e0e0ba241ace2106d90ba600d82e9253e4eea174c01b0a4e0ba41f0805b10574904b7f481981d203bc0718f4c902f068c7d0400ba2723fbc40590bf001644c2174c01b0a4e15ac40c881706824a7c174872b00361c7c03088390e1e047a40cd29f05d2539c00d4817a53e533417488170e56006c3c78527105641bc1ec86b50e1b58cc1b642e98ad61cac00d852705d22064b708423068219e441a42e98036149c40b82e90a520d4c2fe45298e8a1eb40d587a485d31cac44392af0ace0ba400d94f9044615ac00088170f1e1954294874f0e1914a6294811f0dea20ec9f7484395f22c6c29e8ada907714ac293967b0bf920e604d861b106b5a5c81b483181360c440c6482ba53e539a40fd15b10373f140d190aa90331e3c2939502902f006c0e094be8e1b1474386480ba27e42fc16b91308b774d442dd47e78d5e49420fdc7e703f642cc0ca9048900b108c33d940f084e0f9c1cb401b8aa6006a3ffc1f70439))) (q (q (ReplayFast.packedGroup 6 0x1534293832106a60d5436584170ced00560eb872f00ce1b8c13d87550c561b6432a865d0c9e144428785650ac6090c365801505164e141a7836c84f71d44b0d41d78012159453c406783ae019c288850f0aca09ec47f898084f715940eb80091631097e13d8452845f4d24a4941d78a1e1444033825f0002019c2b280090a22143c19194c103ae15848478b2f15fe14cc2788b2f15fe2aa4577822f0256136415b427d9956299212fc565048723ac4c041d79212262a07acacf066e2a52036c53b28d1019e2b1800101ea12ec036854d03ae143c39780f5097601b403394c10a221d2c3a8954900021534397849f0aca54b4a418d0506120db4649890c83af1b34653849f106a14b20e1c27126bd01b625d80f504861b34653825f01ea090c3c8867f0d9a120c33a81d700da070c9ce85110e5e143c2978565270a0c8c13e86f70e9e1dac1b688c1066249c498a92ed0e4633aa13ec75511f61ad2121c4bb0e961d4407a861f0be601b40e186750e5e0c8c1f485652a5a0c241b687a128ba0e0424d8afa838715940008b0280db03d425d806d0d9a329c12f80f500da1e4433f86cd0906115433a8243273a075c288850f064613c4297840f0aca220c9c2827d118249c40e1828106da23fc35a428186624c5497687231a01070e191822e80db0c8c25d824301ea187c13e88c124e2231c42684f10e5e075c3a587510cea15040e18703110a0fa42b2952d1f6e0c2460d836d0f4251741c0806d097204ac36a827725d909f62a0897304a9070e2a0832329be232c3cd952d0612070a12fc83510a9090e0008c388387070c1b6422fa846537a033c70f0ce2019cae1892a83af159453f41b98cd609520bac02710b50416a5a8fc881eb0004004832309e203d425d8175037207646498bd7020a2ef20dccbd70372159457f41b9a9be159446388c1157e1ff4938931b15522a540dc833d2db106e615488f882eb002400081b8820b5104a6f40f580123682055cadd08ae2bba033c0410e1e220ca1694368097187c3fa89b8801300240338edd0b5216ac355835d06c20d4c6888c970bd602ac09b803b0b5216ac35584c51dc63c4c76b8c971e7208d40ae809909821184025852881571aac688810510a21a7a033c56101ea136c03380090d560004955810480cf03d4a60817500ce00241b08001015658cc26b91368157503c27888050c861aac16080ab263218ea0bac0f5298200241b080670a92159489b8174834740dc83741758a3a207a09dc4c108c215c2055c0ab127211746af40f58ac203d2082c307019a148207ac00901ea44dc1b0854d128503d6004835306ba041407a817507c2143cb1c8565211e135c140827d194614bc09d41758012019c082804d0aca4cec84794e5050209f44c585110e2a14bc26d84d90be204ee278822f115504162b18067020a143c1ec800906a60d84191813b2c66149c211413b83ae53040ba83d4820b158c0048361020a58cc293891e820b002426e836106a6136c2b284d906ba019c1498323098a2154a60852f07aa0c5409d80fb277a00740ba851100860414197413b89a211942ac81a327422bcc57a88f515ca1a7409d87030d064bd43ca41a3a832206c15b81a3057905d64a5845d15e62bd44808af082a3199c97983b2820b1b9c47b40678d5600241ee856109d9017e341868116590026004806700be16a42d58001091e3d22033c4a300121ba402f8e9307ba5304355899928f216a42d586e30a5e0c8c2788f491ca6019c2c481511dad019e0d18e9080bf1aac00496550dc6193c2d5883914221ba4378800100be10d4197405f8d56128c00496550dc6193c2d588390002153435580092caa0f842e195cd1422022c02f9635020a0ee202fc4a3001259543558a110b56215cae683e10b86022c2b287a109ba1bbc378852f024205d41dc80670c8e017a0bac3e114221ba44cc88510f1103c616191728157118449c4093a6fe09b413890008013128c2938008807f47648649071007e4782004c4a3001203c40b996450e5e1d2ca6086ab012615943d0891700de03ccacb800106aa153424f83e90ac654b426c83e702d20c9c055826304be032a049c00901e205ccb228001012505a684c8fbb032e445206ac29b20e1024e25180f1001205ccb22874b0a9a03542b29385122e0d5424f83e9154e13643d0809307021d4443e85f3064629f424d8254812701bc049837f0e120c9a078c0f10a4e128a02fc055092a134426282270492090c02f815312220c543ca84d9027503c614e80f12bc202ec078829d09465784355800907c259140428635083e266473d81692a3a12540ba814d09b21b4c1ea85dd061d0c465ec885d1ac50a7600483e101e239ec253413b8dba1ebc3df8519027622840869048831b0dcc1dd83a481e315940788765094503c625185270d5603c400483e1094626643bb41058ac253f2078c0090e96144439783e1031a0414004874b0a223414000818d00120f84288877701e21254251874b29821d4426883fb0d5618c455384d907aa0a74187c00b042e1d1a14ec5dd065e0c3ca8c4217882a0a720c6c0090e9624cc004872f0e960c4410b809b0319085e2518311083e0024a60875109a214bc124805f0486187411380812a3a12540a984d9042e0a7220ac18f2172441c7f2846921f1085e0a98055092a) (ReplayFast.packedGroup 6 0x6163ef947b0309211637f89069077319402c8c5490731c5c37c81ee906b19cc27c88db112617cc22a88b724e920ce1948b52903f14d429c8c70885f2fbc648842f18f9206e29a85391add205e3b18d930b4a35ba40acf3f0b492016a5a850b03f5051eb3994b5028d1f563ea8bce8f331fd43cc8c6a8feb0c941958b908fcf2fdc1958b688c13566c30440f181e247621bec37d076d130e16a84c28fc302e405d9641226e5ca40148027010602043668695220a18ca2fed5950bf91f5e24b88e88fab0cac5ad442788fe19d421342b9ac621d6a154c2a90cde0ae23e9d4a1292a2e8a0a3c0b901765474012807f028d07e622c81f88f970b1c62847b3a28a3ec40c8910e8f5b3f2491381af21651eae7dd92470362426220ec41d1c451e661928b668e7b1be439e416782ce54823c4ccdd1b511df66fb879929411de617188f88b4b0aac2d247778116260430c476b8e1e1d4a3a5c55503bd086e350821b0be116960959758893b169424e88a483bf15ac0ef4247830e091a3a2c6ed0ead077e0ef8bdc848f0cfc196831b0dce4cd2020c61f0082091c3ad41df83be2f142b48bdb16ba2eb45db92ff0f325d2a219c39f08651ca6a86962f06d900863828020814f029cb90440b81764adc2b79519081619d404f84208e4f56ac7624715a11645140c7910e8e130cbc3a14217804e4b64146400b842e002a383d36b227117767d885dd244d136e38384db244d1c061f495bc8dbb03ecb2746d986021d140c887ac8abf3eec8f080e70abd1b4e0708726818f4b6406346518ca2195c36246a98dca1bac3aa455fa3c2435c80e91ff0e4e47121eecfa320e6065c880405b87ba016a060c55f018245fc11891d68d3f1cb405d469d87c2016a1cdc7a707361eb2344c6510cae0fa4b4446819b2a13f46d4451f81ba147a325d15d08eb11d4890464382ae056c82b463b845a08dc8d343b38766514c57f40c184720302315c9910a59189e31384fd24fd189e4388dea8c43366c27c8d94896712cc3104491810e01fc24846239a6e13e469846219ac213f46bb45a78b4e13f42798c9c8b4f322c27c8c908157169c05543a5874a2a5a2cbc59721e118767c7857f1f89175e2eb91208bd7482c12a40978c46188404540918122025c7a945d7a44a066485745c5812e3b7a162c2c514cd12ce27c84f31ad511d60c88fc6886b55ec244441985aa25620c1c1cf0b5e16b499c87db0306106421a813707021b8c327877d0d4a17942c483bb15f110d6371864f0efa12bc2f58f188833114c0e743bb883251d20e7c3bb039e077e00081d597b2074642e8bb6839f0eec2e281cf12fa0744a8e864a83a316248a1922302be442c80980df03be1f4c3d794d5125210b4133857503a20754101921083a3442c8a1901301be057c0ef87d30f5e535421689290faa218c3e587bf012e3c6c78b90cf021a22bc09c93cf02fe48741578cff0e521324a12881512424864452873709664de20e7c3bb03a2073c53a41d18b8a0eec30e843503a207342c492232286433c809921102be037c0ef87d30faa1ebc43188af243a080c13380c508ea10b4b3996332d0250942eb906f051918761dd8a748bff5a9c5ed45eb96360ca456645c58b8a0eec2579289094a25f449087432a6a0be409845c58b8a084ca8345dd835645121b2c0cd06c91716b1983bb10ce4cc457c44af895e35f429f8dd28b132d749be8bda8833485c25684b12101040e081841880070b54001453382aa14ca2b7c0fd083114ce0b090ba81d703ac89a8fed227a42f4393912e88331064b204531a4ca438c265925c887b132c00643bb877614c421e83c7099e14b437287788a630f1c1dd843d099e14b437286eb0e864fac043807f11ca12442b484450a32192c294c53b0a6a2c0a28cce7d256d0eee1e396810776084e10981a9035a3f2226dc70722be069485944d98cf65b8226bcc85171d0cd619a8b30899f0fa41f6848889831a2462644b981fa539a251c5c50f010cd655f8335159d03d607a8b30893719ec1cb842884d714cc13540eb893603ac06f9004893744d40708fec891f123c27e84f31865123e61584f9184511e638187010e0a323221ec3c708f210d421e846f0ae910f623c843d12f9120e12e833d1ad911e61e384790906123c944448388f211bc2ba81d106d2120c09793bb0bf911e624d83e708f204d43a1449b88f20fb4296848f894a04cc3a1447988f20f9c95d96410bf911e623c94e70d3215a42fe812f02220dbc360975488eb3eb4492901288d31be4a484327864e2cca229cf471e8215ec76b443dab2a59cc2fe4435830e25f2217c4610a6204a2211c84b0b01105670c8dcb080f13e42798dec87770eec91343c7878e55121fec9b90ea50fee241847d01150f9e0438dc8878f53ec8ae857922b5012e314804a877748942bd914487732cd456a8ac500b22c121d2ca8b15060164542437f8ca2195c3654327a63a2b4a12fc69908de097c4424315a88637da187d4f50d950a6614c80eb0fad0af66c784571b7d0ade34c87ce84df09bc13682711fbd09be7f0826f21e90a76203906704de3f3a14dc2c316a90a0633c967484f704dc1fe83f71c95090e32a864f261a1b120ebc0f70879019e09b83c707763cba003c3bb085e001a00ac00103ae019c00a8565048623ac3ed4243a982195432e86f10c9e)) (q (ReplayFast.packedGroup 6 0x566c0998135223e456c012807f032202dc30e40138e6e04a401e856902f6169c6458c81193614d400982b3107505ee2b587370aee145c094803d0ad205ec6ca8da70d02060492f84611ab215240c388dc830315dc2488489026a152446e417b8e6e15dc28b8129007a06040bd845d0a92061c46e8dc483031cdc2bb8517025200f42b481810a92061c46e8bb483031cdc2bb8517091205f492f84fd082a380c259868f1bee0f8c46b888f03f232a46e1417d8a7214d46b0417b88ba35d2094c03d025205ec0008b64825300f4000874b0aee145c27c817b025215ac0c0881f02fa115c63f8c711bee0c5424b86fd11aa49942939751224105f601e874b09f205ec2b4817d0aee0f9c09a881f0002145cb208185a4ca42bc7e38527032e44820bec0010aee509a0bdc56b007a00043a58185025205f45f7845d000205ec5df417d807a00043a585770a2e0614094856902fa06dc2a4818711ba2f0a0dbc4f90aee122492f845d057905f638d874b09f200f400085770a2e06140948df711aa213443c87df108a05f42a481871bee235443c884511b21e6c0db84550b02161c0ca81ab034e3d94b409042836f15240c38ced08ba004c6ee81a7214d05f627c817d19a5061601e8247007a00043a581290aee15a40c28181036e07740ed87df109249c410081ff1bee2e8a100ce2b04a907fe6c38d210b42205a0edc00117862efc27c817d03b6345a0eec6950ce61844aa78711272e0f5c94641db8dfe1c6c41a81da836f14e440d85351ad6345c1638cd2830b00f4000874b0aee145c0948185035206dc5f587df109249c4427883d1bee18bc6c641b79bc237946b384f902f9061601e867300021d2c0948725073e06140c081b703ba101c31184b3105e53744ed848e83bb1c941cf81850002077469b8d3b02fa345a0eec725073e0614339800103ba37b46b5882f29ba276c61541dd8e4a0e7c0c286ff106a076c4b28bc283b735bc4178c12836f14bc29c940f096635ac37d8d64830300f4000874b0aee145c0d441298ad6060401e8569025200046448c870f963182094c74b007a00042bb8517025206a62a483e9030e4f1c37292892c460f1cb40882a830f565409984a5251104a62b4874b007a00040c385770a2e04a46af8d5d1aae34543b08535102904a62b4803d0e9600040c385770a2e14e409481a90e161f7c424885324e2200c0db871b03b61d8441a8f3f0f02169499641db8e36125c697876305560c942d288ad2866168c6dc81ff0b8e36f20dbc7df10a6200c42492710256370469687610e42227c1558913183e10ac1718343053e5d6c74241a98002367c6918d9b0e4220bc37f88351831061e2798620825314e42bb8517091204a46df949717de36646958761102904a62bb851708c2061c094862124bd061e203925e83030cfc01e832d21fa4a5c97e417b8a6a13cc2114147a39a00448e5403d8ad600f45ad803d16ce00f42b4874b028e2d5c0bd818125fe234c3cb88330351060697f88d30f2e0cfc29d943b030e09840d48323030243f4a35825512361b9c25f41a9a9be2d620bdc03d16d1051e2b4874b007a051c0d481b725fe235c46988d9106e1e5c3cd817b16a906de63f8cbf0df214da0d4c53b0ebe32244c4898d18de321c390866f27961be427c8469118e2304a1a85810b06216443c927108c6117c0ed92750e824cf411d84e30f2a0b3c16a882d093a0e8c26941478e9614ec5ab8b6925fe235c46988d9106e1e5c3cd943b02f631dc0a386711106187ca128c4f2716096c5fc862518f1051e3a58b5716d24bfc46b883711a61e5c46c879b02f6223c29d85770912051c63d8c5f065210020bdc53b0cde05ea0a3c53b067e061c0a3948b0ece1db437b832317e243f40c086ed05d105ee201949503524a4a01ec569007a05ec0db874b1b56382c7038df711aa21e470386ff0c4e241c67d41b78ad200f40bd81b683771e2469241b78e9606dc03688c124e22eac6fb8bcc836f1c140368e09118e21e42bb8415120e33f20bdc5690e96212c0bd803d17664bfc46a884d0fbe37ac37f92ff11aa21e427c8907109a1f7c677417d8a7225920bdc03d0ad21d2c3af853b0e0a0cac1178721036e50d403688c711821ff443c927125364bfc99e87810f0a1914348833b059613e493a8741120e160c2c082eb05da07741e58cc5055606ec182849d02f605f40c7846b136a01ac3cf888d0f26080430542cb9a5a0b2c672433b8e0a01b4463887911924e1c29d82fd176213e493a8741120e160c2c082eb05da0cec0ee83cb103a208c3058405136a1e8a117c74b007a01b4463884d0fbe21e43828ded09f2241c67841e3866e08bc655403d8ad221442c28bcf0ad221442c285690e9614eca3488c124e22eac34784a30ad21d2c29d9469118249c45d5868f0f021c8c464883d03c6096c1ce803d186e33520f1c74b0a7651a446092710d1e1e0439186d70daa4cf446387fd109a2324447873706561c1429d8ce7025612f40f1943311f213ec27f823305e6203443985b3129233da2d9c5b30c19161642d88570e964bfc46a884d0fbe2f02174c68f08ba181461686b10b0a13c42f981d90eb24fcc174485b9766215e3a5806d118e230442692710fbe4bfc5d4462f8c5e2fb2428cbd11097212c5fb442388461f7a425c74b00da231c42687df1785) (ReplayFast.packedGroup 6 0x18400f85270ac21a641a193bb2d020a3c3e7832f039d0d0e293813707020ffca7384b9295e020c51b807a859b031425381ed059a1114167c0fd0a325902166c2cd018a0dbc19782cf03f50b360f682cd08de5902166c1ed0d321f3c43b41ed818a07b429382cd10550ba6b7b8700859b07b4b4082cd03da149c009857506de004c49084fb078d0b3600981ed06da0dbcb40832f0ce609d20f6c0c5094e0b340098575093e07b42678489082e14b20f6c2cd06de004c2ba849f018a21dc0f682cf8ee615243b880b9017600a40138083010257848828637071e2fbc15f83d508464fa2166c0c5094e004c2ba82cd01fa02ec75f8854859b0dbc0098575093e0dfc296832f0ce615243b887e084eb224c1a7415b87aa0d0c0ad4219978611c456541ed90aa5cb20f0c2d315050316aca80c4827324f458c40c5ab360312075c34f012607842af40c5880a0c54950801306de17a40998135298200b40158025020e045404380850726082406288e501d615841f6852d0ee21dcc88296a30db22fbc5e582bf27d2525c23a40eb880a17a409a801325420c54a60813300560094083802d010e0e4c0428209018a23940a6807f02260dbc2ba80d312420f1c3b88aa704420b32062c14d00fe0214043836d0d5619cc17997030c66173c34a86cb2c5a0f9c21b842d0ac216cc1328267050603ac09c86d1059e09d414b87f30fde1f8c3d78219018a07b47f941398b820a5c3f987ef0f861ebc405813881d71b4417480ea8bd3101418a854d1189174e7f281911ea504e609c86491fad1016aca84052512566c2a488768b8f009c015948f016d16ce2d583ed2961147628e8b188b4f13142ba413b82f615a4a65813b06750026004801a891f18b41ea8423091d169607f81d28b0f0d6c1a982e084930924231861d0b2e3fbc405851f217d16160c987b28b070e6c26b817a8b03204c009836d0f164b54a60927317de17647a445698026003c0c04537a0da43ec0cb8f9e80ef16ac03b92bc858f29ac53f8a69058e29ea299c093007d144600995cd0a1f0e3c53c450586d61d0c3c68c95287202eca8c86e30e4e4e6412d4503a8721e44a33840a893b1b2c24e44ff81f236ca27ec013065e096c9d68a66859b0b344a5416d82da110c17d40a5814a4bac10843dd82da0bea19fc33f07b903d600980f509ae17aa1dccae315be2b1c1638ab2866f0e941dc8339066e2ac227dc00917de2afc59882c7159d003e0078aa8801b454c82d8fef217e506400691548197032c0b444e3a442476c357922889330824b81415982b2126226fc0370076428a269c2c3233d093e16d91b28327064c61d90f08327064c12744bfa27e12fc88344d18a0a28ea25fc1911f5112f6903907d03623ea2215d657036b1eb425f81b3836a06cc7b541a1897a10ac0d081b3209112fe7d881b1211512f6887908b0336489a251c75d227d1286a0e821e893b325caf48cb0891f123c9f48bee88d720040cc90f0843f11ac10f448f99be375c8b0446b90f63e3c0d7905a88c718740c8859688bf064c8244457a1f241ac0cb8f9c885742cc8918199244d108e2bf9757224110561118225010a174a0d3d0712272069c8f544079fde1edc89842cd859a24440a9857f204a47a487086d3239d101637286eb0dde5ac2179c6cd0d8e1a6424541c3a3d6409c7e481c3248d0aae04991e1234e09cc8054007859a229c003914d27d222fa09fc5271055001e1668045000e04fc3e387c5101e4cbc20282f3055617a2003d0dd21b23f7400390de880b4cbc28182ab24bd04fe451813f08071f248e2440184b605ea1e5c89307950ef61de821c81e3194c9ca403f807e03c483843cb8d961b3434a976e8027159400943bd8c3208921d1d0e323a2481c8f586d3204d0e7685c81911ed90d0e1df83c5249d002e24a84d107ea002c1ea433f867e06740d79038867f3d6c0cc8f7086771fa40cc819d1ed10c962f1960a862b04d4099807f2c0d0c1616a873b2bdd0bb6a8e828685d705b4a1f42e9a1f606447cf42cf845608dc8d7415b87860ef4926415782ae056a165c2710fed048625082b5024106a67d681a922150b267d382c9033e066c7ad42c99ee206c481c42bf90ba374215ed0eb03364142159c3c9077a49620adc15b0c86055481542abac3a22241e4924c84eb43dc0c88f9a84b71e643fa88328493057c299424797ea4d1c5e141f9857e0c942308b80837707e40dd4241877e0f14925422f8a22143c0454217a2123eac0cb908484030c945b541ff9c8a3b120fcc3251712135c22e8b8283eb0b240fa828083c7092410441dd84824b6204ac57f0129076e14380f92bea50e410b41bbae5e15dc26f9486836f03ec39641a9832e421a0c0d07d220e065c7d4417b82f6443a0bed549049219e4434417b8fe2422a094d15d2b36061201ed2e90c7a09d2009c74b0ad6004c01e800102522f32009c03d000215dc0098517048e06a40948569007a00040bd81bb1b5905ee094803d02fa00040bd8ca10b4e2594639417b825200f400980010ce605f45e88df711b21e6c0bd84552a0216020bdc89302f6060422b83251a310606347817b08ae346460a82ab03c505ee2bb85172a02497a009c74b002604a401e8001193a371c09585350ad236a45f7845d0aee145c0bd8549030e42ca0bdc5770912497c93090ab0a4e)))) (q (q (q (ReplayFast.packedGroup 6 0x14bc19d81852996252c39d8247037611842b081f9085e35da065c06100ee0d84062835b019659b420040cb80c20a7c03b80c506b6032a062c0612c6603120f9d227244a15e491040c58a4e018403b8361036901de03b80c5027f1c54235845f20b5031603b809f8a4e136a03bc061065e01dcb1993bd226e027c0f94077827e129a030c01300c201dc27f8a1d00ee018400980c5192a02ec1748505058d0966043808905f5085e94287748353453484c818f222904e6137829d04da09c40c78fe6818b01dc4978060814f2874253407780c2004ca278061143a129c030812f0a4e01dc1af81b480ef0184097813e80c301dc09c8013084a03140308563263e53fc05385672bea52d40148027013e0ebc0d48367065e07ce2a49285278d06a6009931f1246515c1aa83450ff6586431a82de827304e429780610ace004c03b931f018a248c2b194ff28ae029c0d493510c6a566c1cd8259030906a60308567002601dc98f80c51246515c053835503524aa4acd86370b0506a612d959b02f504e60308567002601dc98f80c51246158ca7f9457014e04e41b39351065e18d4a07959b042206a41cd92ab04b252cc1d141a98dc21bac2ea8774827301842b1801300ee4c7c2b3843b075e031449194ff014e0d5409c940f2b364a94164839b077904e612d959b035103160098077263e515c0308697018a03e428180ba818b01840098077014e159c062813906ce0a6c9c2951307cd04e603080a700ee158c009931f018a1a5c2b38355027203c43e78243258e153209cc013263e53fc9c2816b07ce1fec12d86d1042d03162b38013018a0d9c84d829b0dd64e1494483e6818b004c1aa878b2ea6096c0d4816b018a4e141bf407786da01dc18a836f0272544c030836f0f1a159c0f9813900ee0994053832f017602e43b985112ba9099620b848884b32fbc70182be80ef04e4291852503e6029c030836f06da1e341a2878b094e0cbc3b98771026a04cc03b96b1010a170c01582090b01074606c8cad01ad04e60539339002607cc03085670ac60db43c683450f162314a72856f03a20fa4344808100fe0a3c0a483c703f6171c10e813883a34ce42b7852d018a145c37287090bf20f1c9e381d1058107ce030836f03e6096419741f380c20dbc14d836d0f160d1434b80a70ace158c1ef82650a4a07cc20b882884cb4ce42b7826485371a5c3e7832e83e71af425390e703e6021409a41f3ab6e0f7c1d7836f28ce19843ff829b0be207cc3199703065d0a6e1ef836f075e56dca0b863309320cba132c2e5018a0fa41bf83e70269031699c852d0dca5ac2053c0c5014e595c29381ed872206d2075c6cd2a221b2a053c0610ac6004c2b380c5263e3674b2b94570a4e14ac1aa9351014e18d41c880ea82eb024c14d830324c503ae009931f124653fc4588bef17960afc27c81ce814f515c1aa85bb02ea4d441128697014e324c14a83a4818b0dbc00981750a4e14ac03080bd01360db43c68345065e02e41328e9f1259029e3398e9f014d02f6aca813e80c3018406280eb03da02f41ca82f2877b2fbc26b82170e761b7a1cac013263e4a1cb17827528ae07649548637296a0684297833f072a04a2179c0bd03da03ac0098061263e515c0ec80c506ce068419885250a460bcc20080f912821e84a8e82df261a18d41e585db28725464a5a42df85be1e9c180819909c50bce0d0852f08aa26640bd937b0b1212346a840bd83da03ac03080c505e60cbc05e9451296902f60098275263e515c1de852f0a921dcc3b894cb030206141ca86350c6e15a449080bd08c22a9c25943cb85ea11cc2ba43bd8592503c31b81cf072b0e6c5f7873b1f9644940cb90b485e7004c98f962f05d3514419741ed80c20e440f642df97de3544b99429b89a64822141c445124507b629380c5036a004c030945702ea03140f682090a4e5a5c98f832f281e13641ca8275097a0b7c0e78311050642cc14d919c850715e44a64275abc21e820f6c5270a56004cb4b80eb00c24c7c062962f036a0cbca07849a839f49947e381b1215d03ae0098061039e03ac0f68283296a19d413a42cd8656299a13ac27506cd0a0e0f6837f05060cbc2a494b485074d5444294b483db03e498f84091d7e4d5423780ba81d7073c0098061263e515c166867301d65d4c943933506ce4aa429286e10dc60a0c0f687ce8507004ca2b931f270a04041f382f30d3210fc35b86330be20a0c0fb83bc81d7004c1668673039e018498f80c505d20adc1bf8243112615d49aa94b30ee203ac0b284eb2a3e185a075c89300260f2c07580d485d3004c16681cf00c203149c2817305d214bc2a483e70ac2108a1d1c53707460fb42028237046245ea211c6d10309101676f85c5011e3dda1f6d1111f6a065c84943a39fc63d440cb8fd085d310ecb92940f0dca0ba429683ed07cd0d0e0138208859b0cbc0e780c5080106a664981a8839f01841c881cf0a4e03140da41cf8a4e004cb4b8061263e515c0628355065e503c3398211072e073c36581ed8d9a1a5431941cf8a56149c21486ab2c76248425e82ad038614e429a8ad8823f324c1d1406180c20b3429380c510550186166852700265a5c0f6856100c200ac00f81cf27765a04a8e967301060204147820903060cbc33d93331d160e5c38888132cf2047c2ef8476839f) (ReplayFast.packedGroup 6 0xd7c001800f04c2515c0b481810162097419082b5289629a416a8f6d2172065c81940b1843a29a416984568143000c003800f008a028499282e106361b9c37682b527d64fcc1b240a1802601140038003001e129c068835d097e028405880cd026902c625392a1118a530432584bf05fa099c12e83210dce1bb49f58087021a13b422280b0821b058423190bf00c2453408684c2816301c4043872905de02c206cc0eb14d229ec1738739155e07bc55640d18006003c2538a1d06d9003e0018013001e0d541ac8a6914ce29ec1738fa9220e06748f9400f800e0114001858500260d04198832d06a212fcaa8800f14d229ec53e82e70cce11a455740cb8682527a05ec367012303fc1524045808a1aac0018007002655bc1a086ed0e66527c98882610642194c1318091017a4c7ca2b836106be53fc104813b0da20e8a05ec007008a000c98883412ade1bb419086530e62527c3998697019602f41ae82eb0d8d02f69508003000e09841128013097e530432580a1017a190416a8402817b2b0427c8ab881432aec2f68bd8812303641bd881101a101160488003000e004c0c380450b4a05ac0989385056a03c418f4045830a001c00180912a2e004c0c3945704124c94a27931f03b20cfc022831b063a028437386ed0de60ad432c865f04c60a8c99a894712821e840f584ef00e200c41d4837726aa1fb4297863302f605a409487e706761ceca404045800e000ca8b801328ae4c7c1ad80bd0242011413a93c3266a1b9c3b4831f26420eac3199552817b26540b280f12976050a022c003000e4c941ad80132a2e515c104821d0d5609d419885ef0026513c19f81d90ac206ec0e3817b008a06cc3f380bd0c7603542eb81590d1e531440c83c9257106160c3959b002602440018007030e4c7ca7f9325034214bc0e1831b0dce4cd40dd817b030a05a43ea87e709f252020e1c0030122001c0c380130aea4c7ca8b9457264a08741ad81c30d324f0c15b93350ce610fc370886b0d8d070e0098575030e0d6c4428003012215340d041bb8bfe05ea0c3c00301221612075c0eb0e3a1c8c59a40eb95821c5c56240c394f629a41738aaf15421df455640a794f629a41738339155d028e53d8a6905ce299a048c003000e004c0488261014e4c7ca2b836106be08240c3813b0bde05a40c080d5055a06ec02680f308961e8407594b32e76075c2ba869b04ba0a2405186cd1322030a075c04d0006035400382610d561a64223844f01e2532c075832101de1bb49ee82670c560a5c29787f3030a25541e4963f21b906ee1308483043a1f7404981e0827705ac0989385056a04ea0c3c99502ca03c466b81428187580c17a40a78006029c061413b81e20c82061c323000e0cb404880c30a5e000c130801306da0a8414f84a725425304325821d027615d40e88523030e15d425f84e714f61cec1c186c303760924231941883772c6c58e877d15d1061ea6092a12d6213bc0998713026a00b40438971076104ee00184a70ac2530432580130da10246003832d0d56000c009833d06120d441aa83530186148c06592a1097e1c1c11b81870aea074409d8735082a06248788091080d06261ce85d30da643e40c88f9c830f22142a6413ba9824a8437a84ef02661c4c09a802d1176021c1d840cb8006129a061c8c50007030c00186f10cba001c18c832d0a4e032c6498f4681975654062ca0d1ce5030e2938007061a10ac2fe40038a4e000a05ecbb306562d5a052c10125810286a2b932706cd000e001842b0006084c2ee40038a4e02f41b08007061a02846ce8451037e0c4c144823d085a004c07987a10e32230cb1d835f2cae0cb43d584bd039e0ab46498fc921c6498492e80e90005028605080bd06be0d840099457263e595c003830d065a02949a886350186031464987a517de12f40e7873b24cd0316009931f0ace248a061c013263e158ca7f40a5814202f41af83610026515c98f9657000e0c3419687ab097a09d40e780a51926058402a90b31f9247ac8139261006e166c11b827107924cbc06182cb10ca10b422e85a71d310296b178283132a248c1f280a5055a324c87190b30fb24672050c527017a0d7c1b0801328ae4c7cb2b8007061a0c4c19680cb009a58ec07988c30e3206fc6ce80a108a203ac36687a103d6246414485cf0bc2086c0a68007002606240188371018a1eac25e81cf21c642cc930925d02120b5415984cb2c1d032e00384830d5602f41af836100260c341968c93019608f414a8a6481970e840e140c5908614e429d8ae080ef2f6458c8b1b12022c72030c597224100ae8e287c921ad0036a05800c800f01dc0628007062a004c03085a50b09001e03b92a100c2004c1ae8361062a03141978135026653040438085005a00ac0898209000e032c1c988c5097e192c3b997032d460e0c39d8a7a819715240c34007894a0094015802d029a01fc042808706c20d4c1ae829f0ce616e4068894b118a192c29285490ee21b4434583930b9a5584262856109a213841028633086a1564b938006818b565403bc061002601dca2b836306c203fc0629137256e009c10487fb09f9031606280770026018407f87a106c20d8c1ad9457263e032c0dd856726a2248c31a840125524a1c09d41bb867e004ca2b931f08024aa49438637042258bc1de81b502f6)) (q (ReplayFast.packedGroup 6 0x3a4c4e98be8808701bca60805502423afc046801300de03040218015013e0592021d5390dd21b8c021875500de030409b83810156026c293929f0c3502ae0b2951d0c8e1ba432a81590ae9010e021808da98201ba021c0132a7201bc52680c10dde02ac26e8015113a059402185270e3d010e03783e101821ba432a864f0dc65694a5780430c8e1b2cae694e7011a1d22055c06f018204dc1c086550b52193c2d588872aba1b2c05586cf2ce64ce2055c6e90caa44dc36d85750a4e1e3c1a9816480df3ba450e86e90dc61d5c0558153010601bc08089bf2771054e06086e90dc61d5c0098db2815702ac02ac0c500aa4ce2055c0ab1d7e0482055c52702ca28ec37186e90eae1d4c060865d0de2054c2b1856506a20c84055415382ca19dc374865502a605661a8878e82a716ac2d695ff0182077c2ba951d00f5042e0b0815f1d8503c679d8ece818303c408580c08243149c33b410b821604dc1c081210b16164436795a50fb50486090865d02161bc418f86e30dd21d5c1a883208287327c548412181e2048404d95af0dc61ba43a986550c9e58cc36595cd2775042e37181530dd2162c3ab8a1d0dc6054c374858b0eae050c078816506ba050c07881650dd21b8c0a9858b0ea6163408586550c9e1b2c19795cd02b1059639395ab1d5206647374159abbe02ea0a9c14301e21ec20a1c10b0a4e0152090c6e90caa16a42d586e30ea6167c3ab83df1cda12e409393fa821703c4060c10b0182162c090413b9c8a07fc71e819d1d51048633b86e30dd20e12060c0c11c7a3b440cf8ea8821703c4293810a823f15dc086c55b0e95042e06286e90dc65604097875681e3164c37186e90eae042c2c7859506be03c44e085510aa636741b196571d3e04dc1c086550cba0d6412d8f15051a0eec10c410b8cba1bc41af8359063103c632d86ef182103665ec885d1b9902c600f80b08197174451640c380ea01cca3340c1927e3adc0d58e3a816301c409840ab840e3c8a053d115229a06447dd4091a47e15fc922408d8156147203bc6b9186900fe32082d5049d003e1e48240800f062448840038006003c378865d000e00fc18f96810caa193cb1985ab0b524eec04080830c661b2465786e3273216a42d58f1d192e32c4195841c80ab04dc1c096732d021b3a01fc00f000619743788007007e0c841a88353062a16bc2d4820f0caa193c99c8ebf093900fe1869633072204849dd400f800e000c0078055007e22e403b86e72732029a03bccaf063e19641319439036e57d42db4055807e0cb4003403f80060c5401f800f000e4c94a8b80b10006004ca8e82fd00ee106c20b80c100aa04fc26f945709fe03e4afa89410f4207ac048821d017a50e404681530bae053418f887507921e7c37387cd05025a8c53c83010f4e042c0bf40c1800600fc0078007018203ec467835b027d0306058800300ee107c20b841b007e003c003801301e20c3c366831f0d2a1e1c37385cd027e4c7ca2b8632817b18ec1cc40a7a96a028e05d91370b6d01de2a680b0807f01dc0588003000e004c1a0803f084a142c221840d083e5c1409d802307ba0db201fc00f000e01dc1a08261000602c475f80132a3a4c449a88129044a106c20f813b01464c7ca2b84ff01f20d844a082090c6a1a7c2e480c10d4629e43d385d902ea00fa051c007000601dc1a0800f025204ec05893511d7e004c051836d04b24fdc28740a3800e000c03b8341001e04a409d80b11d7e004c0db86a314f229bc53a845d07a901de00380030162003c009951d0186098403b842528ae13fc07c83611282082434f92d903b61fe42998a6480ef02f400780070186098405880030146106c19180cb06ba03ec47b86e705020c5400980b1000606dc20b841b001e128c0d4807714d20b5405386a104fe19046f3848e814f029c53240cb8186000c1b6816d01860db4007800704c2000c05880132a3a06a41fa8c950d3e0774176813914c902f606180070162000c05184170836003c00993ab2a320c8434a86e703ea1fb405e931f28ae0d8496840bd8162000c051841b001e001c06193ab06421b9c0fa87ed002602f418a83230a5e03641ae80ca81b302c405180032756546434a8417021a594436640c3800e000c051832306aa0c2c1a88353021a0c5405880032a3219fc20f84170a5e003c00983f507aa128c53c8a7d01b21ab453d80c3147a376c9658bec821b02c40518003064614bc0078013017a0c54065c0c30945028e00180bb192a142ca5a800f0026028c25140b1821a003c00380cb023e04340078003000e004c05883e5028603eca1c926c8287004c007810d000606842128a1d06dd047e001800f021a001cad2897c821b001c0868341001e000c98881290276047c9de8361019a009409881fa823f001c001810d0682003c988826126a20894009951d028613fc07c8941023d050e1b68c95256e00949f981fa82771a5c33a856f20961b2a094d4b5017644dc090cc9506d9043600980070006003c40280b111d60f94315835501a30c540fd40bd8cea1a648258884816321542ba400f80060e44001800f125e1c32007c00700060c34b1985b72775000e00786f10006001c32e831f06420d54050ce531dae064475d400f808a000c0038013001e0284a2b80b1264a513c05e40b18142566c00980070142) (ReplayFast.packedGroup 6 0x2aa4577832b0ef9009e0038527001d002e00385550aa6002a007c38f226e129a005c5270eb60bdc005813f06a20d740d4838f0669002e293813f094e0d4489b94af004e09840d4838f07ea087409c8a94800f002c003854f0aa6149c2aa852f0be604d4099807f004a02dc007805480a717cc09a813300fe009405b80550a4e14bc007c19300b6014cbb48a7a800f15540058527000e04d4099807f004a02dc1978584800f15442a785770a4e1cdc950813502662874043807f005a00941d780d3016e044c0a68585000e0d4ca4e80cc800f007425f855908ca1c1c00785bf0c1e001a007c205097e192c38382ad001e53bc1a4940a80171554005407b955e2cd41738ac480df2b7c22c8af080cf1e5c3e94027a95e02e405d8287004e031a032cac306722a6202dc8d511a621343cb83b3155a2c4459983ad1605015659a8ae3166e2c4c2ab8b0480a72fbc5868b2f15fe155c56e405195a22ccc5808783152d002e00585530a4e013609f83230a4e14bc026404f8252129a026c0eb14fe129c094833100a201343c2400b80160e2a006c6e70e89002e2aa800d0a4e04fc00e85510a9e193432994af226e1a7c05c867d0106020403f8027004a184c1da81450a4e0884145800a80872bcc5888a9915861894595400b80160d441fa809314c900362bb85550a9e15440068527027d003689b804f0a4e52bc2f9852f017602e40218083010200a401383af2d96078c96c863129a21a8400683510015014656c8add15c20fc4559400d88ca055c24a800d02b60fd44738a7d012608c40a1404f803a5b42026c8d30f2e525453e4043829253a40a5403b91ae234c9c393450f2e00ec4368b09163e22cc575403b95f625cc58140238b2a0a0a00fc8e30e85007601180ef003e007474f8c92803f007c00e8023026e0e04367859d08fe021200fc0ef003a04dc32a864f0076167400f86c50242031201dc023003a196c99c8d392bf2165402a81b4803f010c2d585a90c5a00742ce83e1048500760218137070216a42d585af003e01cc02880530186007452d8ed31486083475e401d803e02c400f807100ea007401180430a42032c05580f10af6283a00fc01f004604dc1c086cf0d4a03f411f401f803a03bc00f80430b5216ac06c85390075007e077801f003a010c28b95e128ca0134769804f1e6e15841f7404f808604dc1fb857d0621013602195f0807714d407a401f8046007402185ab0b52007c22980d8803f007c01185e6803f008c00e8043026e0e042d485ab0b5a18b400f83f30d9e11f41ff8e6d2c96311c1d8845300de02845ec885d1b9e365c798837311de0e7c04c96051d9d007e011801d1d3e114c25780ee803b026c02685910086030c029804f0aee008c09b85a90dc63be4065803b08fe01ec0468e29003a14f41c39725149d007600f801d008616a44cd8a1f0bee284a01dc0cb0086030c0298051009e04dc3748655018208a401d805b299e12b479588de8077019c032813700763cf475280ff1e5d032e77c80430186014c028804f004616ac7a18ef11e5a368c065404d8136008c09b83810d9e03bc026810b2b4a09ea085c0430b5216ac4fb89f30bee27ba03dc053009e010c0618ef9011a38a402885ab13ee27cc07a84f51e550136026805300f6008c09b83810d9e010c0618f371cd20fdc9c789e48137008c74f809a818b010c0858c96813703142c8809a8217010c2d585a90ae2360c4048d88818b026c011813707021b3c02193390a9e116cac080c481eb010c2d485ab2b31021609b80ef0216010c04240ef80463d1a04dc023013604ec011859f08fe121c0119339018b539c062409b813603d401180ef025e4ce209dd595267103be01180430b5216ac3168f4724e603ba07ac0230cb616a432785ad01ea5a52077d2df1b2214fc6f540c19df2010c0618053009e16a42d58a2f1492294c4048e288047008c02180028143030477282371dcd008e2c6858b0045026e021813707023c24042cc9700b7010c2d485ab1bae0212011c5470b1e008a02ac35f06c2016a011c527004604ec18a852700a9021602185a90b56376202ac1650047149c05080430caa197402a8a1d00b638c407d96351892021c042824300460d4c148405b808619542d4864f0b561b2c3168f2480ab054c293865d0de203bc1f9805500b615dc0218137070219542d4864f0b561b2c3168e9317de49ccac58a590452026c0248a471d923bca04dc0430b5616a432a864f0d9618b4749809b026e00ec035884708da3ce20a9c0430caa16a432785ab226e1b2c2a985550c5a092c749804317de16a42d58b27165e2bfc4a78b2082430fdc79c410b895a3d0207fc4ad02c502ae055813681eb179499c40158a1a0052077c32f06a60c82060c22d04563bda055c4ad096e3a1a04dc0991d9a03bc760408d826e16a44f58a09070e28aa037c10b1e1a3b3a02dc13707860f147994055ab6256b2021c0c100de010c0b9805500264e1202ac06f008605cc060805501fe016a02ac0550caa193c365804300de030409b83810dd2197437885a90b5616bc3718013041e515c3d0955d0f3a03cc3aa835927ea0c64b3480f480b7004c0f5405580de010c060801500b601bc060801500861ba437180550d3a1d5202ac6550086193c03780c106c21b2c00a85ab0b5a386c2d787512b1e))) (q (q (ReplayFast.packedGroup 6 0x21048f380db01e63e841e4900b265e023cae88925017a479413381f10649021602a9139002602c40b9808523d607ac07c94c10a4e0352042c055227205cc00980b103d603e47d0819f0362032c87f405580aa034c87f405580aa47a40bc94c10e8d01560ec80a700aa149c3834055814e004c05880d321fe1d1ca3890c900063afc8f38095098a132c8f284f100aa0364042807f026903662ed844d2a09034e29380a6819b1cdc00140cbab0241c2063c44700a5030e05889410186030407c80d4818b066487f40c3821e5452060c117037a512a058c0c30182001c05840c38182162c05840c18b1e0304acd90708113022411383af06e20fe2060c0c121fe066c8f540c1acae41c42c791eb03620e447d040b1a272029e8f581d9034e06b40ca81ab23b643fc7d0812f0222004c445407586864ada039c10929e60b0c660407189aa42ba025c6c30b3d010e87383b08017010c2ad800b0087151433a847f00864bdc039859f01f201c40f3804a808701cc038861f08fe19d4286851507d24bdc2a28379009655f4296804301f61f44058401d8e56007484d407380e2187c2a282b080e3029c12b8b0708fe19442a2842700e201cc03a86dc814f2c1c23f86510a8a109c2cf85150a26029c03986dc814f2c1c23f85450b3e144c32884270cea108407d8985048a56ec1cb80292779016616d83cf1169007602d85530ac60074060805906ae0d4c1a3834506820d6c19880a7110e4a7c0618492814f000405382c5107e29d2061c001055e268c162827d26922334061852914e9030e12a897314f9007600e83470aa6158c2b380c3157e19b455d40c3868a0d1c2a9801d01820164198805b134606e455d8a83153a09ac55b405b8aa6000a00ec353068e030c34b82a3158600042a986731392016c00e40c3868e030c0008ac28187154c0ea8347157e0d141a980c10186199406283471585030e0618ac3018b4aa455e40c395862b0455f8a830c0616843b1829304a61a1c359889b112e21e42188ab90ada2ad444887fb156503061a0834714d502ee1a9835b0e86161c049c093226d01661a3834111e60d5c1a98347068a0d6c06088f1296e030c19480c5017625ec02c896c818b295c02c8a168177094c10a868d01761fac974890f12164aa4b33890281870004194890e81830d1c1a282930186030447640c3868e23c2060d4b7100e241205fc4f10e7902ee1b4836f06624e8a05cc4cd098e438204ed25b09924372033c0bf0e1e172c3d496c0809f11bc027867507d255c4033809d0ac2234205bd33d17d102d64cb89810d9502c636695fb06dd02ae2c58006814f0ae41b740078a8e001a051c4a1027d02863928432800f1634003404586ae0d7418c401d803a011204dc01d02f9026600e96f4812700740db408d803a059a042c01d0d3d01ee00e840a80ef00740814067803a097a032c01d2ea9001600e800480b70074b444053803a075a028c01d0d4d013e00e9626809b0074aea4043803a5492020c01d25a900ee00e8316804f007433040078a8a001a00cc6530cb21b12003c553000d003e53e80130599001e003800f0032047c028804300a50066013800f023e153c00c4027801e149c0208006801f047c0038527001e01342a8854f023e14bc0918027011a2cc2007c11f070200ec2a7805b001e0f6c027839280b72bfc5978aa9161a522c3eb4053869e0cbc03b4051853e224c36686712a8d013e01480b9094d010e0998135005a010a020c03b0082551c3ad86cd06ba026a020ced5008244dc2c382608087021c1c9402780a6009a01dc05507b6439c1c940078aa615dc086854f0076001c00cc5510031009604c8b348033149c297802500320a7c44986cd0ce217cc53e8a7f00860ca4535404380861df4537404395be2c044bf8b2280330d3c53f8043064600640c9404380860c9c3be8ae515121e0c564404380a22cd2012c5270a5e00940278331067a29ec02d832306a6010c5828aaf0256019a012c50b032604d403f8133004a034c241850b024601ec53d8067014e0d3413b80650efa50840428ae680f704d403f8133004a034c241850b02460cc43d9835314f6010c033cb3715c62abc03d82a91589010e02186950d96198c2348a7c8087024c021806711a5026658284f5162501de00c821e80b7028c10f403b8a9e29f4003852f0a4e1544292805b1106096c197809b14fe29b400e86150be611e4337803b14de1dbc34788c911820264128807706d60cc4254409b80aa1b3489b82e0812712a498a86911525016e2a885270a5e29b4049805b11060b34537866f08f21dbc53f88c9118e23043fe92710d1e21fc198827714e202641288321054e1de4006409987c619bc3af877f2d16168458f40938c2a27446f780550d9a1b9c1ae91370b0e0c6a02dc29f04ba1a6c19e86cd05120984620400b8aee1d2a003c00b00b6001c04985550aa62cc2049c1230a5e15542a78551011b2fbc5978aff15ba2c340428894800f016c0058007004d02164609271118e213405a92ff15c901be58792ff15e1009e2aa85270aa6153c2a8806f15c62cd45898af5004e2c12037c6830a5e04d40998a1d00fe009405b86d90c96064c25f838305261cec599806f02a1016e005800700ab28743ad402789ea116492f400b8016009c2a98bef0a5e15440098b31165e) (ReplayFast.packedGroup 6 0xb8c02e807c804f027c912810f006a48841e4857700d6434404a908b0212053c0238057098a132c27c921f004e04b4001807323e61d6c03480f911c101ce087809f006a20fc2bb80952116004c06781f280d30254171822d01ca4eb2013c09f244a01ac86880570996487c262803524420f2404a908b029e00dc02387bb265e01a48f98073045a08dc11d91872372476c91481f10bc60c9406c812924d209e4013406980d643440238095211600dc0a7809f244a00d491083c90f764cbc02b84cb243e1314087883f06c600b411c822b0261015e03590d1012a422c0a78109013e48940878577006a48841e480030e6e1f942834035812a028c0878577006a015c063921f07a2027c912806b21a202548458109029e011c08080a509160fcc03484c509ee50941d780110892486c1b8869501120fe41c4808b104205c43de91f3025a08ec9d6809b245101a60878577018e487c052810100ae027c912806b21a20254845814f008e01a40608111038236cc8f982370476476c3619228818f00d40878577013e489403590d1012a422c0a78047077e132c02b811102420404063921b01ce0fcca87882710c2000c39b850681cf04042458013263d015e22a809f244a02548459709096212d4913840f00ae0dd201ac035202e027c912806b21a20254845842d01ce10fc21e921e822300dc066949881cf043c04f80e72449031e1eb80c681cf13dc0344035821e027c073921f006a07cc293910f2a3a04447d840c7844e01740b8808a806b027c912806b21a215dc04a844702420724a7280c71f620f5c1ef97090069048604a80a281cf039c0874111812a065c84540e7813e044441f80952116584c46180e6822358ec060410f812a04442628121016e01940874121812a136c05580b68223027c912806b21a20254845810900d22a94034809f244a01ac86880952116042425892270a1201949a340cf89fe149c0734069813e489403590d1012a422c084814f00d20f241e283cd077e048c910921b2452487c05180cf23e6044409e87c70f82203c3dc8121275a20c428082f08243574c209840f0369044603590d105ae04448dc409f813e048404a806509b5048604f8599012a043e0f681a081f30b5c090409f813e0254845812f221e06843f880f90026043a097c09f02e602540e08dbb025d027e09b910f012a027a09bd145012a063c84540c1a21e025484580c1034104c69148121a58646e203ec7950f7e01f204ad59b0129039611e91b8812b5654a609145221e16140ca92271d7e45140ca9227000e01ac8689225244220fc090809481bf039406f8fb081cf1fc488740c19d7e1fc2035c0e7018201aa097c5270369039e03581c528e2422c88781a10fe203e449d405da3e608cc02e918680d74a8404f813e80af4aa42a6403582aa132c90d9229078200d402380e723b604c41c68057104a2084416818d1262173c2e88601085a46e4097806a8263011c914921b0996055407391db09e20f0401a8131105a217c28397330c0e1e540728363228904c607391db078200d40c689310b9e17442fb85fb085a46e4a4c812fab72037480b40e7878200d407382390f3e1e54a4c8827105a0e342fb818c81bf037ca8e901680bb47cc116823b2372017491441298b7a4042091c3bf078a487c1bb921a8243131405b411186ee110420896030bc607dc21c8026821f16643d04031831600c2086c093088a0992081c013150903262b28a84810f4a84a608135026613bc04393fe816b032481e82bc810302ac2cf403380661a540818081016900ce34a84850065042e07886cd0b3e0a8c15080d281730a8c06d404180824fca05ac0b90169033e05c80ce820f02e4117410381721dda04bc0b9012d03fe05c862a81fb02e41fe40fb8172060a07ac0b907f503c605c825681df02e44ae40db817226e206ac0b9132d02a605c80a881a702e44c240cb81722602062c0b912f100c605c8030811702e404540c381721ad205ed0e1217e15fc86f40a38146136a05cc01311d502de0ef8a7481631a5c01340a7a18e472c26591ce813b380405b409181720272047c6850c7d0216265925680ff0f4ca82875280eb004c55540658b1e02aa02cc0912299015604c806480a34abc001404f809e15d2016c0552272030c864808523d2055400980b100a241c40b5842503a64e147d080f323ce402c1e4805923b60d7c1aa91d923c22474b2b813121fe00b4083851f12b20c1421682d90f8a47b4b1e80bd08cd016602a91390162004c028907103a610947d0819d2ca643fa028c05123b601640d78fa080b3015489c805123b603e49dd80c480a3015489c80c32192042401b80130162515c04291e906be0d548ec91e1123a0c1420c88f123da1f1c3e2880f0d2645cc053807f00ea015489c835f06aa030c48e90c9021247648f084190f8e203c349917302463e8402891e700b2402cb1d80d480b3015489c80c3219204248ec91e108321f143da808f01ba016449291a704ce53b2028c05522720d7c0618355123a4764864810923c210643e3880f0d2645cc3e287b5010a47a418291ed006e055402383c901d24cbc05e81f10196402c0cb90ff1b3a06fc14280510b7a082a065c08f2ba224948f282670649029e3da801300aa44e4058931f28ae030c864808523d20554023938503d6)) (q (ReplayFast.packedGroup 6 0x5afca2f92b500562b1200cc0cd0002014c191800314ea001c004866706ba0a4c00c88c91182223c93889e1013a4cf42f98b0b002a1d6a00cc0530cce29d4191804a80132fa4598933d11a61e5ca6f8afe800f0334000805306ba21f400386670cd62c82003c00700a629d4149832314f2012c46488c1111e49c404789e10a36380453785f327f1001e53f8003819a01442b5835326a20a4c1918009000e000c54b8ac11652201c56840098ad600042b5835326a20d7401980090e7e4ac400c403380c61d6c387824d2b2e0a92014c0130b2652fa005c00b0aee1aac00f80f1005a02ac8af80470072481a012c54f00a6009453d855114de00a42a88a6f0a9e00940298a7b112a230493880330aa637dc5894033912a231c29e86f90ebe1c6c27a8497287a37e415d8553155d00a657b86f907e60194a1e8553160900960298a7b005200cc2a88a6f0a9e154c5898025160a125c00f8127160e1a542f98269165900ce014855315c500a62a88a6d14de1a3c38b847f0cea153c97b878111ae4d149c383810a8a00a401a868f0e2e1e0446a8879109a00cc01f8541126d00fe585894f161100ce23f867500664d040f385f3017e00fa01ac6f915ee2bec33593e70b6a4d8457e402994de1a3c38b878111a61e5c014806f14e100a633a847f25ee153c2a283230052020401a84da80df1504a504049873e0122035c1a522b9018629380608007000cab7400180022fba001c0030e66154c05b40038aee1cac00140418e9a0102018c75f28ed0036018800c801f00c4007406980621f52032c0310a85015e0188c4480ab00c46104053806229f2027c031187d01362b58a68806300c4034404b8a761db2024c0b322a900c62aa80310a8e0122018c8fd0a8e19ec1f482170a9e4f5c9ed80312d024eec1c8845b0101007600e800100962b1458286f90cce1d9c46387fd05a22aba025c5411609007600e800101d61a0c37c86670a822a8c195956c803b20e4000c00300ea00045998553166a01e446092710aa2153c037401980562afa000c01911fa000433d93c70a921b9438892890006004c01883910039006602580010032151c001404b8002004c56f403780262af200fc04d2982007c02580231055007e003801f023e000a00fc2a3287244dc95b83eb0cea02c400f83532c66012c011804d006e02d414f800701fe0cda01bc16f2c69007e026804b0542008c00f816f019603bc1ec83e10ca2013c01b9136809f0134011804b003e5604334404d80960a8400380230006047c2cf86c108fe590435d80d5009a008c00f82e506ba05dc08b852b00a9013601180070006012c2cf811f08fe59042a99595026619a4089811506a614b432f832100320ee2025c00700ca000a024c01914d900762a586e509ca19eca079289090210ec018801d072d002e297855513b2002c2a1404781e2153c17c82f7008e0354afd8080808f0be406a810a80871cac3b5402983ce07a401180970d99007633d808308f64adc014801d009900c6b4b83e92d290076a0781a30b3e000a00cc3f30032076400e801903b200c4415403f878e167c53a403180320764aca88c4803b59cc06840198032004c29f8a70803300648af801d015a182200ed15f0026595c538970f14cd00661f9810522bd00361978046800f007400982a1001a001c01182a3003200fa003c03100460a8c1508019000e1d9201fc007009d003e009800e80770d9c01183688073057414c40318062530401c8023003d00e601c802310560d4c01182a300321c3489b80530d721aa4944403980620a8400c816f017200fc35486512b0214b2018c02300321d6c36183c705460a84003800d016d001e069800700961d6a00cc2a3018618a401c80190ca20be41ab835d0076561c18c831d0dce1bb4379811d01fa4b74018403b86ba01aa01cc2f906ba003415080010046035407780f50a9a03ea006c2a1054600043978107001a0d741ab80c305f218a407e96290dce00e41e88769004e096c18d85b1280100e639782a30542041c00682f901fa1b9c14f80c3074e4ac4314835706ba4ebc16e854f098a00040118019063200ec01c806100b220fc9bd805705fe0ce406440398e6e080c2c4920d2282483c8c191b52426057c0768039046a0124b66403b8a4e287400f400d85420a8c083872f275e0a7c011875b1bde1ae435f803b00860da43ad976f001a0b740398313013207f4062407389760da2021c2a10546041c3ad86b91bde54d439780530ac2008c04384a680770a8415181070eb61afc06d86b90086050401d82a30542041c3ad80db2a6a010c44e8a290d7202ea021c2a10546041c3ad80db1bde18a401184e902ee1584021406b8002011a01bc6750841008e0098361006e003c01140698002000a02ec20116a1015e260832916f900fe05480ef0eb500ae01f802a806f000401b800280a750e403d404784b6009a01bc0370a8e079c1b08037026a4beca5a81b4806f07940078361004d00d60b79658804f009c01180df2289008e0138035202e038c06e80e124423ec48ed8595006e489c02382cf0c9a008c3bd81cb263d011e35d8076806f024c35d810c806b54740138fb101d248840e484470b2a4c7c0294027804e01cc8f94027812a027c0139709021e4894279803524420f2403590d1211604240a78037008e) (q (ReplayFast.packedGroup 5 0x4c3958f1f26a200044b180030ac61e3c351855314ea29bc5858a8d1572117410a82ab27824732000c0030ac6154c0008069004d000e00280150006158c395878f0d463c7c9a88963000e0e7c0268215239e132c8638a6f2b1a07340e2906b21f2063c8984007800a1cac78f935112c6006400a80070006158c3c786a30012004491d91cb04da09cc01690211e0e15cc017911b1f8206448aa4011800a1cac78f935112c6006400a80070006158c3c786a30cb20044ae4837d11a2541403f82ab00ce1d6c00b86e7004601142fa805919c20ccc694400988ba00242f985f5008600dc10a81468033001400a80070006158c395878f0d463c7c9d8935112c600642799245239e08541398ce3204a0e7cae4925a803300143958f1f26a2258c00a80030f1e1a8c9d8801f00320e7c6cc401f800a1cac78f935112c6001c00185630f1e1a8c32c93b100225724a82807f05561d6c373802319da011402c83331a6900668e58215024900162b1801500061cac78f93510aa600a400c874f05ee088c00f82ab0ae61e3c351802926a20f4c3c786a3000a15ac0248a6e803f154c2b1802900321cac78f82f72762154c4404019807600041b640158ac600549a893b1003615ac59340158032000c2b1872b0f1e1a8c78f9351003e00840168963055600bc1b6874d005602341368014805f0724a59402b8e9a02344b180a680431cac00385630f1e1a8c2a9855d00460004013803b0e9a0104046940b017a01c4035857f0109007e3ad872b0ea64d4400380030f1e1a8c78f93b105f20bdc4b1801f005a0aac010808b01e603dc02c826d239e47342bf91308043020c00980d6803f1b9c351865926a2154c0008045004e2e34183802309da017419980588033001c00185630e561e3c35186591e3e4d442a980112b920edca82807f005e1d6c37396850556008c000804500b20f1c0138b8d05fe0182003c5530c71000e2a986390ac6000c00d872b1e3e4d440038019001217cc2fa8043009e0d2c612401980ae0d2c613400988ba028401e88b2800f1cac78f80070206000c3c786a326a230740048bfa802b4f9491d40098e4a168c02a86670042125c60c40078ad6014c2b580030e561e3c3518f1f0a76001c22e8a88800f000c333872b0ad6158c00d878f0d46195c32c8f1f27624d442a980070a4e0c7419083230dce04643b6807f0122231c0578a9300622a0a003d2610922004408d853080071cac78f93b10ad62a52000c01f0026000c1918a75019a000402980070012199c00c801511321e5c025401580062cb402f80530cce29d41ae835305261acc25585f30bea2b8c3ad8b25002a) (ReplayFast.packedGroup 3 0x130002154c02980010006007400340038002014c002875f001e002c0048323288e23040068b0516262abc562812b0a82000c7a28e8f2b3602aa006c00b00120c8c007805300020014a2388c124e200340298001000a1c8c4d9400f8a9e0002006ce011571000600780010019003e53f8a6900a6299c53a806d118249c439187810d1e003c0298a7500da231c42687df14e1003e537856114e5002e02987050e062a8a004c00f004d00160058004800f009400240018002016a002c01314f1000e24b956280030d049d885630006000400d800480034ec40008563000600160098b0c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31304 : (runProg 6 (evenMask 217) (s31304,get4 s31304 0) p31304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6555 := (m.poolC false [29, 45] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h22 h64 h78 h86 h90 h91 h96 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s31304 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3569,(R (R Z6970 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z873,Z4552,Z7719,Z873⟩,⟨Z1946,(R Z5207 u90 90),Z1946,Z1946⟩,⟨Z2675,Z5810,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z169 68),Z3786,Z7129,(R u68 Z169 68)⟩,⟨Z1165,(R (R Z4921 u15 15) u90 90),Z1165,Z1165⟩,⟨Z2071,(R Z5364 u90 90),Z2071,Z2071⟩,⟨(R u53 Z2807 53),Z6142,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4097 u15 15),Z7343,(R u68 Z378 68)⟩,⟨Z1469,(R (R Z5018 u15 15) u106 106),Z1469,Z1469⟩,⟨Z2256,(R Z5489 u91 91),Z2256,Z2256⟩,⟨(R u57 Z2951 57),Z6486,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z637,Z4252,(R (R Z7521 u64 64) u128 128),Z637⟩,⟨Z1712,(R (R Z5103 u22 22) u86 86),Z1712,Z1712⟩,⟨(R (R Z2475 u47 47) u64 64),Z5693,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6781,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3613,(R (R Z7021 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R Z967 u91 91),(R Z4582 u106 106),(R (R Z7758 u64 64) u128 128),(R Z967 u91 91)⟩,⟨Z1971,Z5266,Z1971,Z1971⟩,⟨Z2704,Z5856,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z212 65),Z3833,Z7150,(R u65 Z212 65)⟩,⟨(R u96 Z1226 96),(R (R Z4941 u15 15) u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2125 121),(R Z5389 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2845 117),Z6210,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z436,(R (R (R Z4132 u22 22) u86 86) u91 91),(R (R Z7391 u64 64) u128 128),Z436⟩,⟨(R Z1499 u125 125),(R Z5043 u15 15),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2294 u106 106),Z5531,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3011 57),(R (R Z6597 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z662 14),(R Z4303 u90 90),Z7567,(R u14 Z662 14)⟩,⟨Z1787,(R (R Z5134 u22 22) u86 86),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5718,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3352,(R (R Z6828 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3690,Z7062,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),Z4674,Z7787,(R u68 Z1004 68)⟩,⟨Z2009,Z5302,Z2009,Z2009⟩,⟨(R u53 Z2726 53),Z5978,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3873,Z7206,(R Z303 u15 15)⟩,⟨Z1300,(R (R Z4963 u15 15) u91 91),Z1300,Z1300⟩,⟨Z2161,(R Z5417 u90 90),Z2161,Z2161⟩,⟨Z2901,Z6302,Z2901,Z2901⟩⟩,⟨⟨Z523,(R (R Z4162 u22 22) u86 86),Z7444,Z523⟩,⟨(R u96 Z1583 96),(R (R Z5062 u22 22) u86 86),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u14 Z2367 14),Z5558,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R Z3075 u64 64),(R (R Z6686 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u111 Z735 111),(R Z4342 u91 91),Z7601,(R u111 Z735 111)⟩,⟨(R u4 Z1828 4),(R (R (R Z5155 u22 22) u86 86) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2602,Z5751,Z2602,Z2602⟩,⟨Z3424,(R (R Z6868 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3726,Z7089,(R u4 Z150 4)⟩,⟨(R u117 Z1067 117),Z4725,(R (R Z7839 u64 64) u128 128),(R u117 Z1067 117)⟩,⟨Z2044,(R Z5329 u90 90),Z2044,Z2044⟩,⟨(R (R u117 Z2752 117) u125 125),Z6058,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3914 u91 91),(R (R Z7286 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1367,(R Z5000 u15 15),Z1367,Z1367⟩,⟨(R u111 Z2226 111),(R Z5458 u91 91),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z2930 121),Z6394,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4188 u22 22) u86 86),(R (R Z7488 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R u96 Z1646 96),(R (R (R Z5083 u22 22) u86 86) u90 90),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u111 (R u109 Z2438 109) 111),(R Z5663 u106 106),(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6740,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u96 Z790 96),Z4402,(R (R Z7659 u64 64) u128 128),(R u96 Z790 96)⟩,⟨(R u68 Z1864 68),(R (R Z5179 u22 22) u86 86),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2648,(R Z5780 u106 106),Z2648,Z2648⟩,⟨Z3498,Z6923,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3577,Z6980,(R u1 Z12 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4556 u106 106),(R (R Z7732 u64 64) u128 128),(R (R Z911 u86 86) u90 90)⟩,⟨Z1954,(R Z5216 u91 91),Z1954,Z1954⟩,⟨Z2683,Z5815,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z173 68),Z3795,Z7135,(R u68 Z173 68)⟩,⟨Z1177,(R Z4926 u15 15),Z1177,Z1177⟩,⟨Z2077,(R Z5372 u90 90),Z2077,Z2077⟩,⟨(R u53 Z2817 53),Z6153,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4108 u15 15),Z7357,(R u1 Z389 1)⟩,⟨Z1474,(R Z5023 u15 15),Z1474,Z1474⟩,⟨Z2267,(R Z5494 u91 91),Z2267,Z2267⟩,⟨(R u57 Z2955 57),Z6502,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4269 u90 90),Z7531,(R u109 Z644 109)⟩,⟨Z1734,(R (R Z5108 u22 22) u86 86),Z1734,Z1734⟩,⟨(R Z2480 u64 64),Z5698,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R Z3237 u47 47),Z6785,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R (R Z7036 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),Z4599,(R (R Z7768 u64 64) u128 128),(R u4 Z973 4)⟩,⟨Z1975,(R Z5273 u106 106),Z1975,Z1975⟩,⟨Z2709,Z5861,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z219 65),Z3840,Z7159,(R u65 Z219 65)⟩,⟨(R u57 Z1239 57),(R (R Z4948 u15 15) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2140,(R Z5401 u90 90),Z2140,Z2140⟩,⟨Z2857,Z6234,Z2857,Z2857⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z4142 u22 22) u86 86),(R (R Z7410 u64 64) u128 128),(R u14 Z452 14)⟩,⟨(R u14 Z1510 14),(R Z5048 u15 15),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u111 (R u109 Z2334 109) 111),Z5536,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨(R u57 Z3015 57),Z6630,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4311 u90 90),Z7579,(R u14 Z666 14)⟩,⟨Z1802,(R (R (R Z5138 u22 22) u86 86) u106 106),Z1802,Z1802⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5722,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3359,(R (R Z6838 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3707,(R (R Z7067 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),Z4680,(R (R Z7796 u64 64) u128 128),(R u68 Z1012 68)⟩,⟨(R u111 Z2014 111),Z5309,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2735 53),Z6002,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z315,Z3877,(R (R Z7237 u64 64) u128 128),Z315⟩,⟨Z1311,(R Z4968 u15 15),Z1311,Z1311⟩,⟨Z2193,(R Z5424 u91 91),Z2193,Z2193⟩,⟨Z2908,Z6318,Z2908,Z2908⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4167 u22 22) u86 86),Z7457,(R Z544 u91 91)⟩,⟨Z1593,(R (R Z5067 u22 22) u86 86),Z1593,Z1593⟩,⟨(R u109 Z2382 109),Z5570,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3088,(R (R Z6710 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u111 Z740 111),(R Z4352 u91 91),Z7613,(R u111 Z740 111)⟩,⟨(R u4 Z1836 4),(R (R Z5160 u22 22) u86 86),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2609,(R Z5759 u106 106),Z2609,Z2609⟩,⟨Z3430,(R (R Z6880 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3758,Z7099,(R u4 Z157 4)⟩,⟨Z1130,(R (R (R (R Z4906 u15 15) u22 22) u86 86) u91 91),Z1130,Z1130⟩,⟨Z2053,(R Z5336 u90 90),Z2053,Z2053⟩,⟨(R u53 Z2756 53),Z6094,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4050 u15 15) u22 22) u86 86),Z7297,(R u4 Z347 4)⟩,⟨Z1403,(R Z5005 u15 15),Z1403,Z1403⟩,⟨(R u111 Z2233 111),(R (R Z5466 u91 91) u106 106),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z2936 121),Z6418,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4209,(R (R Z7500 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R (R Z5087 u22 22) u86 86) u90 90),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u111 (R u109 Z2442 109) 111),(R Z5668 u106 106),(R u111 (R u109 Z2442 109) 111),(R u111 (R u109 Z2442 109) 111)⟩,⟨(R Z3180 u64 64),Z6746,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4477,(R (R Z7681 u64 64) u128 128),(R u96 Z804 96)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z5183 u22 22) u86 86),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2660,(R Z5784 u106 106),Z2660,Z2660⟩,⟨Z3538,Z6934,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,(R (R Z6991 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z4567 u106 106),Z7737,(R (R Z916 u86 86) u90 90)⟩,⟨Z1962,Z5232,Z1962,Z1962⟩,⟨Z2693,Z5842,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z180 1),Z3801,Z7139,(R u1 Z180 1)⟩,⟨Z1181,(R Z4931 u15 15),Z1181,Z1181⟩,⟨Z2081,(R (R Z5379 u90 90) u106 106),Z2081,Z2081⟩,⟨(R u53 Z2821 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4117 u15 15),Z7365,(R u65 Z418 65)⟩,⟨Z1479,(R Z5027 u15 15),Z1479,Z1479⟩,⟨Z2278,(R Z5505 u91 91),Z2278,Z2278⟩,⟨(R u121 Z2977 121),(R (R Z6529 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4274 u90 90) u106 106),(R (R Z7538 u64 64) u128 128),(R u14 Z654 14)⟩,⟨Z1750,(R (R Z5113 u22 22) u86 86),Z1750,Z1750⟩,⟨(R u111 Z2485 111),Z5705,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3317,Z6797,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,Z7048,(R u65 Z34 65)⟩,⟨(R u4 Z982 4),Z4609,Z7772,(R u4 Z982 4)⟩,⟨Z1990,Z5281,Z1990,Z1990⟩,⟨Z2715,Z5867,Z2715,Z2715⟩⟩,⟨⟨(R u14 Z243 14),Z3859,Z7168,(R u14 Z243 14)⟩,⟨(R u57 Z1250 57),(R (R Z4952 u15 15) u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2149,(R Z5405 u90 90),Z2149,Z2149⟩,⟨(R Z2880 u64 64),Z6266,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4146 u22 22) u86 86),(R (R Z7422 u64 64) u128 128),(R (R Z490 u90 90) u106 106)⟩,⟨Z1553,(R Z5053 u15 15),Z1553,Z1553⟩,⟨Z2359,(R Z5542 u106 106),Z2359,Z2359⟩,⟨(R u121 Z3036 121),(R (R Z6650 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4325 u91 91),Z7586,(R u14 Z670 14)⟩,⟨Z1814,(R (R Z5145 u22 22) u86 86),Z1814,Z1814⟩,⟨Z2560,Z5734,Z2560,Z2560⟩,⟨Z3384,(R (R Z6847 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3713,Z7073,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,Z4694,(R (R Z7807 u64 64) u128 128),Z1023⟩,⟨(R u111 Z2023 111),(R (R Z5316 u90 90) u91 91),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u117 Z2740 117),Z6022,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z328,Z3881,(R (R Z7256 u64 64) u128 128),Z328⟩,⟨Z1344,(R Z4976 u15 15),Z1344,Z1344⟩,⟨(R Z2212 u47 47),(R Z5430 u91 91),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2917 57),Z6334,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4171 u22 22) u86 86),Z7468,(R u4 Z551 4)⟩,⟨(R u96 Z1633 96),(R (R (R (R Z5073 u22 22) u86 86) u90 90) u91 91),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z5582,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨Z3098,Z6726,Z3098,Z3098⟩⟩,⟨⟨(R u111 Z747 111),(R Z4366 u91 91),(R (R Z7629 u64 64) u128 128),(R u111 Z747 111)⟩,⟨(R u68 Z1851 68),(R (R Z5164 u22 22) u86 86),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2623,(R Z5770 u106 106),Z2623,Z2623⟩,⟨Z3456,Z6896,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3762,(R (R Z7117 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1137,(R (R (R (R Z4911 u15 15) u22 22) u86 86) u106 106),Z1137,Z1137⟩,⟨Z2061,(R (R Z5353 u90 90) u106 106),Z2061,Z2061⟩,⟨(R u117 Z2780 117),Z6114,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4064 u15 15) u91 91),(R (R Z7306 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1418,(R Z5009 u15 15),Z1418,Z1418⟩,⟨Z2242,(R (R Z5472 u91 91) u106 106),Z2242,Z2242⟩,⟨(R u121 Z2943 121),Z6434,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4228,Z7510,(R u68 Z589 68)⟩,⟨Z1659,(R (R (R (R Z5092 u22 22) u86 86) u91 91) u106 106),Z1659,Z1659⟩,⟨(R u111 Z2446 111),Z5673,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3203,Z6768,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z840 65),Z4494,Z7691,(R u65 Z840 65)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z5188 u22 22) u86 86),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2665,Z5796,Z2665,Z2665⟩,⟨Z3546,Z6950,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,Z7005,(R u65 Z22 65)⟩,⟨Z940,(R Z4577 u106 106),Z7744,Z940⟩,⟨Z1966,(R Z5258 u106 106),Z1966,Z1966⟩,⟨Z2699,Z5851,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z202 65),Z3827,(R (R Z7144 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4935 u15 15),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u57 Z2091 57),(R Z5385 u90 90),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2835 117),Z6182,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4126 u22 22) u86 86) u90 90),(R (R Z7376 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R Z1495 u125 125),(R Z5038 u15 15),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2290 u106 106),Z5523,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3001 57),Z6554,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4291 u90 90),(R (R Z7556 u64 64) u128 128),(R u14 Z658 14)⟩,⟨(R Z1763 u106 106),(R (R Z5129 u22 22) u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2493,(R Z5713 u106 106),Z2493,Z2493⟩,⟨Z3335,Z6809,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3677,Z7057,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),Z4656,Z7777,(R u4 Z989 4)⟩,⟨Z2004,Z5293,Z2004,Z2004⟩,⟨(R u53 Z2721 53),Z5962,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3863,(R (R Z7187 u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨Z1290,(R (R Z4957 u15 15) u91 91),Z1290,Z1290⟩,⟨Z2157,(R Z5412 u90 90),Z2157,Z2157⟩,⟨Z2892,Z6286,Z2892,Z2892⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4151 u22 22) u86 86) u106 106),(R (R Z7433 u64 64) u128 128),(R Z514 u15 15)⟩,⟨Z1571,(R (R (R Z5057 u22 22) u86 86) u90 90),Z1571,Z1571⟩,⟨(R u14 Z2363 14),(R Z5549 u106 106),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3068,(R (R Z6670 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R u14 Z677 14),(R (R Z4330 u91 91) u106 106),(R (R Z7596 u64 64) u128 128),(R u14 Z677 14)⟩,⟨Z1818,(R (R (R Z5151 u22 22) u86 86) u106 106),Z1818,Z1818⟩,⟨Z2585,Z5742,Z2585,Z2585⟩,⟨Z3413,Z6854,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3719,Z7078,(R u4 Z146 4)⟩,⟨(R Z1044 u22 22),Z4706,Z7823,(R Z1044 u22 22)⟩,⟨Z2033,(R (R Z5322 u90 90) u91 91),Z2033,Z2033⟩,⟨(R u117 Z2745 117),Z6042,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z333,Z3885,(R (R Z7271 u64 64) u128 128),Z333⟩,⟨Z1355,(R (R Z4992 u15 15) u106 106),Z1355,Z1355⟩,⟨(R u111 Z2220 111),(R Z5448 u91 91),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2926 57),Z6350,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4178 u22 22) u86 86),Z7475,(R u4 Z560 4)⟩,⟨(R u96 Z1638 96),(R (R (R (R Z5078 u22 22) u86 86) u90 90) u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u111 Z2433 111),Z5654,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3102,Z6734,Z3102,Z3102⟩⟩,⟨⟨Z758,Z4386,(R (R Z7642 u64 64) u128 128),Z758⟩,⟨(R u68 Z1859 68),(R (R Z5175 u22 22) u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2639,(R Z5775 u106 106),Z2639,Z2639⟩,⟨Z3489,Z6904,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3778,Z7122,(R u68 Z165 68)⟩,⟨Z1156,(R (R (R Z4917 u15 15) u22 22) u86 86),Z1156,Z1156⟩,⟨Z2066,(R Z5358 u90 90),Z2066,Z2066⟩,⟨(R u117 Z2785 117),Z6126,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4082 u15 15) u106 106),(R (R Z7331 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u96 Z1439 96),(R (R Z5014 u15 15) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2248,(R Z5478 u91 91),Z2248,Z2248⟩,⟨(R u57 Z2947 57),Z6462,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,Z4242,Z7516,Z599⟩,⟨(R u65 Z1694 65),(R (R (R Z5097 u22 22) u86 86) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2465,Z5679,Z2465,Z2465⟩,⟨(R (R Z3207 u125 125) u128 128),Z6775,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4513 u106 106),Z7699,(R u65 Z851 65)⟩,⟨Z1937,(R Z5196 u90 90),Z1937,Z1937⟩,⟨Z2669,Z5801,Z2669,Z2669⟩,⟨Z3563,Z6962,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,Z6976,(R u1 Z5 1)⟩,⟨Z879,(R Z4553 u106 106),(R (R Z7722 u64 64) u128 128),Z879⟩,⟨Z1948,(R Z5208 u91 91),Z1948,Z1948⟩,⟨Z2677,Z5811,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z170 68),Z3787,Z7131,(R u68 Z170 68)⟩,⟨Z1166,(R (R Z4922 u15 15) u91 91),Z1166,Z1166⟩,⟨Z2072,(R Z5366 u90 90),Z2072,Z2072⟩,⟨(R u53 Z2808 53),Z6146,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4100 u15 15),Z7344,(R u68 Z379 68)⟩,⟨Z1470,(R (R Z5019 u15 15) u106 106),Z1470,Z1470⟩,⟨Z2259,(R Z5490 u91 91),Z2259,Z2259⟩,⟨(R u57 Z2952 57),(R (R Z6490 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4254 u90 90) u91 91),Z7522,(R u109 Z638 109)⟩,⟨Z1718,(R (R Z5104 u22 22) u86 86),Z1718,Z1718⟩,⟨(R (R Z2477 u47 47) u64 64),Z5694,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R Z3233 u64 64),Z6782,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R (R Z7026 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z968 u91 91),(R Z4584 u106 106),Z7759,(R Z968 u91 91)⟩,⟨Z1972,(R Z5268 u106 106),Z1972,Z1972⟩,⟨Z2705,Z5858,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z213 65),Z3835,(R (R Z7151 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u96 Z1228 96),(R (R (R Z4942 u15 15) u90 90) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5397 u90 90),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u117 Z2846 117),Z6218,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z440,(R (R Z4133 u22 22) u86 86),(R (R Z7394 u64 64) u128 128),Z440⟩,⟨Z1500,(R Z5044 u15 15),Z1500,Z1500⟩,⟨(R u111 (R u109 Z2322 109) 111),(R Z5532 u106 106),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R u57 Z3012 57),(R (R Z6598 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4306 u90 90),Z7574,(R u14 Z663 14)⟩,⟨Z1788,(R (R Z5135 u22 22) u86 86),Z1788,Z1788⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5719,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3353,Z6829,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3691,Z7063,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),Z4676,Z7789,(R u68 Z1006 68)⟩,⟨Z2010,Z5303,Z2010,Z2010⟩,⟨(R u53 Z2728 53),Z5986,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z304,Z3874,Z7221,Z304⟩,⟨Z1302,(R (R Z4964 u15 15) u91 91),Z1302,Z1302⟩,⟨Z2162,(R Z5419 u91 91),Z2162,Z2162⟩,⟨Z2904,Z6306,Z2904,Z2904⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4164 u22 22) u86 86),Z7449,(R Z540 u91 91)⟩,⟨(R u96 Z1587 96),(R (R (R Z5063 u22 22) u86 86) u106 106),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u14 Z2368 14),Z5566,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3076,Z6694,Z3076,Z3076⟩⟩,⟨⟨Z736,(R Z4346 u91 91),Z7603,Z736⟩,⟨(R u4 Z1831 4),(R (R (R Z5156 u22 22) u86 86) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2606,(R Z5755 u106 106),Z2606,Z2606⟩,⟨Z3425,Z6870,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3727,Z7091,(R u4 Z151 4)⟩,⟨(R u117 Z1069 117),Z4726,(R (R Z7842 u64 64) u128 128),(R u117 Z1069 117)⟩,⟨Z2045,(R (R Z5330 u90 90) u106 106),Z2045,Z2045⟩,⟨Z2753,Z6074,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z341 4),(R Z3934 u106 106),(R (R Z7289 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1394,(R Z5001 u15 15),Z1394,Z1394⟩,⟨(R u111 Z2228 111),(R Z5460 u91 91),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z2932 121),(R (R Z6398 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4190 u90 90),Z7490,(R u68 Z574 68)⟩,⟨(R u96 Z1649 96),(R (R (R Z5084 u22 22) u86 86) u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u111 (R u109 Z2439 109) 111),(R Z5665 u106 106),(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6742,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u96 Z792 96),Z4418,(R (R Z7666 u64 64) u128 128),(R u96 Z792 96)⟩,⟨(R u53 Z1874 53),(R (R Z5180 u22 22) u86 86),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2649,(R Z5781 u106 106),Z2649,Z2649⟩,⟨Z3501,Z6927,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3582,(R (R Z6981 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R Z913 u86 86),(R Z4562 u106 106),Z7733,(R Z913 u86 86)⟩,⟨Z1957,(R Z5219 u91 91),Z1957,Z1957⟩,⟨Z2689,Z5816,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z174 68),Z3797,(R (R Z7136 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1178,(R (R Z4927 u15 15) u106 106),Z1178,Z1178⟩,⟨Z2078,(R (R Z5373 u90 90) u106 106),Z2078,Z2078⟩,⟨(R u53 Z2818 53),Z6154,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4112 u15 15),Z7358,(R u1 Z392 1)⟩,⟨Z1475,(R Z5024 u15 15),Z1475,Z1475⟩,⟨Z2268,(R Z5496 u91 91),Z2268,Z2268⟩,⟨(R u57 Z2956 57),Z6506,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4270 u90 90),Z7532,(R u109 Z645 109)⟩,⟨Z1735,(R (R Z5109 u22 22) u86 86),Z1735,Z1735⟩,⟨(R u111 Z2481 111),Z5699,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨(R u111 Z3256 111),Z6787,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,Z7038,(R u65 Z31 65)⟩,⟨(R u4 Z976 4),Z4600,Z7769,(R u4 Z976 4)⟩,⟨Z1976,(R Z5274 u106 106),Z1976,Z1976⟩,⟨Z2710,Z5864,Z2710,Z2710⟩⟩,⟨⟨Z225,Z3841,(R (R Z7162 u64 64) u128 128),Z225⟩,⟨(R u57 Z1242 57),(R (R Z4949 u15 15) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,(R Z5402 u90 90),Z2145,Z2145⟩,⟨Z2859,Z6246,Z2859,Z2859⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4143 u22 22) u86 86),Z7412,(R u14 Z459 14)⟩,⟨(R u14 Z1519 14),(R Z5049 u15 15),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u111 (R u109 Z2336 109) 111),Z5538,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R u121 Z3026 121),Z6634,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4314 u91 91),Z7580,(R u14 Z667 14)⟩,⟨Z1805,(R (R Z5139 u22 22) u86 86),Z1805,Z1805⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5723,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3373,Z6843,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3708,Z7070,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),Z4682,Z7797,(R u68 Z1013 68)⟩,⟨(R u111 Z2018 111),Z5311,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u53 Z2736 53),Z6006,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z317,Z3878,Z7242,Z317⟩,⟨Z1312,(R (R Z4969 u15 15) u106 106),Z1312,Z1312⟩,⟨Z2198,(R Z5427 u91 91),Z2198,Z2198⟩,⟨(R Z2909 u128 128),Z6322,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4168 u22 22) u86 86),Z7459,(R Z545 u91 91)⟩,⟨Z1594,(R (R Z5068 u22 22) u86 86),Z1594,Z1594⟩,⟨Z2388,Z5571,Z2388,Z2388⟩,⟨Z3092,Z6716,Z3092,Z3092⟩⟩,⟨⟨(R u111 Z741 111),(R Z4353 u91 91),(R (R Z7617 u64 64) u128 128),(R u111 Z741 111)⟩,⟨(R u4 Z1837 4),(R (R Z5161 u22 22) u86 86),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2610,(R Z5760 u106 106),Z2610,Z2610⟩,⟨Z3441,(R (R Z6883 u64 64) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3759,(R (R Z7106 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1132,(R (R (R Z4907 u15 15) u22 22) u86 86),Z1132,Z1132⟩,⟨Z2055,(R Z5338 u90 90),Z2055,Z2055⟩,⟨(R u53 Z2758 53),(R (R Z6098 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4052 u15 15) u22 22) u86 86),Z7298,(R u4 Z351 4)⟩,⟨Z1409,(R Z5006 u15 15),Z1409,Z1409⟩,⟨(R u111 Z2234 111),(R (R Z5468 u91 91) u106 106),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z2937 121),Z6422,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4213 u106 106),Z7501,(R u68 Z583 68)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R (R Z5088 u22 22) u86 86) u91 91),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u111 (R u109 Z2443 109) 111),(R Z5669 u106 106),(R u111 (R u109 Z2443 109) 111),(R u111 (R u109 Z2443 109) 111)⟩,⟨(R Z3181 u64 64),(R (R Z6747 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z806 u78 78),Z4480,(R (R Z7684 u64 64) u128 128),(R Z806 u78 78)⟩,⟨(R u117 Z1907 117),(R (R Z5184 u22 22) u86 86),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2661,(R Z5786 u106 106),Z2661,Z2661⟩,⟨Z3539,Z6940,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z6997,(R u1 Z18 1)⟩,⟨Z917,(R Z4568 u106 106),Z7739,Z917⟩,⟨Z1963,(R Z5248 u106 106),Z1963,Z1963⟩,⟨Z2694,Z5845,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z181 1),Z3806,Z7140,(R u1 Z181 1)⟩,⟨Z1182,(R Z4932 u15 15),Z1182,Z1182⟩,⟨Z2082,(R (R Z5380 u90 90) u106 106),Z2082,Z2082⟩,⟨(R u53 Z2822 53),Z6170,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4122 u22 22) u86 86),Z7366,(R u65 Z421 65)⟩,⟨Z1481,(R Z5028 u15 15),Z1481,Z1481⟩,⟨Z2285,(R Z5507 u91 91),Z2285,Z2285⟩,⟨(R (R Z2998 u90 90) u106 106),(R (R Z6530 u64 64) u128 128),(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4278 u90 90),Z7540,(R u14 Z655 14)⟩,⟨(R Z1760 u106 106),(R (R Z5114 u22 22) u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u111 Z2487 111),Z5706,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3319,Z6798,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3651,(R (R Z7052 u64 64) u128 128),Z35⟩,⟨(R u4 Z984 4),Z4610,Z7774,(R u4 Z984 4)⟩,⟨(R Z1998 u47 47),Z5282,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2716,Z5869,Z2716,Z2716⟩⟩,⟨⟨(R Z251 u22 22),Z3860,(R (R Z7169 u64 64) u128 128),(R Z251 u22 22)⟩,⟨(R u121 Z1279 121),(R (R Z4954 u15 15) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2150,(R Z5407 u90 90),Z2150,Z2150⟩,⟨(R Z2881 u64 64),Z6270,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4147 u22 22) u86 86),Z7428,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1564,(R Z5054 u15 15),Z1564,Z1564⟩,⟨Z2360,(R Z5544 u106 106),Z2360,Z2360⟩,⟨(R u121 Z3037 121),Z6654,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z671 14),(R Z4326 u91 91),(R (R Z7587 u64 64) u128 128),(R u14 Z671 14)⟩,⟨Z1815,(R (R Z5146 u22 22) u86 86),Z1815,Z1815⟩,⟨Z2576,Z5736,Z2576,Z2576⟩,⟨Z3385,Z6848,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3715,Z7074,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),Z4696,(R (R Z7814 u64 64) u128 128),(R u53 Z1038 53)⟩,⟨Z2026,(R (R (R Z5317 u90 90) u91 91) u106 106),Z2026,Z2026⟩,⟨(R u117 Z2741 117),(R (R Z6026 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z329,Z3882,Z7257,Z329⟩,⟨Z1346,(R Z4977 u15 15),Z1346,Z1346⟩,⟨(R Z2214 u47 47),(R (R Z5444 u91 91) u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z2920 57),Z6342,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4172 u22 22) u86 86),Z7469,(R u4 Z554 4)⟩,⟨(R u96 Z1634 96),(R (R (R Z5074 u22 22) u86 86) u90 90),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z5583,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨(R Z3099 u128 128),(R (R Z6730 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u111 Z749 111),(R Z4368 u91 91),(R (R Z7632 u64 64) u128 128),(R u111 Z749 111)⟩,⟨(R u68 Z1853 68),(R (R Z5172 u22 22) u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2634,(R Z5772 u106 106),Z2634,Z2634⟩,⟨Z3469,Z6899,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3763,Z7118,(R u68 Z162 68)⟩,⟨Z1146,(R (R (R Z4912 u15 15) u22 22) u86 86),Z1146,Z1146⟩,⟨Z2062,(R Z5354 u90 90),Z2062,Z2062⟩,⟨(R u117 Z2781 117),Z6118,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4068 u15 15),(R (R Z7319 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R Z1419 u32 32),(R Z5010 u15 15),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2243,(R Z5474 u91 91),Z2243,Z2243⟩,⟨(R u121 Z2944 121),Z6442,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4234,(R (R Z7511 u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R u1 Z1663 1),(R (R (R Z5093 u22 22) u86 86) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2447 111),Z5675,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3204,Z6769,Z3204,Z3204⟩⟩,⟨⟨(R u65 Z843 65),Z4496,(R (R Z7696 u64 64) u128 128),(R u65 Z843 65)⟩,⟨Z1924,(R (R Z5189 u22 22) u86 86),Z1924,Z1924⟩,⟨Z2666,Z5797,Z2666,Z2666⟩,⟨Z3547,Z6954,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,Z7007,(R u65 Z23 65)⟩,⟨Z956,(R Z4578 u106 106),(R (R Z7747 u64 64) u128 128),Z956⟩,⟨Z1968,Z5261,Z1968,Z1968⟩,⟨Z2700,Z5852,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z206 65),Z3828,Z7145,(R u65 Z206 65)⟩,⟨(R u96 Z1213 96),(R Z4936 u15 15),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2093 57),(R Z5386 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2836 117),Z6186,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4128 u22 22) u86 86) u90 90),(R (R Z7382 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R Z1496 u125 125),(R Z5040 u15 15),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2291 u106 106),Z5525,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3002 57),Z6555,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4294 u90 90),(R (R Z7560 u64 64) u128 128),(R u14 Z659 14)⟩,⟨(R Z1764 u106 106),(R (R Z5131 u22 22) u86 86),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2495,(R Z5714 u106 106),Z2495,Z2495⟩,⟨Z3337,Z6813,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3683,Z7058,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),Z4663,(R (R Z7781 u64 64) u128 128),(R u4 Z990 4)⟩,⟨(R u111 Z2005 111),Z5296,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2722 53),Z5966,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3864,Z7191,(R (R Z280 u78 78) u86 86)⟩,⟨Z1291,(R (R Z4959 u15 15) u91 91),Z1291,Z1291⟩,⟨Z2158,(R Z5413 u90 90),Z2158,Z2158⟩,⟨Z2895,(R (R Z6290 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4154 u22 22) u86 86),Z7435,(R Z515 u15 15)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R (R Z5058 u22 22) u86 86) u91 91),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u14 Z2364 14),(R Z5550 u106 106),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3072,Z6674,Z3072,Z3072⟩⟩,⟨⟨(R u14 Z678 14),(R (R Z4332 u91 91) u106 106),Z7597,(R u14 Z678 14)⟩,⟨(R u4 Z1822 4),(R (R (R Z5152 u22 22) u86 86) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2598,Z5744,Z2598,Z2598⟩,⟨Z3417,(R (R Z6855 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3721,(R (R Z7081 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u117 Z1062 117),Z4708,(R (R Z7826 u64 64) u128 128),(R u117 Z1062 117)⟩,⟨Z2036,(R (R Z5323 u90 90) u91 91),Z2036,Z2036⟩,⟨(R u117 Z2747 117),Z6046,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z334,Z3886,Z7273,Z334⟩,⟨Z1358,(R Z4995 u15 15),Z1358,Z1358⟩,⟨(R u111 Z2221 111),(R Z5450 u91 91),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2927 57),Z6358,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4181 u22 22) u86 86),(R (R Z7478 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u96 Z1640 96),(R (R (R Z5079 u22 22) u86 86) u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u111 Z2434 111),Z5657,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨(R Z3103 u128 128),Z6737,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u14 Z771 14),Z4394,(R (R Z7651 u64 64) u128 128),(R u14 Z771 14)⟩,⟨(R u68 Z1860 68),(R (R Z5176 u22 22) u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2645,(R Z5776 u106 106),Z2645,Z2645⟩,⟨Z3491,Z6910,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3780,Z7124,(R u68 Z166 68)⟩,⟨Z1158,(R (R (R Z4918 u15 15) u22 22) u86 86),Z1158,Z1158⟩,⟨Z2067,(R Z5359 u90 90),Z2067,Z2067⟩,⟨(R u117 Z2787 117),Z6130,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4084 u15 15) u106 106),Z7338,(R u68 Z372 68)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z5015 u15 15) u106 106),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2253,(R Z5479 u91 91),Z2253,Z2253⟩,⟨(R u57 Z2948 57),Z6466,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z605 14),Z4244,Z7517,(R u14 Z605 14)⟩,⟨(R u65 Z1698 65),(R (R (R Z5098 u22 22) u86 86) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2467,Z5687,Z2467,Z2467⟩,⟨(R (R Z3208 u125 125) u128 128),Z6777,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4514 u106 106),Z7700,(R u65 Z854 65)⟩,⟨Z1939,(R Z5197 u90 90),Z1939,Z1939⟩,⟨Z2670,Z5802,Z2670,Z2670⟩,⟨Z3564,Z6965,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3574,Z6977,(R u1 Z7 1)⟩,⟨(R Z885 u22 22),(R Z4554 u106 106),(R (R Z7726 u64 64) u128 128),(R Z885 u22 22)⟩,⟨Z1949,(R (R Z5212 u91 91) u106 106),Z1949,Z1949⟩,⟨Z2678,Z5813,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z171 68),Z3789,Z7132,(R u68 Z171 68)⟩,⟨Z1167,(R Z4923 u15 15),Z1167,Z1167⟩,⟨Z2073,(R Z5369 u90 90),Z2073,Z2073⟩,⟨(R u53 Z2809 53),Z6149,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z384,(R Z4104 u15 15),Z7349,Z384⟩,⟨Z1472,(R (R Z5020 u15 15) u106 106),Z1472,Z1472⟩,⟨Z2264,(R Z5492 u91 91),Z2264,Z2264⟩,⟨(R u57 Z2953 57),Z6494,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u109 Z640 109),(R Z4258 u90 90),Z7525,(R u109 Z640 109)⟩,⟨Z1724,(R (R (R Z5105 u22 22) u86 86) u106 106),Z1724,Z1724⟩,⟨(R (R Z2478 u47 47) u64 64),Z5695,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6783,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R (R Z7030 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z969 u91 91),(R Z4586 u106 106),(R (R Z7762 u64 64) u128 128),(R Z969 u91 91)⟩,⟨Z1973,(R Z5271 u106 106),Z1973,Z1973⟩,⟨Z2706,Z5859,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z214 65),Z3837,(R (R Z7157 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R Z1231 u86 86),(R (R Z4943 u15 15) u90 90),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5398 u90 90),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u117 Z2847 117),Z6226,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u14 Z446 14),(R (R Z4134 u22 22) u86 86),(R (R Z7397 u64 64) u128 128),(R u14 Z446 14)⟩,⟨(R u14 Z1506 14),(R Z5046 u15 15),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z5533,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R u57 Z3013 57),Z6602,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4309 u90 90),Z7576,(R u14 Z664 14)⟩,⟨Z1789,(R (R Z5136 u22 22) u86 86),Z1789,Z1789⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5720,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3355,Z6830,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3692,Z7064,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),Z4678,(R (R Z7790 u64 64) u128 128),(R u68 Z1008 68)⟩,⟨(R u111 Z2011 111),Z5305,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2729 53),Z5990,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3875,Z7225,(R Z306 u15 15)⟩,⟨Z1305,(R (R Z4965 u15 15) u91 91),Z1305,Z1305⟩,⟨Z2189,(R Z5420 u91 91),Z2189,Z2189⟩,⟨(R Z2906 u128 128),Z6310,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z541,(R (R Z4165 u22 22) u86 86),(R (R Z7452 u64 64) u128 128),Z541⟩,⟨(R u96 Z1588 96),(R (R Z5064 u22 22) u86 86),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u109 Z2376 109),Z5567,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3086,(R (R Z6697 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u111 Z738 111),(R Z4348 u91 91),(R (R Z7604 u64 64) u128 128),(R u111 Z738 111)⟩,⟨(R u4 Z1833 4),(R (R Z5158 u22 22) u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2607,(R Z5757 u106 106),Z2607,Z2607⟩,⟨Z3427,(R (R Z6873 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3729,(R (R Z7094 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R Z1070 u86 86),(R (R (R Z4904 u15 15) u22 22) u86 86),(R (R Z7845 u64 64) u128 128),(R Z1070 u86 86)⟩,⟨Z2047,(R Z5331 u90 90),Z2047,Z2047⟩,⟨(R u53 Z2754 53),Z6077,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3958,(R (R Z7292 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1396,(R (R Z5002 u15 15) u106 106),Z1396,Z1396⟩,⟨Z2230,(R Z5461 u91 91),Z2230,Z2230⟩,⟨(R u121 Z2933 121),Z6402,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4194 u91 91),Z7491,(R u68 Z577 68)⟩,⟨(R u96 Z1653 96),(R (R (R Z5085 u22 22) u86 86) u90 90),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u111 (R u109 Z2440 109) 111),(R Z5666 u106 106),(R u111 (R u109 Z2440 109) 111),(R u111 (R u109 Z2440 109) 111)⟩,⟨Z3158,Z6743,Z3158,Z3158⟩⟩,⟨⟨(R u96 Z794 96),Z4472,(R (R Z7672 u64 64) u128 128),(R u96 Z794 96)⟩,⟨(R u117 Z1900 117),(R (R Z5181 u22 22) u86 86),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2658,(R Z5782 u106 106),Z2658,Z2658⟩,⟨Z3503,(R (R Z6931 u64 64) u128 128),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3585,Z6983,(R u1 Z14 1)⟩,⟨(R Z914 u90 90),(R Z4563 u106 106),Z7735,(R Z914 u90 90)⟩,⟨Z1959,Z5224,Z1959,Z1959⟩,⟨Z2690,Z5838,Z2690,Z2690⟩⟩,⟨⟨Z175,Z3799,Z7137,Z175⟩,⟨Z1179,(R Z4928 u15 15),Z1179,Z1179⟩,⟨Z2079,(R (R Z5376 u90 90) u106 106),Z2079,Z2079⟩,⟨(R u53 Z2819 53),Z6162,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4113 u15 15),Z7360,(R u1 Z398 1)⟩,⟨Z1476,(R Z5025 u15 15),Z1476,Z1476⟩,⟨Z2274,(R Z5498 u91 91),Z2274,Z2274⟩,⟨(R u121 Z2973 121),Z6514,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4271 u90 90),Z7533,(R Z646 u78 78)⟩,⟨Z1736,(R (R Z5110 u22 22) u86 86),Z1736,Z1736⟩,⟨(R u111 Z2482 111),Z5701,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨(R u111 Z3257 111),Z6789,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,Z7042,(R u65 Z32 65)⟩,⟨(R u4 Z978 4),Z4604,Z7770,(R u4 Z978 4)⟩,⟨Z1977,(R Z5275 u106 106),Z1977,Z1977⟩,⟨Z2713,Z5865,Z2713,Z2713⟩⟩,⟨⟨Z228,Z3854,Z7163,Z228⟩,⟨(R u57 Z1245 57),(R (R Z4950 u15 15) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2147,(R Z5403 u90 90),Z2147,Z2147⟩,⟨Z2875,Z6250,Z2875,Z2875⟩⟩,⟨⟨Z464,(R (R Z4144 u22 22) u86 86),Z7414,Z464⟩,⟨(R u96 Z1530 96),(R Z5050 u15 15),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R u109 Z2346 109) u125 125),Z5539,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R u121 Z3027 121),Z6638,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u14 Z668 14),(R Z4321 u91 91),Z7582,(R u14 Z668 14)⟩,⟨Z1808,(R (R Z5141 u22 22) u86 86),Z1808,Z1808⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5724,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3375,Z6844,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3710,Z7071,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),Z4683,Z7798,(R u68 Z1015 68)⟩,⟨(R u111 Z2020 111),(R (R Z5313 u90 90) u91 91),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u117 Z2737 117),Z6010,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z321,Z3879,(R (R Z7247 u64 64) u128 128),Z321⟩,⟨Z1313,(R Z4972 u15 15),Z1313,Z1313⟩,⟨Z2204,(R Z5428 u91 91),Z2204,Z2204⟩,⟨(R Z2910 u128 128),Z6326,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z546,(R (R Z4169 u22 22) u86 86),(R (R Z7460 u64 64) u128 128),Z546⟩,⟨Z1599,(R (R Z5069 u22 22) u86 86),Z1599,Z1599⟩,⟨(R (R Z2400 u78 78) u106 106),Z5573,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3093,Z6719,Z3093,Z3093⟩⟩,⟨⟨(R u111 Z744 111),(R Z4358 u91 91),(R (R Z7622 u64 64) u128 128),(R u111 Z744 111)⟩,⟨(R u4 Z1838 4),(R (R Z5162 u22 22) u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2611,(R Z5768 u106 106),Z2611,Z2611⟩,⟨Z3443,Z6888,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3760,Z7113,(R u68 Z159 68)⟩,⟨Z1134,(R (R (R Z4909 u15 15) u22 22) u86 86),Z1134,Z1134⟩,⟨Z2056,(R Z5339 u90 90),Z2056,Z2056⟩,⟨(R u53 Z2759 53),Z6106,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4056 u15 15),Z7301,(R u4 Z352 4)⟩,⟨Z1410,(R Z5007 u15 15),Z1410,Z1410⟩,⟨Z2235,(R (R Z5469 u91 91) u106 106),Z2235,Z2235⟩,⟨(R u121 Z2938 121),Z6425,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4216 u106 106),Z7503,(R u68 Z586 68)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R (R Z5090 u22 22) u86 86) u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u111 Z2444 111),(R Z5670 u106 106),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R Z3182 u64 64),(R (R Z6763 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4490,(R (R Z7687 u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5186 u22 22) u86 86),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2662,(R Z5787 u106 106),Z2662,Z2662⟩,⟨Z3540,Z6941,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,Z6999,(R u65 Z20 65)⟩,⟨Z935,(R Z4570 u106 106),(R (R Z7740 u64 64) u128 128),Z935⟩,⟨Z1964,Z5249,Z1964,Z1964⟩,⟨Z2697,Z5846,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z182 1),Z3823,Z7141,(R u1 Z182 1)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4933 u15 15),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2083,(R Z5383 u90 90),Z2083,Z2083⟩,⟨(R u117 Z2833 117),Z6174,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4124 u22 22) u86 86),(R (R Z7369 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1485,(R Z5036 u15 15),Z1485,Z1485⟩,⟨Z2287,Z5521,Z2287,Z2287⟩,⟨Z2999,Z6534,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z656 14),(R Z4286 u90 90),(R (R Z7551 u64 64) u128 128),(R u14 Z656 14)⟩,⟨Z1761,(R (R Z5127 u22 22) u86 86),Z1761,Z1761⟩,⟨(R u111 Z2489 111),(R Z5708 u106 106),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3325,Z6800,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3674,Z7053,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),Z4611,(R (R Z7775 u64 64) u128 128),(R u4 Z986 4)⟩,⟨Z2000,Z5284,Z2000,Z2000⟩,⟨Z2717,Z5954,Z2717,Z2717⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3861,(R (R Z7172 u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨(R u121 Z1280 121),(R (R Z4955 u15 15) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,(R Z5408 u90 90),Z2151,Z2151⟩,⟨(R Z2883 u64 64),Z6274,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z4149 u22 22) u86 86) u106 106),Z7429,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1566,(R Z5055 u15 15),Z1566,Z1566⟩,⟨(R u14 Z2361 14),(R Z5547 u106 106),(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R u121 Z3039 121),Z6658,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4327 u91 91),Z7588,(R u14 Z672 14)⟩,⟨Z1816,(R (R (R Z5148 u22 22) u86 86) u106 106),Z1816,Z1816⟩,⟨Z2581,Z5737,Z2581,Z2581⟩,⟨Z3386,Z6851,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3716,Z7076,(R u4 Z144 4)⟩,⟨(R u53 Z1041 53),Z4698,(R (R Z7817 u64 64) u128 128),(R u53 Z1041 53)⟩,⟨Z2030,(R (R Z5318 u90 90) u91 91),Z2030,Z2030⟩,⟨(R u117 Z2742 117),Z6030,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z330,Z3883,Z7259,Z330⟩,⟨Z1347,(R Z4978 u15 15),Z1347,Z1347⟩,⟨(R Z2215 u47 47),(R Z5445 u91 91),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2921 57),(R (R Z6345 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4174 u22 22) u86 86),(R (R Z7473 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R u96 Z1635 96),(R (R (R Z5076 u22 22) u86 86) u90 90),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u111 (R u109 Z2431 109) 111),Z5585,(R u111 (R u109 Z2431 109) 111),(R u111 (R u109 Z2431 109) 111)⟩,⟨(R Z3100 u128 128),Z6732,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u111 Z750 111),Z4378,Z7639,(R u111 Z750 111)⟩,⟨(R u68 Z1854 68),(R (R Z5173 u22 22) u86 86),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2635,(R Z5773 u106 106),Z2635,Z2635⟩,⟨Z3471,(R (R Z6900 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3775,Z7119,(R u68 Z163 68)⟩,⟨Z1151,(R (R (R Z4914 u15 15) u22 22) u86 86),Z1151,Z1151⟩,⟨Z2064,(R Z5356 u90 90),Z2064,Z2064⟩,⟨(R u117 Z2782 117),Z6119,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4077 u15 15),Z7323,(R u68 Z366 68)⟩,⟨(R Z1420 u32 32),(R Z5011 u15 15),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2245,(R Z5476 u91 91),Z2245,Z2245⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z6446 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z592 68),Z4237,Z7513,(R u68 Z592 68)⟩,⟨(R u1 Z1668 1),(R (R (R Z5095 u22 22) u86 86) u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u111 Z2452 111),Z5676,(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨(R (R Z3205 u125 125) u128 128),Z6773,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4498,Z7697,(R u65 Z845 65)⟩,⟨Z1931,(R (R Z5191 u22 22) u86 86),Z1931,Z1931⟩,⟨Z2667,Z5798,Z2667,Z2667⟩,⟨Z3548,Z6957,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3609,(R (R Z7008 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z964 u91 91),(R Z4579 u106 106),Z7750,(R Z964 u91 91)⟩,⟨Z1969,Z5263,Z1969,Z1969⟩,⟨Z2701,Z5854,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z207 65),Z3829,Z7146,(R u65 Z207 65)⟩,⟨(R u96 Z1216 96),(R (R (R Z4937 u15 15) u90 90) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2097 57),(R Z5387 u90 90),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2843 117),Z6190,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4129 u22 22) u86 86) u91 91),Z7384,(R u65 Z430 65)⟩,⟨(R Z1497 u125 125),(R Z5041 u15 15),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2292 u106 106),Z5526,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3003 57),(R (R Z6566 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4298 u90 90),(R (R Z7563 u64 64) u128 128),(R u14 Z660 14)⟩,⟨Z1765,(R (R Z5132 u22 22) u86 86),Z1765,Z1765⟩,⟨Z2498,(R Z5715 u106 106),Z2498,Z2498⟩,⟨Z3341,(R (R Z6817 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3684,Z7059,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),Z4666,Z7785,(R u68 Z999 68)⟩,⟨Z2007,Z5297,Z2007,Z2007⟩,⟨(R u53 Z2724 53),Z5970,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z281,Z3866,Z7197,Z281⟩,⟨Z1293,(R (R Z4960 u15 15) u91 91),Z1293,Z1293⟩,⟨Z2159,(R Z5414 u90 90),Z2159,Z2159⟩,⟨Z2897,Z6294,Z2897,Z2897⟩⟩,⟨⟨Z517,(R (R Z4155 u22 22) u86 86),Z7439,Z517⟩,⟨(R u96 Z1581 96),(R (R Z5059 u22 22) u86 86),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2365,Z5552,Z2365,Z2365⟩,⟨(R Z3073 u64 64),Z6682,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z732,(R Z4333 u91 91),Z7599,Z732⟩,⟨(R u4 Z1825 4),(R (R (R Z5153 u22 22) u86 86) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2599,Z5746,Z2599,Z2599⟩,⟨Z3420,Z6859,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3722,Z7086,(R u4 Z148 4)⟩,⟨(R u117 Z1064 117),Z4721,(R (R Z7829 u64 64) u128 128),(R u117 Z1064 117)⟩,⟨Z2038,(R (R Z5326 u90 90) u91 91),Z2038,Z2038⟩,⟨(R u117 Z2748 117),Z6050,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z3903 u22 22) u86 86),(R (R Z7277 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1363,(R Z4998 u15 15),Z1363,Z1363⟩,⟨(R u111 Z2222 111),(R Z5455 u91 91),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2928 57),Z6362,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4182 u22 22) u86 86),(R (R Z7482 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R u96 Z1643 96),(R (R (R Z5081 u22 22) u86 86) u90 90),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u111 Z2436 111),Z5660,(R u111 Z2436 111),(R u111 Z2436 111)⟩,⟨(R Z3104 u128 128),Z6738,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u14 Z773 14),Z4396,Z7652,(R u14 Z773 14)⟩,⟨(R u68 Z1862 68),(R (R Z5177 u22 22) u86 86),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2646,(R Z5777 u106 106),Z2646,Z2646⟩,⟨Z3495,(R (R Z6916 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3782,(R (R Z7127 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1161,(R (R (R Z4919 u15 15) u22 22) u86 86),Z1161,Z1161⟩,⟨Z2068,(R Z5360 u90 90),Z2068,Z2068⟩,⟨(R Z2805 u86 86),Z6133,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4085 u15 15),Z7339,(R u68 Z373 68)⟩,⟨Z1447,(R (R Z5016 u15 15) u106 106),Z1447,Z1447⟩,⟨Z2254,(R Z5480 u91 91),Z2254,Z2254⟩,⟨(R u57 Z2949 57),Z6470,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u14 Z607 14),Z4246,Z7518,(R u14 Z607 14)⟩,⟨(R u65 Z1700 65),(R (R (R Z5100 u22 22) u86 86) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2469,Z5691,Z2469,Z2469⟩,⟨(R Z3209 u125 125),(R (R Z6778 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z859,Z4541,Z7703,Z859⟩,⟨Z1942,(R Z5201 u90 90),Z1942,Z1942⟩,⟨Z2671,Z5806,Z2671,Z2671⟩,⟨Z3566,Z6967,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,Z6978,(R u1 Z8 1)⟩,⟨(R Z887 u22 22),(R Z4555 u106 106),(R (R Z7729 u64 64) u128 128),(R Z887 u22 22)⟩,⟨Z1950,(R Z5215 u91 91),Z1950,Z1950⟩,⟨Z2681,Z5814,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z172 68),Z3793,Z7133,(R u68 Z172 68)⟩,⟨Z1176,(R Z4925 u15 15),Z1176,Z1176⟩,⟨Z2076,(R Z5370 u90 90),Z2076,Z2076⟩,⟨(R u53 Z2810 53),Z6150,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z387,(R Z4105 u15 15),(R (R Z7352 u64 64) u128 128),Z387⟩,⟨Z1473,(R Z5022 u15 15),Z1473,Z1473⟩,⟨Z2266,(R Z5493 u91 91),Z2266,Z2266⟩,⟨(R u57 Z2954 57),Z6498,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4266 u90 90),(R (R Z7530 u64 64) u128 128),(R u109 Z641 109)⟩,⟨Z1729,(R (R Z5106 u22 22) u86 86),Z1729,Z1729⟩,⟨(R (R Z2479 u47 47) u64 64),Z5697,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6784,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R (R Z7033 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z970,Z4595,(R (R Z7765 u64 64) u128 128),Z970⟩,⟨Z1974,(R Z5272 u106 106),Z1974,Z1974⟩,⟨Z2707,Z5860,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z218 65),Z3839,Z7158,(R u65 Z218 65)⟩,⟨Z1235,(R (R Z4945 u15 15) u90 90),Z1235,Z1235⟩,⟨Z2138,(R Z5399 u90 90),Z2138,Z2138⟩,⟨(R u117 Z2848 117),(R (R Z6230 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z4141 u22 22) u86 86),Z7402,(R u14 Z447 14)⟩,⟨Z1507,(R Z5047 u15 15),Z1507,Z1507⟩,⟨(R u111 (R u109 Z2325 109) 111),Z5535,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R u57 Z3014 57),(R (R Z6626 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z665 14),(R Z4310 u90 90),(R (R Z7577 u64 64) u128 128),(R u14 Z665 14)⟩,⟨Z1799,(R (R Z5137 u22 22) u86 86),Z1799,Z1799⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5721,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3357,Z6835,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3696,Z7066,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),Z4679,(R (R Z7793 u64 64) u128 128),(R u68 Z1010 68)⟩,⟨(R u111 Z2012 111),Z5306,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2732 53),Z5994,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z310,Z3876,(R (R Z7226 u64 64) u128 128),Z310⟩,⟨Z1310,(R Z4967 u15 15),Z1310,Z1310⟩,⟨Z2191,(R Z5422 u91 91),Z2191,Z2191⟩,⟨(R Z2907 u128 128),Z6314,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4166 u22 22) u86 86),Z7453,(R Z543 u91 91)⟩,⟨(R u96 Z1589 96),(R (R Z5066 u22 22) u86 86),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u109 Z2377 109),Z5568,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3087,(R (R Z6698 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z739,(R Z4350 u91 91),(R (R Z7611 u64 64) u128 128),Z739⟩,⟨(R u4 Z1834 4),(R (R Z5159 u22 22) u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2608,(R Z5758 u106 106),Z2608,Z2608⟩,⟨Z3428,(R (R Z6877 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3756,Z7098,(R u4 Z154 4)⟩,⟨Z1129,(R (R (R (R Z4905 u15 15) u22 22) u86 86) u90 90),(R (R Z7851 u64 64) u128 128),Z1129⟩,⟨Z2052,(R Z5333 u90 90),Z2052,Z2052⟩,⟨(R u53 Z2755 53),Z6078,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3963,Z7295,(R u4 Z346 4)⟩,⟨Z1398,(R Z5003 u15 15),Z1398,Z1398⟩,⟨(R u111 Z2232 111),(R (R Z5464 u91 91) u106 106),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z2934 121),Z6406,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4206,Z7492,(R u68 Z580 68)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R (R Z5086 u22 22) u86 86) u90 90),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u111 (R u109 Z2441 109) 111),(R Z5667 u106 106),(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨(R Z3179 u64 64),Z6744,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4473 u106 106),(R (R Z7677 u64 64) u128 128),(R u96 Z803 96)⟩,⟨(R u117 Z1903 117),(R (R Z5182 u22 22) u86 86),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2659,(R Z5783 u106 106),Z2659,Z2659⟩,⟨Z3517,Z6933,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3586,Z6990,(R u1 Z15 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4564 u106 106),Z7736,(R (R Z915 u86 86) u90 90)⟩,⟨Z1961,Z5228,Z1961,Z1961⟩,⟨Z2692,Z5841,Z2692,Z2692⟩⟩,⟨⟨(R u1 Z176 1),Z3800,Z7138,(R u1 Z176 1)⟩,⟨Z1180,(R Z4930 u15 15),Z1180,Z1180⟩,⟨Z2080,(R (R Z5378 u90 90) u106 106),Z2080,Z2080⟩,⟨(R u53 Z2820 53),(R (R Z6165 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4116 u15 15),(R (R Z7361 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1478,(R Z5026 u15 15),Z1478,Z1478⟩,⟨Z2276,(R Z5500 u91 91),Z2276,Z2276⟩,⟨(R u121 Z2974 121),Z6526,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4273 u90 90) u106 106),Z7537,(R u14 Z653 14)⟩,⟨Z1744,(R (R Z5111 u22 22) u86 86),Z1744,Z1744⟩,⟨(R u111 Z2484 111),Z5704,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z6792 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,Z7044,(R u65 Z33 65)⟩,⟨(R u4 Z980 4),Z4608,Z7771,(R u4 Z980 4)⟩,⟨Z1984,Z5278,Z1984,Z1984⟩,⟨Z2714,Z5866,Z2714,Z2714⟩⟩,⟨⟨(R u14 Z237 14),Z3858,(R (R Z7166 u64 64) u128 128),(R u14 Z237 14)⟩,⟨(R u57 Z1248 57),(R (R Z4951 u15 15) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2148,(R Z5404 u90 90),Z2148,Z2148⟩,⟨Z2878,Z6254,Z2878,Z2878⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4145 u22 22) u86 86),Z7418,(R (R Z487 u78 78) u90 90)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z5052 u15 15),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2348,Z5541,Z2348,Z2348⟩,⟨(R u121 Z3028 121),Z6646,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4322 u91 91),Z7583,(R u14 Z669 14)⟩,⟨Z1813,(R (R Z5142 u22 22) u86 86),Z1813,Z1813⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5732,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3382,Z6846,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3712,Z7072,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),Z4688,(R (R Z7802 u64 64) u128 128),(R u68 Z1016 68)⟩,⟨(R u111 Z2021 111),(R (R Z5315 u90 90) u91 91),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2738 117),Z6014,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z327,Z3880,Z7253,Z327⟩,⟨Z1342,(R Z4975 u15 15),Z1342,Z1342⟩,⟨(R Z2210 u47 47),(R Z5429 u91 91),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z2911 u128 128),Z6330,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4170 u22 22) u86 86),(R (R Z7467 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R Z1605 u91 91),(R (R Z5072 u22 22) u86 86),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z5576,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨Z3094,Z6725,Z3094,Z3094⟩⟩,⟨⟨(R u111 Z746 111),(R Z4362 u91 91),(R (R Z7626 u64 64) u128 128),(R u111 Z746 111)⟩,⟨(R u68 Z1848 68),(R (R Z5163 u22 22) u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2613,(R Z5769 u106 106),Z2613,Z2613⟩,⟨Z3454,Z6892,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3761,Z7114,(R u68 Z160 68)⟩,⟨Z1135,(R (R (R Z4910 u15 15) u22 22) u86 86),Z1135,Z1135⟩,⟨Z2059,(R Z5352 u90 90),Z2059,Z2059⟩,⟨(R u53 Z2761 53),Z6110,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4058 u15 15) u90 90),Z7303,(R u4 Z353 4)⟩,⟨(R Z1415 u32 32),(R Z5008 u15 15),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2239,(R (R Z5471 u91 91) u106 106),Z2239,Z2239⟩,⟨(R u121 Z2942 121),Z6430,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4217,Z7508,(R u68 Z587 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R (R Z5091 u22 22) u86 86) u91 91),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u111 Z2445 111),(R Z5671 u106 106),(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3183,Z6764,Z3183,Z3183⟩⟩,⟨⟨(R u1 Z817 1),Z4492,Z7689,(R u1 Z817 1)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z5187 u22 22) u86 86),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2663,(R Z5788 u106 106),Z2663,Z2663⟩,⟨Z3545,(R (R Z6945 u64 64) u128 128),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R (R Z7000 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z938,(R Z4572 u106 106),Z7743,Z938⟩,⟨Z1965,Z5254,Z1965,Z1965⟩,⟨Z2698,Z5848,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z186 1),Z3826,Z7143,(R u1 Z186 1)⟩,⟨(R Z1207 u32 32),(R Z4934 u15 15),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2086 57),(R Z5384 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2834 117),Z6178,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4125 u22 22) u86 86) u90 90),Z7373,(R u65 Z424 65)⟩,⟨Z1487,(R Z5037 u15 15),Z1487,Z1487⟩,⟨(R Z2289 u106 106),(R Z5522 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3000 57),Z6553,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4290 u90 90),Z7553,(R u14 Z657 14)⟩,⟨(R Z1762 u106 106),(R (R (R Z5128 u22 22) u86 86) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2491,(R Z5710 u106 106),Z2491,Z2491⟩,⟨Z3331,(R (R Z6805 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3675,Z7056,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),Z4620,Z7776,(R u4 Z987 4)⟩,⟨(R Z2001 u47 47),Z5292,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2718,Z5958,Z2718,Z2718⟩⟩,⟨⟨(R Z277 u86 86),Z3862,Z7179,(R Z277 u86 86)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z4956 u15 15) u91 91) u106 106),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2154,(R Z5409 u90 90),Z2154,Z2154⟩,⟨Z2891,Z6278,Z2891,Z2891⟩⟩,⟨⟨Z493,(R (R (R Z4150 u22 22) u86 86) u106 106),Z7430,Z493⟩,⟨Z1568,(R Z5056 u15 15),Z1568,Z1568⟩,⟨Z2362,(R Z5548 u106 106),Z2362,Z2362⟩,⟨Z3052,Z6666,Z3052,Z3052⟩⟩,⟨⟨(R u14 Z675 14),(R (R Z4329 u91 91) u106 106),Z7589,(R u14 Z675 14)⟩,⟨Z1817,(R (R (R Z5150 u22 22) u86 86) u106 106),Z1817,Z1817⟩,⟨Z2582,Z5740,Z2582,Z2582⟩,⟨Z3388,Z6852,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3718,Z7077,(R u4 Z145 4)⟩,⟨(R u53 Z1043 53),Z4700,(R (R Z7822 u64 64) u128 128),(R u53 Z1043 53)⟩,⟨Z2032,(R (R Z5320 u90 90) u91 91),Z2032,Z2032⟩,⟨(R u117 Z2744 117),Z6034,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z332,Z3884,(R (R Z7264 u64 64) u128 128),Z332⟩,⟨Z1349,(R Z4991 u15 15),Z1349,Z1349⟩,⟨(R u111 Z2216 111),(R Z5447 u91 91),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2922 57),(R (R Z6346 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4177 u22 22) u86 86),Z7474,(R u4 Z557 4)⟩,⟨(R u96 Z1637 96),(R (R (R Z5077 u22 22) u86 86) u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u111 Z2432 111),(R Z5653 u106 106),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R Z3101 u128 128),Z6733,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z752,(R Z4382 u106 106),Z7641,Z752⟩,⟨(R u68 Z1857 68),(R (R Z5174 u22 22) u86 86),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2636,(R Z5774 u106 106),Z2636,Z2636⟩,⟨Z3472,Z6902,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3776,Z7120,(R u68 Z164 68)⟩,⟨Z1155,(R (R (R Z4915 u15 15) u22 22) u86 86),Z1155,Z1155⟩,⟨Z2065,(R Z5357 u90 90),Z2065,Z2065⟩,⟨(R u117 Z2784 117),Z6122,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4081 u15 15) u106 106),Z7327,(R u68 Z367 68)⟩,⟨(R u96 Z1438 96),(R (R Z5012 u15 15) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2247,(R Z5477 u91 91),Z2247,Z2247⟩,⟨Z2946,Z6450,Z2946,Z2946⟩⟩,⟨⟨Z595,Z4238,Z7514,Z595⟩,⟨(R u65 Z1689 65),(R (R (R Z5096 u22 22) u86 86) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,Z5677,Z2454,Z2454⟩,⟨(R (R Z3206 u125 125) u128 128),Z6774,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4504,Z7698,(R u65 Z849 65)⟩,⟨Z1935,(R (R Z5192 u22 22) u86 86),Z1935,Z1935⟩,⟨Z2668,Z5800,Z2668,Z2668⟩,⟨Z3550,(R (R Z6958 u64 64) u128 128),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3611,(R (R Z7015 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z966,(R Z4580 u106 106),(R (R Z7753 u64 64) u128 128),Z966⟩,⟨Z1970,Z5265,Z1970,Z1970⟩,⟨Z2703,Z5855,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z208 65),Z3830,Z7148,(R u65 Z208 65)⟩,⟨(R u96 Z1217 96),(R (R Z4938 u15 15) u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5388 u90 90),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u117 Z2844 117),Z6206,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4130 u22 22) u86 86) u91 91),(R (R Z7387 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R Z1498 u125 125),(R Z5042 u15 15),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2293,Z5528,Z2293,Z2293⟩,⟨(R u57 Z3010 57),Z6581,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4302 u90 90),(R (R Z7566 u64 64) u128 128),(R u14 Z661 14)⟩,⟨Z1782,(R (R Z5133 u22 22) u86 86),Z1782,Z1782⟩,⟨(R Z2506 u128 128),(R Z5716 u106 106),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3351,Z6824,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3686,Z7060,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),Z4668,(R (R Z7786 u64 64) u128 128),(R u68 Z1002 68)⟩,⟨(R u111 Z2008 111),Z5301,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2725 53),Z5974,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3868,(R (R Z7201 u64 64) u128 128),(R Z302 u15 15)⟩,⟨Z1299,(R (R Z4962 u15 15) u91 91),Z1299,Z1299⟩,⟨Z2160,(R Z5416 u90 90),Z2160,Z2160⟩,⟨Z2898,Z6298,Z2898,Z2898⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4161 u22 22) u86 86),(R (R Z7443 u64 64) u128 128),(R Z518 u15 15)⟩,⟨(R u96 Z1582 96),(R (R Z5061 u22 22) u86 86),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u14 Z2366 14),Z5555,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R Z3074 u64 64),(R (R Z6685 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z733,(R Z4334 u91 91),Z7600,Z733⟩,⟨(R u4 Z1827 4),(R (R (R Z5154 u22 22) u86 86) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2601,Z5749,Z2601,Z2601⟩,⟨Z3422,(R (R Z6862 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3725,Z7087,(R u4 Z149 4)⟩,⟨(R u117 Z1065 117),Z4722,(R (R Z7836 u64 64) u128 128),(R u117 Z1065 117)⟩,⟨Z2041,(R Z5328 u90 90),Z2041,Z2041⟩,⟨(R u117 Z2751 117),Z6054,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3906,(R (R Z7282 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1364,(R Z4999 u15 15),Z1364,Z1364⟩,⟨Z2224,(R Z5457 u91 91),Z2224,Z2224⟩,⟨(R u57 Z2929 57),Z6374,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4186 u22 22) u86 86),(R (R Z7485 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R u96 Z1644 96),(R (R (R Z5082 u22 22) u86 86) u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u111 Z2437 111),Z5662,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6739,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4399,Z7656,(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1863 68),(R (R Z5178 u22 22) u86 86),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2647,(R Z5779 u106 106),Z2647,Z2647⟩,⟨Z3496,Z6919,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3784,Z7128,(R u68 Z168 68)⟩,⟨Z1162,(R (R (R Z4920 u15 15) u22 22) u86 86),Z1162,Z1162⟩,⟨Z2070,(R Z5362 u90 90),Z2070,Z2070⟩,⟨Z2806,Z6134,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z377 68),(R Z4096 u15 15),(R (R Z7342 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1450,(R (R Z5017 u15 15) u106 106),Z1450,Z1450⟩,⟨Z2255,(R Z5488 u91 91),Z2255,Z2255⟩,⟨(R u57 Z2950 57),Z6474,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),Z4250,Z7520,(R (R Z625 u15 15) u45 45)⟩,⟨Z1706,(R (R (R Z5101 u22 22) u86 86) u91 91),Z1706,Z1706⟩,⟨Z2472,Z5692,Z2472,Z2472⟩,⟨Z3211,Z6779,Z3211,Z3211⟩⟩,⟨⟨Z864,Z4542,(R (R Z7704 u64 64) u128 128),Z864⟩,⟨Z1945,(R Z5204 u90 90),Z1945,Z1945⟩,⟨Z2672,Z5807,Z2672,Z2672⟩,⟨Z3568,Z6969,Z3568,Z3568⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31304 ok31304)
