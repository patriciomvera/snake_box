import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s38277 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473717) (lf 1153018272636338212) (lf 90117)) (node (lf 12282306727) (lf 963883579015348302) (lf 12282306727) (lf 12282306727)) (node (lf 118211393151171) (lf 138546787287092) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876069) (lf 1022420480244023328) (lf 1876069) (lf 1876069))) (node (node (lf 1646761) (lf 3473761) (lf 8191210153817619808312) (lf 1646761)) (node (lf 6936768500368374268044) (lf 102266124582956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 9371864826031473524794) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501005) (lf 999900278990553144) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812127763) (lf 12482723845) (lf 140751985573968) (lf 1812127763)) (node (lf 93696104730989123407855654) (lf 13825409102) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 1035941172046774350) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 140752723886174) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805797005) (lf 113258623778868) (lf 10805797005) (lf 10805797005)) (node (lf 12685107373) (lf 9298086849239174463532) (lf 12685107373) (lf 12685107373)) (node (lf 53332690001999) (lf 1022421578413490188) (lf 53332690001999) (lf 53332690001999)) (node (lf 3514795) (lf 1153025968144105492) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 3522881) (lf 140751985213476) (lf 1335431)) (node (lf 7046832169) (lf 126452897726548) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 1144037459110920244) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798886) (lf 1022420480512458788) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624270987) (lf 3391851) (lf 1153025970828460092) (lf 13624270987)) (node (lf 96768433111182) (lf 688180) (lf 96768433111182) (lf 96768433111182)) (node (lf 113813078204559) (lf 9298122885732774887482) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906709713) (lf 124809335242812) (lf 15906709713) (lf 15906709713))) (node (node (lf 10182836929063844724740) (lf 14630469639) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515577) (lf 138552827412566) (lf 1515577) (lf 1515577)) (node (lf 135804653068439) (lf 1144040757645852756) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007675) (lf 1153030365653811212) (lf 1007675) (lf 1007675))) (node (node (lf 14832279693) (lf 139646432870407) (lf 14832279693) (lf 14832279693)) (node (lf 4228358193) (lf 9371954890327439704108) (lf 4228358193) (lf 4228358193)) (node (lf 140202699612367) (lf 1022424877082640398) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244303) (lf 8191210135125922136086) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1613957) (lf 3457357) (lf 140751985229862) (lf 1613957)) (node (lf 3959775243) (lf 1008926172358901850) (lf 3959775243) (lf 3959775243)) (node (lf 13893214411) (lf 9371864823832450269238) (lf 13893214411) (lf 13893214411)) (node (lf 15638257893) (lf 1022424878693253158) (lf 15638257893) (lf 15638257893))) (node (node (lf 1215980696489771014) (lf 3473785) (lf 1153029269497610302) (lf 1215980696489771014)) (node (lf 3691421747) (lf 125356540198966) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632368042000) (lf 9298086866831360507980) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974899) (lf 124809066872900) (lf 974899) (lf 974899))) (node (node (lf 963870385950048390) (lf 16912539772) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717040758936) (lf 139653278580836) (lf 101717040758936) (lf 101717040758936)) (node (lf 1794139) (lf 9298185953719744233562) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131228) (lf 990893082621181966) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1335331) (lf 1035927978913873974) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 100063611633716) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212065) (lf 1044959918052671508) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162395) (lf 140751985131546) (lf 3162395) (lf 3162395)))) (node (node (node (lf 598041) (lf 3359063) (lf 120960776011824) (lf 598041)) (node (lf 33538393350157) (lf 1144039658604183652) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124496039062568972) (lf 8412724203990356328502) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 614443) (lf 1044959919931719728) (lf 614443) (lf 614443))) (node (node (lf 5436219409) (lf 3473791) (lf 120960776175684) (lf 5436219409)) (node (lf 33538930286613) (lf 113263388508236) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107619411) (lf 9371972922318135263308) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 140752723771472) (lf 2056371) (lf 2056371))) (node (node (lf 14564139161) (lf 981879285692973100) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029098) (lf 1144008871808237612) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 1144040757646000230) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153061709118619838) (lf 1153043559927758862) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 88255274378863047984037892) (lf 102263507845178) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311491) (lf 1008918473160097844) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345375905) (lf 1022405086678351898) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309861) (lf 990895282852429856) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286727) (lf 3424567) (lf 990893084097576996) (lf 286727)) (node (lf 127005875298467) (lf 1026933973664432206) (lf 127005875298467) (lf 127005875298467)) (node (lf 7896134315035445444742) (lf 117655797940276) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13134568224772871192612) (lf 1022431475360464928) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 1812045835) (lf 3391845) (lf 990900782021263416) (lf 1812045835)) (node (lf 8707709974640019669132) (lf 117659287601196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784583) (lf 927843785873408058) (lf 52232238784583) (lf 52232238784583)) (node (lf 2072813) (lf 140749837393976) (lf 2072813) (lf 2072813))) (node (node (lf 10403094675) (lf 13691297868) (lf 1153049061915164752) (lf 10403094675)) (node (lf 105015777091751) (lf 14630469716) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104422856248672326) (lf 1144027563506466894) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17114783927) (lf 1152999579327774732) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684845205) (lf 9060384820) (lf 12684845205) (lf 12684845205)) (node (lf 138551150198956) (lf 8043744281021662281772) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825364451415) (lf 118756651851788) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211529) (lf 140752253517844) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3195205) (lf 8560081975002093977638) (lf 1597579)) (node (lf 12416524455) (lf 138547525812308) (lf 12416524455) (lf 12416524455)) (node (lf 14027399365) (lf 139646433427508) (lf 14027399365) (lf 14027399365)) (node (lf 1108013067185963206) (lf 1022431475628900388) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 1155085) (lf 3285391) (lf 990900782289698876) (lf 1155085)) (node (lf 1450033) (lf 15301640244) (lf 1450033) (lf 1450033)) (node (lf 936862535504150670) (lf 981886981401952314) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17248886993) (lf 1044959920737026108) (lf 17248886993) (lf 17248886993))) (node (node (lf 10256632912558071889926) (lf 15301910628) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3825655849) (lf 126458467762266) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571222) (lf 9298140915524447191126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056379) (lf 140752253452300) (lf 2056379) (lf 2056379))) (node (node (lf 990879889287708812) (lf 918834388467810358) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4228259873) (lf 9371981911925203976236) (lf 4228259873) (lf 4228259873)) (node (lf 1144037465621479638) (lf 124809334865934) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3178773) (lf 1153030366324899862) (lf 3178773) (lf 3178773)))) (node (node (node (lf 319495) (lf 3457359) (lf 990893084902883376) (lf 319495)) (node (lf 12550774955) (lf 119855693889626) (lf 12550774955) (lf 12550774955)) (node (lf 13893198019) (lf 9371873831031705026614) (lf 13893198019) (lf 13893198019)) (node (lf 15638241449) (lf 1022439172344627238) (lf 15638241449) (lf 15638241449))) (node (node (lf 13892706443) (lf 3219847) (lf 1153035866567475262) (lf 13892706443)) (node (lf 3959873587) (lf 139650191573046) (lf 3959873587) (lf 3959873587)) (node (lf 15101206735) (lf 112158239785036) (lf 15101206735) (lf 15101206735)) (node (lf 13651140118577370775602) (lf 140752723673156) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 3825410071) (lf 17046757502) (lf 3825410071) (lf 3825410071)) (node (lf 34638710399003) (lf 16912449656) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696388194831515674) (lf 1144034160576233562) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9335178535360133824700) (lf 990896381156114446) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 87650737709102135901454371) (lf 1135007170716205110) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14161600707) (lf 927843783054671924) (lf 14161600707) (lf 14161600707)) (node (lf 141302345490641) (lf 1022405086409916438) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293467) (lf 972867690203217952) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1253511) (lf 3490135) (lf 1153043562209460272) (lf 1253511)) (node (lf 90673421184014633310388236) (lf 126452897874022) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 112713566560397) (lf 1026920778652483638) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941707) (lf 140754334122032) (lf 1941707) (lf 1941707))) (node (node (lf 14026940559) (lf 11543085061) (lf 1153043563551637572) (lf 14026940559)) (node (lf 11363464596172608782356) (lf 123158993305676) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14698602707) (lf 981897974504915022) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 124809469689950) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738707979) (lf 94566926450732) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227823600260169882) (lf 837764094328520748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766861) (lf 1022395190134030348) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249067261) (lf 6789122476433113088020) (lf 17249067261) (lf 17249067261))) (node (node (lf 774711505958748292) (lf 927853682484691020) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1026930679425286276) (lf 113255335444532) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9445746397716005126304) (lf 1022421579353014298) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3309863) (lf 990896382364074016) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 990895283120865316) (lf 286739)) (node (lf 2751782949) (lf 113258758340686) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 1026940568519524404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041039229092) (lf 1022439171941974048) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 2885902347) (lf 3539301) (lf 120960776077368) (lf 2885902347)) (node (lf 11879669903) (lf 126455380754476) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929465414) (lf 1008908577555513402) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676941) (lf 882808887701962812) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013723795) (lf 13825064967) (lf 140752388292702) (lf 12013723795)) (node (lf 105015642841255) (lf 983124) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748119) (lf 117655797940308) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440295481) (lf 7231952416195958210572) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14832607387) (lf 125353251864628) (lf 14832607387) (lf 14832607387)) (node (lf 8523341879) (lf 9371909854331165917228) (lf 8523341879) (lf 8523341879)) (node (lf 123710025195735) (lf 1044959917515800588) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326217) (lf 1153012774138593302) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 1153022670817132582) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 139647037456468) (lf 15637749925) (lf 15637749925)) (node (lf 15638077641) (lf 7896044233139708969014) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 1022439172210409508) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270329483268) (lf 3424627) (lf 1153035866433257532) (lf 9887797121270329483268)) (node (lf 11879686313) (lf 17046683700) (lf 11879686313) (lf 11879686313)) (node (lf 1712209) (lf 9298167921729048674362) (lf 1712209) (lf 1712209)) (node (lf 140753327947984) (lf 140754334220348) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 100615582834835) (lf 15436144742) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120639541) (lf 125359358771296) (lf 8120639541) (lf 8120639541)) (node (lf 123709622509769) (lf 9371972927815693402198) (lf 123709622509769) (lf 123709622509769)) (node (lf 208915598884924) (lf 1153003977508569102) (lf 208915598884924) (lf 208915598884924))) (node (node (lf 990895282853150860) (lf 100064484294710) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 3825606689) (lf 918834384642424884) (lf 3825606689) (lf 3825606689)) (node (lf 1843297) (lf 1022405086275698708) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 140752253534230) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1368199) (lf 3260753) (lf 7674701315354766327856) (lf 1368199)) (node (lf 1400971) (lf 1135030260460388448) (lf 1400971) (lf 1400971)) (node (lf 14698504331) (lf 1144014369366638646) (lf 14698504331) (lf 14698504331)) (node (lf 893003) (lf 1022418282294476848) (lf 893003) (lf 893003))) (node (node (lf 2214731791) (lf 3441021) (lf 140752253861950) (lf 2214731791)) (node (lf 12282388627) (lf 117660227125306) (lf 12282388627) (lf 12282388627)) (node (lf 15101206733) (lf 8265123241897275113548) (lf 15101206733) (lf 15101206733)) (node (lf 2007251) (lf 1022439174492110918) (lf 2007251) (lf 2007251))) (node (node (lf 10268893333) (lf 819749699241558060) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550600218) (lf 918828887084269612) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610379350171) (lf 9371972933313251541088) (lf 122610379350171) (lf 122610379350171)) (node (lf 14093884496544902398014) (lf 1153030365788028942) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013854883) (lf 927843786880041018) (lf 12013854883) (lf 12013854883)) (node (lf 46734412128323) (lf 1008908577555300404) (lf 46734412128323) (lf 46734412128323)) (node (lf 141302345474265) (lf 846759199962005526) (lf 141302345474265) (lf 141302345474265)) (node (lf 3277089) (lf 1153018272367902752) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253509) (lf 3473755) (lf 972880885953560632) (lf 1253509)) (node (lf 97318390292621) (lf 138547391594616) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 1135007169977974838) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056395) (lf 1022424879901212728) (lf 2056395) (lf 2056395))) (node (node (lf 11879587985) (lf 425989) (lf 999917877820375110) (lf 11879587985)) (node (lf 31339772796951) (lf 138552156323916) (lf 31339772796951) (lf 31339772796951)) (node (lf 14698569875) (lf 9298122896727891165262) (lf 14698569875) (lf 14698569875)) (node (lf 8523817079) (lf 17181925592) (lf 8523817079) (lf 8523817079))) (node (node (lf 1270064576834265098) (lf 1144008872278605868) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 8389107771) (lf 837764096744439852) (lf 8389107771) (lf 8389107771)) (node (lf 15101305037) (lf 1022405085738827788) (lf 15101305037) (lf 15101305037)) (node (lf 141304291885280) (lf 1153018271562596372) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1026915284316102788) (lf 112159112495180) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 56630151028807) (lf 1035941170838618164) (lf 56630151028807) (lf 56630151028807)) (node (lf 827491) (lf 1044959918455324698) (lf 827491) (lf 827491)) (node (lf 3440941) (lf 120960775880736) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 972886382169604132) (lf 1335429)) (node (lf 3288670245) (lf 119855827861588) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 1144034160575987764) (lf 7047028807) (lf 7047028807)) (node (lf 65427989127239) (lf 1022408385884373028) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 11476770955) (lf 3506535) (lf 140752253812792) (lf 11476770955)) (node (lf 11476983951) (lf 12214255668) (lf 11476983951) (lf 11476983951)) (node (lf 122609573945543) (lf 8043744288718243676218) (lf 122609573945543) (lf 122609573945543)) (node (lf 15906480301) (lf 1022431477239513148) (lf 15906480301) (lf 15906480301))) (node (node (lf 7748434236364146507923) (lf 14362386518) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 123159664394326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 1035951066443415636) (lf 119311441649815) (lf 119311441649815)) (node (lf 206716307046456) (lf 1153024868095590412) (lf 206716307046456) (lf 206716307046456))) (node (node (lf 12684894349) (lf 138547391594548) (lf 12684894349) (lf 12684894349)) (node (lf 17114325179) (lf 9371927868729675431980) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862871) (lf 1022408384407977998) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260685) (lf 1153022669743390742) (lf 3260685) (lf 3260685)))) (node (node (node (lf 565253) (lf 3293511) (lf 1153025969352065062) (lf 565253)) (node (lf 1400875) (lf 1035945571099918422) (lf 1400875) (lf 1400875)) (node (lf 6107537483) (lf 837769594302578742) (lf 6107537483) (lf 6107537483)) (node (lf 66527500738633) (lf 1022418281623388198) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13758505101) (lf 3375481) (lf 999920076172542012) (lf 13758505101)) (node (lf 1450129) (lf 12214501430) (lf 1450129) (lf 1450129)) (node (lf 101553310987325458780586000) (lf 9371981919621785370682) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140753059315888) (lf 124809066823742) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 819738705199775878) (lf 1106040) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 94300641405253634983526424) (lf 139653010145376) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123159866687640) (lf 8412724223781565628506) (lf 123159866687640) (lf 123159866687640)) (node (lf 141304224719069) (lf 1153011674090078222) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1297089471455625232) (lf 981884783385329718) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1441184869865881632) (lf 981884780365135924) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1585320401457250336) (lf 1022420479438716948) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227927) (lf 990893083426488346) (lf 3227927) (lf 3227927)))) (node (node (node (lf 204817) (lf 3424597) (lf 1153029268558086192) (lf 204817)) (node (lf 33538124898341) (lf 1035953267681312868) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928820162629) (lf 8265123229802647207990) (lf 59928820162629) (lf 59928820162629)) (node (lf 909387) (lf 1022424879364341808) (lf 909387) (lf 909387))) (node (node (lf 3288473613) (lf 3359103) (lf 972886384317087812) (lf 3288473613)) (node (lf 33538661834789) (lf 126456320278586) (lf 33538661834789) (lf 33538661834789)) (node (lf 8265082710607389065360) (lf 8486511192379956658252) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023635) (lf 124809066971216) (lf 2023635) (lf 2023635))) (node (node (lf 12416393365) (lf 927836090298646572) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559963) (lf 1008900880973856812) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224371956933029675210) (lf 9371981942711529554020) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304358953151) (lf 999917874062278670) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 29140078370853) (lf 981886982408585274) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042054213) (lf 1144016568389681204) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345474209) (lf 124809066496022) (lf 141302345474209) (lf 141302345474209)) (node (lf 3178789) (lf 972878685319659552) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384593) (lf 3318163) (lf 7305766438277950718008) (lf 1384593)) (node (lf 103915728511117) (lf 1144052852743716988) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132676) (lf 8043699252721969889338) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 118759604838456) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 12214255621) (lf 1153043563685855302) (lf 1543675923)) (node (lf 31339772698647) (lf 119860592590926) (lf 31339772698647) (lf 31339772698647)) (node (lf 186922681647124) (lf 9298167932724164952142) (lf 186922681647124) (lf 186922681647124)) (node (lf 8523800679) (lf 17181728988) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698111115) (lf 100064618266676) (lf 14698111115) (lf 14698111115)) (node (lf 4094074925) (lf 8265060173910305767468) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 828739303894351884) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 1153022669609173012) (lf 3227907) (lf 3227907))) (node (node (lf 88859811120682653817520134) (lf 1144026464464650316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 117653516222516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876195) (lf 1022413883174158368) (lf 1876195) (lf 1876195)) (node (lf 3309873) (lf 1153043561135718432) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 6936804524210208047140) (lf 155653)) (node (lf 127005875314855) (lf 981897977524863054) (lf 127005875314855) (lf 127005875314855)) (node (lf 127007486173379) (lf 139646433132596) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731139018789) (lf 1022421579755667488) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7379454317793767374980) (lf 3490145) (lf 1153025970560024632) (lf 7379454317793767374980)) (node (lf 8707709976289488486564) (lf 112161729380396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 927843783457488954) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389500973) (lf 1044959920468590648) (lf 8389500973) (lf 8389500973))) (node (node (lf 3422740499) (lf 12483338298) (lf 999920077514719312) (lf 3422740499)) (node (lf 93696104730989123407855638) (lf 138552290541646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641470487) (lf 9298194954321929224270) (lf 52232641470487) (lf 52232641470487)) (node (lf 7986667575) (lf 140754334498910) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684894363) (lf 113254932578311) (lf 12684894363) (lf 12684894363)) (node (lf 139100906021037) (lf 1008900880974118956) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701911) (lf 1022424876948422668) (lf 69825498701911) (lf 69825498701911)) (node (lf 3547567) (lf 972886381095862292) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3547567) (lf 999920074561929252) (lf 1597575)) (node (lf 7046897705) (lf 8926462036) (lf 7046897705) (lf 7046897705)) (node (lf 14027399367) (lf 1135032458745249844) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563297027211302) (lf 1022421580024102948) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476885643) (lf 3441003) (lf 972885284268572732) (lf 11476885643)) (node (lf 104465417191566) (lf 14362001460) (lf 104465417191566) (lf 104465417191566)) (node (lf 122609439694991) (lf 9371909862027747311674) (lf 122609439694991) (lf 122609439694991)) (node (lf 17248919761) (lf 999902478013808700) (lf 17248919761) (lf 17248919761))) (node (node (lf 10182981044251920580612) (lf 14630838362) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3825655861) (lf 139652339056726) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 139646433427540) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072827) (lf 120960775716876) (lf 2072827) (lf 2072827))) (node (node (lf 14832607381) (lf 139647037456436) (lf 14832607381) (lf 14832607381)) (node (lf 4228358177) (lf 9371972904725949218860) (lf 4228358177) (lf 4228358177)) (node (lf 140202699579599) (lf 1022425976594284558) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260687) (lf 1153025968278323222) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1105927) (lf 3490125) (lf 140752253665318) (lf 1105927)) (node (lf 10994520700901422022666) (lf 1026940570734198874) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13758980291) (lf 8265069186607118663734) (lf 13758980291) (lf 13758980291)) (node (lf 15638257865) (lf 1022425978204897318) (lf 15638257865) (lf 15638257865))) (node (node (lf 9961593089371192508422) (lf 3506553) (lf 990900782423916606) (lf 9961593089371192508422)) (node (lf 3959857203) (lf 126456051843126) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573325) (lf 9371873843126332932172) (lf 123709085573325) (lf 123709085573325)) (node (lf 811091) (lf 124809335308356) (lf 811091) (lf 811091))) (node (node (lf 1253401) (lf 17046683653) (lf 1253401) (lf 1253401)) (node (lf 101717040758936) (lf 15436021862) (lf 101717040758936) (lf 101717040758936)) (node (lf 12765696389844703002698) (lf 9371972930014716657754) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9445872513900345131196) (lf 1153022669206519822) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2617548835) (lf 100064484589622) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1135007169977434164) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179345) (lf 140752723279892) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195163) (lf 140752253567002) (lf 3195163) (lf 3195163)))) (node (node (node (lf 598057) (lf 3408215) (lf 999917876343980080) (lf 598057)) (node (lf 33538124849165) (lf 1144039658134208519) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082885) (lf 8486511180285328752694) (lf 114912724082885) (lf 114912724082885)) (node (lf 109412288176133264657432618) (lf 140749300326448) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9731956877) (lf 3506559) (lf 140751985475652) (lf 9731956877)) (node (lf 31339638464533) (lf 13690896460) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839151171) (lf 9371981929517390020684) (lf 5839151171) (lf 5839151171)) (node (lf 1859795) (lf 140754334384208) (lf 1859795) (lf 1859795))) (node (node (lf 7969822190145161576596) (lf 1026915281966759980) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227824150620029082) (lf 8264961094718503436332) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890977997) (lf 9372081023002843512934) (lf 123709890977997) (lf 123709890977997)) (node (lf 9445881521099733975230) (lf 1153049057485979662) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88255274414891845003001860) (lf 1135009369605242938) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840344261) (lf 1026932871938015284) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005191888) (lf 1022413882771505178) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3162407) (lf 1153024869437767712) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3178809) (lf 8560118002699601379364) (lf 155659)) (node (lf 15503646887) (lf 1035941172919189582) (lf 15503646887) (lf 15503646887)) (node (lf 8486430125394151096454) (lf 1135024762163740724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705812644005) (lf 118757994029088) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 2885787659) (lf 3424613) (lf 1153030368606601272) (lf 2885787659)) (node (lf 8707709976289488437388) (lf 119858310889516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523106831) (lf 9371873833230728282170) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941709) (lf 140754334187576) (lf 1941709) (lf 1941709))) (node (node (lf 12013707411) (lf 13691314252) (lf 122060556402782) (lf 12013707411)) (node (lf 105015777091735) (lf 15033172052) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104422856248672278) (lf 9372081009808703979598) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781975) (lf 972867688861040652) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832328853) (lf 119855693643828) (lf 14832328853) (lf 14832328853)) (node (lf 1564735) (lf 8265105209906579554348) (lf 1564735) (lf 1564735)) (node (lf 69825364451407) (lf 124809066414092) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227913) (lf 1153043560330412052) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3227973) (lf 1153018272770555942) (lf 1335443)) (node (lf 15637749927) (lf 139646433132549) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 1144052852273938484) (lf 14564270277) (lf 14564270277)) (node (lf 1108013067185963174) (lf 124809066610724) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 1153030368875036732) (lf 9887652990688889487364)) (node (lf 3288703017) (lf 15435874356) (lf 3288703017) (lf 3288703017)) (node (lf 999913480378728590) (lf 9371927876426256826426) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 17248886961) (lf 140750105632828) (lf 17248886961) (lf 17248886961))) (node (node (lf 10256777027746147745798) (lf 15301927012) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8120639543) (lf 14630715482) (lf 8120639543) (lf 8120639543)) (node (lf 9076770979996205891734) (lf 8412724221582542372950) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072701) (lf 1153043559793541132) (lf 2072701) (lf 2072701))) (node (node (lf 990895282853200020) (lf 918834388602028086) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4094107697) (lf 1144008871808794668) (lf 4094107697) (lf 4094107697)) (node (lf 1144037465621479630) (lf 1022439170734014478) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195157) (lf 8191291199919214952470) (lf 3195157) (lf 3195157)))) (node (node (node (lf 581639) (lf 3178833) (lf 8560118009296671146032) (lf 581639)) (node (lf 11611234443) (lf 119855828107354) (lf 11611234443) (lf 11611234443)) (node (lf 14698537163) (lf 981884780365381686) (lf 14698537163) (lf 14698537163)) (node (lf 1049465172316979368) (lf 1044959919260631078) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 927820697673220230) (lf 3375485) (lf 999917877283504190) (lf 927820697673220230)) (node (lf 3959840803) (lf 112162668904506) (lf 3959840803) (lf 3959840803)) (node (lf 123709085573265) (lf 8043744298613848326220) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023669) (lf 1022431477910601798) (lf 2023669) (lf 2023669))) (node (node (lf 2214797333) (lf 94561490010117) (lf 2214797333) (lf 2214797333)) (node (lf 33539064487963) (lf 17046683768) (lf 33539064487963) (lf 33539064487963)) (node (lf 104576584825607806998102042) (lf 9372081016405773746266) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089087) (lf 1153029266276384782) (lf 2089087) (lf 2089087))) (node (node (lf 11208532131) (lf 1144014369836744758) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 102260219002932) (lf 14161633475) (lf 14161633475)) (node (lf 123710025113761) (lf 1022408384944848918) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178785) (lf 7674638256163890004000) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384583) (lf 3359067) (lf 1153049059767681072) (lf 1384583)) (node (lf 90673421238059478307651596) (lf 1135033558995271782) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793849485) (lf 9371972910223507357750) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941675) (lf 846777891659677752) (lf 1941675) (lf 1941675))) (node (node (lf 10805715085) (lf 11543814188) (lf 990906280519008326) (lf 10805715085)) (node (lf 11363464594523139899412) (lf 125358016593996) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14430134467) (lf 1008919572671791182) (lf 14430134467) (lf 14430134467)) (node (lf 16980549861) (lf 127558584303720) (lf 16980549861) (lf 16980549861))) (node (node (lf 1270046982567772170) (lf 94567060668460) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1548349) (lf 7896044227642150830124) (lf 1548349) (lf 1548349)) (node (lf 14832853197) (lf 1022398488668962828) (lf 14832853197) (lf 14832853197)) (node (lf 141304359002337) (lf 7010483405318030360596) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8412490009117514285188) (lf 963882479503720524) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878448541828) (lf 981897974504865844) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9445746397715736690848) (lf 1022424877887946778) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3326247) (lf 1153025968949411872) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 1153024869706203172) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 1135020364855738446) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 1035947767908483124) (lf 1646665) (lf 1646665)) (node (lf 8707908163813707907236) (lf 1044959918857977888) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 5033385995) (lf 3359079) (lf 999917876880851000) (lf 5033385995)) (node (lf 12819243175) (lf 11543707692) (lf 12819243175) (lf 12819243175)) (node (lf 114912858300615) (lf 1026922976333430842) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906676909) (lf 1022424880169648188) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 13825531982) (lf 140753059381352) (lf 14161207443)) (node (lf 105015642742935) (lf 16912449620) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881991) (lf 1008926169741606996) (lf 122610110881991) (lf 122610110881991)) (node (lf 206716307161192) (lf 990893082486964236) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10805747853) (lf 126452763508788) (lf 10805747853) (lf 10805747853)) (node (lf 69823216705591) (lf 8265123224305089069100) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195727) (lf 140752723214348) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178765) (lf 1153018271696814102) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106501) (lf 3211591) (lf 1153024869840420902) (lf 106501)) (node (lf 12416589993) (lf 981902375571374166) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 8043618185729653817398) (lf 15638143177) (lf 15638143177)) (node (lf 66527500755045) (lf 1044959919126413348) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11610988683) (lf 3506547) (lf 120960776110140) (lf 11610988683)) (node (lf 11879686289) (lf 102266795671606) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412365) (lf 9371954898024021098554) (lf 53331750412365) (lf 53331750412365)) (node (lf 140753327947952) (lf 1022424880303865918) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 118207768879251) (lf 983045) (lf 118207768879251) (lf 118207768879251)) (node (lf 66524279119913) (lf 126458870415456) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709622509721) (lf 9371981935014948159574) (lf 123709622509721) (lf 123709622509721)) (node (lf 1711436586065690684) (lf 1153006176531857422) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1318945) (lf 100064618512438) (lf 1318945) (lf 1318945)) (node (lf 1441185969646010416) (lf 927841584031383604) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 53332689952801) (lf 1022407285298987028) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326229) (lf 1153049058022850582) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1630343) (lf 3342673) (lf 972881984928333872) (lf 1630343)) (node (lf 12550758563) (lf 1144037459580928096) (lf 12550758563) (lf 12550758563)) (node (lf 8043708269824413548682) (lf 8265105215404137693238) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 892971) (lf 846773493613166640) (lf 892971) (lf 892971))) (node (node (lf 3288473615) (lf 3473789) (lf 1153043563148984382) (lf 3288473615)) (node (lf 12550824099) (lf 119859250413626) (lf 12550824099) (lf 12550824099)) (node (lf 14027432081) (lf 981896877006602316) (lf 14027432081) (lf 14027432081)) (node (lf 2007219) (lf 1044959921408114758) (lf 2007219) (lf 2007219))) (node (node (lf 10805780631) (lf 837764097616855084) (lf 10805780631) (lf 10805780631)) (node (lf 94905178115550791936065562) (lf 927836086473228332) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 121510733373595) (lf 9371981940512506298464) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093884496544365527102) (lf 990906276760911886) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8338730055520019054755) (lf 102263507550266) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505150531) (lf 1026922976333217844) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709890961569) (lf 1022420479572934678) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326241) (lf 6936804522011184791584) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1384581) (lf 3490139) (lf 990895284463042616) (lf 1384581)) (node (lf 95119232770189) (lf 138547525812344) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 1144014369366933558) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056363) (lf 936849884207251512) (lf 2056363) (lf 2056363))) (node (node (lf 14027071633) (lf 1089588) (lf 140751985492038) (lf 14027071633)) (node (lf 34638441930791) (lf 139651667968076) (lf 34638441930791) (lf 34638441930791)) (node (lf 981902380672499858) (lf 9371909873022863589454) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147495) (lf 124809469722718) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627475) (lf 1144008871808172039) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 9297996777246626889772) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980386013) (lf 1022407284762116108) (lf 16980386013) (lf 16980386013)) (node (lf 3162371) (lf 6936804515414115024916) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 112159246712908) (lf 1368103) (lf 1368103)) (node (lf 56630687883331) (lf 113257751363636) (lf 56630687883331) (lf 56630687883331)) (node (lf 843875) (lf 140754333941786) (lf 843875) (lf 843875)) (node (lf 3457325) (lf 999917875270238240) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 1153030367264423972) (lf 1597573)) (node (lf 3825541157) (lf 123154228576340) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 1026943867054456884) (lf 5436416069) (lf 5436416069)) (node (lf 65427989127207) (lf 1022413883442593828) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 13624254603) (lf 3178857) (lf 1153043562746331192) (lf 13624254603)) (node (lf 12819193999) (lf 12482723892) (lf 12819193999) (lf 12819193999)) (node (lf 114912858267791) (lf 8265105217603160948794) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735143) (lf 118759873077308) (lf 8523735143) (lf 8523735143))) (node (node (lf 1220629) (lf 14362402902) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 125358687682646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631447) (lf 1144037459110920276) (lf 122609976631447) (lf 122609976631447)) (node (lf 1024123) (lf 990896381021896716) (lf 1024123) (lf 1024123))) (node (node (lf 14832377997) (lf 138547525812276) (lf 14832377997) (lf 14832377997)) (node (lf 17114325175) (lf 8412724198492798189612) (lf 17114325175) (lf 17114325175)) (node (lf 140202833862863) (lf 1022413881966198798) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326221) (lf 1153024868766679062) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1155205) (lf 3342663) (lf 1153030367398641702) (lf 1155205)) (node (lf 3020251171) (lf 117656804851798) (lf 3020251171) (lf 3020251171)) (node (lf 6107553867) (lf 9371783759039157452854) (lf 6107553867) (lf 6107553867)) (node (lf 66527500738601) (lf 846767996055027750) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13758734477) (lf 3408249) (lf 140752253845564) (lf 13758734477)) (node (lf 11879686313) (lf 117659958689846) (lf 11879686313) (lf 11879686313)) (node (lf 12396576851988690042896) (lf 1144016568390189114) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007735) (lf 1044959920871243838) (lf 1007735) (lf 1007735))) (node (node (lf 963853893275631750) (lf 16912449541) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717040758936) (lf 126459138850916) (lf 101717040758936) (lf 101717040758936)) (node (lf 119311374549144) (lf 9298167939321234718810) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304224719037) (lf 1153012773601722382) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15100813465) (lf 1008906381149601846) (lf 15100813465) (lf 15100813465)) (node (lf 1597507) (lf 1008906378532012084) (lf 1597507) (lf 1597507)) (node (lf 123710025212121) (lf 1022424877485293588) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277079) (lf 1153022670011826202) (lf 3277079) (lf 3277079)))) (node (node (node (lf 335889) (lf 3473749) (lf 1153030368069730352) (lf 335889)) (node (lf 24741897609229) (lf 125353252028516) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 8412697182392592056374) (lf 44535388872717) (lf 44535388872717)) (node (lf 909355) (lf 1022431476434206768) (lf 909355) (lf 909355))) (node (node (lf 5435957261) (lf 3383707) (lf 8560181070686570725444) (lf 5435957261)) (node (lf 33538661834773) (lf 12483231802) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728595) (lf 9298167931624653324364) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 124809335406672) (lf 2023603) (lf 2023603))) (node (node (lf 14563877013) (lf 94566926155820) (lf 14563877013) (lf 14563877013)) (node (lf 103916399648939) (lf 1035922479140732972) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675162) (lf 1144039658134372452) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304358756543) (lf 140751985033230) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 55528894308389) (lf 1008908580038639674) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042086981) (lf 927853678659469364) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345441489) (lf 124809334931478) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195173) (lf 990893083829141536) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646737) (lf 3375457) (lf 7674701319752812838968) (lf 1646737)) (node (lf 130304007577741) (lf 1144052852877934716) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 8265060181606887161914) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501029) (lf 120958627897400) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812111379) (lf 12214902838) (lf 1153049061244076102) (lf 1812111379)) (node (lf 34638307680279) (lf 123159127523406) (lf 34638307680279) (lf 34638307680279)) (node (lf 1531270608053633044) (lf 9371954909019137376334) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800663) (lf 17181925596) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698373275) (lf 102263507337268) (lf 14698373275) (lf 14698373275)) (node (lf 8389107765) (lf 918828890037256236) (lf 8389107765) (lf 8389107765)) (node (lf 53332690034775) (lf 1022418279878557708) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260675) (lf 972880883537641492) (lf 3260675) (lf 3260675))) (node (node (lf 10847144912192706764806) (lf 1144026463994478599) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 98531217821732469624815622) (lf 119852807913524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892579) (lf 828750299010629664) (lf 1892579) (lf 1892579)) (node (lf 3375413) (lf 1153012775078117412) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 7010591500505180471332) (lf 90119)) (node (lf 12282290339) (lf 1008919575154917454) (lf 12282290339) (lf 12282290339)) (node (lf 127008023044291) (lf 981902372551442484) (lf 127008023044291) (lf 127008023044291)) (node (lf 13134568226422340206660) (lf 1022424878290599968) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 1138699) (lf 3514795) (lf 972885284000137272) (lf 1138699)) (node (lf 8707655931444491223180) (lf 113261241024556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 8265069188806141919290) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 140749837197368) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422773267) (lf 12482723847) (lf 140752254009424) (lf 3422773267)) (node (lf 93696104730988573316399126) (lf 139651802185806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232641372183) (lf 9371981930616901648462) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783975) (lf 140753059471464) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832378011) (lf 113258757996596) (lf 14832378011) (lf 14832378011)) (node (lf 16980091067) (lf 94566053740588) (lf 16980091067) (lf 16980091067)) (node (lf 69825498701903) (lf 1022425976460066828) (lf 69825498701903) (lf 69825498701903)) (node (lf 3383707) (lf 140751985082388) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3391811) (lf 1153049058962374692) (lf 1204363)) (node (lf 11342766245) (lf 9060679764) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 1144039658134208564) (lf 14564270279) (lf 14564270279)) (node (lf 135805324288167) (lf 1022424878559035428) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13624369291) (lf 3457387) (lf 990899682778054716) (lf 13624369291)) (node (lf 104465417158798) (lf 14630469684) (lf 104465417158798) (lf 104465417158798)) (node (lf 122609439662223) (lf 8265123232001670463546) (lf 122609439662223) (lf 122609439662223)) (node (lf 17248919729) (lf 1022439173821022268) (lf 17248919729) (lf 17248919729))) (node (node (lf 83572884127876) (lf 15033475168) (lf 83572884127876) (lf 83572884127876)) (node (lf 31339772813353) (lf 123159932829786) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061571270) (lf 1144052852273938516) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089211) (lf 140751985016844) (lf 2089211) (lf 2089211))) (node (node (lf 14832607373) (lf 837769595174993974) (lf 14832607373) (lf 14832607373)) (node (lf 4228325425) (lf 1035922480349102124) (lf 4228325425) (lf 4228325425)) (node (lf 9371954918371161194702) (lf 1022431474152505358) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3293455) (lf 972886381230080022) (lf 3293455) (lf 3293455)))) (node (node (node (lf 122887) (lf 3359055) (lf 7674674293757002055728) (lf 122887)) (node (lf 1417387) (lf 1035947769988956250) (lf 1417387) (lf 1417387)) (node (lf 14698520779) (lf 8486430115492035936310) (lf 14698520779) (lf 14698520779)) (node (lf 15638257833) (lf 124809066627110) (lf 15638257833) (lf 15638257833))) (node (node (lf 1216014781417381894) (lf 3539321) (lf 8191246185913173721150) (lf 1216014781417381894)) (node (lf 3557187619) (lf 12214796342) (lf 3557187619) (lf 3557187619)) (node (lf 14027448525) (lf 981896874993287244) (lf 14027448525) (lf 14027448525)) (node (lf 811059) (lf 1022439174357893188) (lf 811059) (lf 811059))) (node (node (lf 1677910037) (lf 17046741118) (lf 1677910037) (lf 1677910037)) (node (lf 12416516248) (lf 138553901154406) (lf 12416516248) (lf 12416516248)) (node (lf 12765696389844703002650) (lf 1035947769116541018) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9445872513900345000124) (lf 990895281644470286) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2885984291) (lf 100064618807350) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 1144014369366392884) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490649) (lf 140754333892628) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244315) (lf 1153043560733065242) (lf 3244315) (lf 3244315)))) (node (node (node (lf 79791760605869320014184452) (lf 3424599) (lf 140751985311792) (lf 79791760605869320014184452)) (node (lf 90671650296583557193433100) (lf 1144039658738401380) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724082829) (lf 9298167919530025418806) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941731) (lf 140752723509296) (lf 1941731) (lf 1941731))) (node (node (lf 10805715087) (lf 3539327) (lf 999920076709412932) (lf 10805715087)) (node (lf 33538661720085) (lf 117661435084876) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107586627) (lf 1144026463994839116) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 14765719651) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 1035922481221517356) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 9371765739143089799212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218715) (lf 1144052852273938552) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153061709118423230) (lf 5903633724897170210836) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 125905424130211) (lf 1144016568860000314) (lf 125905424130211) (lf 125905424130211)) (node (lf 918844288368394372) (lf 1135019264605519924) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8302034753247350751392) (lf 846761398985261082) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211559) (lf 7674701306558673305632) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286731) (lf 3359035) (lf 1153022670682914852) (lf 286731)) (node (lf 8486322021408760414342) (lf 1035941173053407310) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466154191170060422) (lf 1144031961552699444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 124809066577952) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812062219) (lf 3457381) (lf 972891881070002232) (lf 1812062219)) (node (lf 11879669927) (lf 123156845821996) (lf 11879669927) (lf 11879669927)) (node (lf 52232238784527) (lf 963872580610719802) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941677) (lf 855787289937690684) (lf 1941677) (lf 1941677))) (node (node (lf 14161191059) (lf 13825064965) (lf 127558114541672) (lf 14161191059)) (node (lf 101717107859607) (lf 15301640276) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419007622332438) (lf 981902372551442516) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577781943) (lf 1153011673955860492) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684845197) (lf 123154362794036) (lf 12684845197) (lf 12684845197)) (node (lf 4228341815) (lf 963864886311043116) (lf 4228341815) (lf 4228341815)) (node (lf 69825364418639) (lf 124809334849548) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260681) (lf 6789122477532624715798) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3293509) (lf 7674674288259443916838) (lf 1597587)) (node (lf 11879653541) (lf 139646903238740) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 7527109351664846848054) (lf 15638012101) (lf 15638012101)) (node (lf 1044962122311188646) (lf 118758262661156) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 9887797105876965343236) (lf 3359091) (lf 972891881338437692) (lf 9887797105876965343236)) (node (lf 3288702993) (lf 983092) (lf 3288702993) (lf 3288702993)) (node (lf 999913480378695822) (lf 8412724206189379584058) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 15638077617) (lf 140752723607612) (lf 15638077617) (lf 15638077617))) (node (node (lf 84023517546404981246148614) (lf 15435874309) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825639465) (lf 138553095848026) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061472918) (lf 9298167937122211463254) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 208915598884972) (lf 1153002877996924942) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 990895282853200012) (lf 927841587722567734) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4094107681) (lf 9372080991117006307372) (lf 4094107681) (lf 4094107681)) (node (lf 1144037465621446862) (lf 1044959917650018318) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3227925) (lf 1153035863883120662) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1171591) (lf 3211601) (lf 1153022671488221232) (lf 1171591)) (node (lf 1400995) (lf 1144034161180262490) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 1008906378532257846) (lf 13893197963) (lf 13893197963)) (node (lf 909421) (lf 140752723427366) (lf 909421) (lf 909421))) (node (node (lf 1187857) (lf 3391869) (lf 140751985426494) (lf 1187857)) (node (lf 12550856883) (lf 113262180548666) (lf 12550856883) (lf 12550856883)) (node (lf 14027448465) (lf 8486466156383682871372) (lf 14027448465) (lf 14027448465)) (node (lf 2056437) (lf 124809066889286) (lf 2056437) (lf 2056437))) (node (node (lf 3825410069) (lf 94566925893676) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665770) (lf 139654889193596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610379350227) (lf 8486529217773582450784) (lf 122610379350227) (lf 122610379350227)) (node (lf 14093884496544902529118) (lf 972886380693209102) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11476967587) (lf 1144014369970962486) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 963872580610506804) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345490593) (lf 1022413882503069718) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211553) (lf 972874287273082912) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646727) (lf 3391835) (lf 7010609525898806263864) (lf 1646727)) (node (lf 90673421238057828838834188) (lf 1144040758115811430) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301381) (lf 1035927977907241014) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859787) (lf 1022420481854636088) (lf 1859787) (lf 1859787))) (node (node (lf 11879456909) (lf 11543085063) (lf 1153035867104346182) (lf 11879456909)) (node (lf 1499191) (lf 126457528238156) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 113257751412814) (lf 14430134419) (lf 14430134419)) (node (lf 16913440996) (lf 17181638755) (lf 16913440996) (lf 16913440996))) (node (node (lf 1270064574753816586) (lf 1135001673023848492) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4094124085) (lf 8043618180232095678508) (lf 4094124085) (lf 4094124085)) (node (lf 16980353243) (lf 1022399588180606988) (lf 16980353243) (lf 16980353243)) (node (lf 17249067233) (lf 7231862348601457147924) (lf 17249067233) (lf 17249067233))) (node (node (lf 1026913085091496068) (lf 1035940073407561804) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1026932878649892996) (lf 1008919572671742004) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9445746396616225063072) (lf 1022425977399590938) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3244331) (lf 8191246169420499304480) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 1153025969217847332) (lf 1138821)) (node (lf 3825541159) (lf 1144027564110495822) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 119854821228596) (lf 4899528773) (lf 4899528773)) (node (lf 9003074083391570215076) (lf 140752723378208) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9597722763) (lf 3424615) (lf 140751985377336) (lf 9597722763)) (node (lf 11879637135) (lf 138550008840236) (lf 11879637135) (lf 11879637135)) (node (lf 122609573945547) (lf 102262635135034) (lf 122609573945547) (lf 122609573945547)) (node (lf 16980484301) (lf 891816086956720188) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013756563) (lf 1089620) (lf 140752388325470) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 17046683732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653084887) (lf 1035947767908483156) (lf 135804653084887) (lf 135804653084887)) (node (lf 1693419988264484920) (lf 1153022669072302092) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 12684894357) (lf 126452897726516) (lf 12684894357) (lf 12684894357)) (node (lf 12819325111) (lf 8486484153190006341676) (lf 12819325111) (lf 12819325111)) (node (lf 140202833862875) (lf 140754333827084) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195149) (lf 7674674279463350894614) (lf 3195149) (lf 3195149)))) (node (node (node (lf 172037) (lf 3227975) (lf 7674701309857208188966) (lf 172037)) (node (lf 15637815465) (lf 1008923973335646294) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 8264979114614571089974) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 140752723410980) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13758472331) (lf 3539315) (lf 999917877149286460) (lf 13758472331)) (node (lf 1450157) (lf 112162400469046) (lf 1450157) (lf 1450157)) (node (lf 53331750395977) (lf 1026922977675739194) (lf 53331750395977) (lf 53331750395977)) (node (lf 129757943038128) (lf 1022425979815510078) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 118209782161559) (lf 1089656) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639529) (lf 15033368672) (lf 8120639529) (lf 8120639529)) (node (lf 123159866687688) (lf 1135024762164019286) (lf 123159866687688) (lf 123159866687688)) (node (lf 1711436586065690684) (lf 8191075022739054264334) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 6509830169) (lf 963870384741597238) (lf 6509830169) (lf 6509830169)) (node (lf 1441185969646010400) (lf 100061195714612) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 193520556818512) (lf 1022418280415428628) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162391) (lf 972867689800564762) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204807) (lf 3375445) (lf 990896383437815856) (lf 204807)) (node (lf 12550758539) (lf 1144037459715145824) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 963870383869182006) (lf 1679437) (lf 1679437)) (node (lf 909411) (lf 1022420481317765168) (lf 909411) (lf 909411))) (node (node (lf 5435957263) (lf 3506557) (lf 1153049060707205182) (lf 5435957263)) (node (lf 12550824083) (lf 123157785346106) (lf 12550824083) (lf 12550824083)) (node (lf 15101206729) (lf 9371927886321861476428) (lf 15101206729) (lf 15101206729)) (node (lf 2056439) (lf 140752723689542) (lf 2056439) (lf 2056439))) (node (node (lf 12416393367) (lf 918828890909671468) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124557991190806554) (lf 94563637559340) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610245066907) (lf 9372081019704308629600) (lf 122610245066907) (lf 122610245066907)) (node (lf 115457101795695841518534718) (lf 8191291195521168441358) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351717) (lf 102263641767994) (lf 1351717) (lf 1351717)) (node (lf 55531042021443) (lf 102262634922036) (lf 55531042021443) (lf 55531042021443)) (node (lf 141302345474257) (lf 1022424877619511318) (lf 141302345474257) (lf 141302345474257)) (node (lf 3359011) (lf 7010591498306157215776) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1646725) (lf 3539291) (lf 8191201146618365050936) (lf 1646725)) (node (lf 103915728511141) (lf 139646903238776) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793800333) (lf 9372080996614564446262) (lf 121509793800333) (lf 121509793800333)) (node (lf 1663147) (lf 118759604641848) (lf 1663147) (lf 1663147))) (node (node (lf 14027202705) (lf 425991) (lf 999920076843630662) (lf 14027202705)) (node (lf 34638441930775) (lf 13825114190) (lf 34638441930775) (lf 34638441930775)) (node (lf 46734814781461) (lf 9298140911126400680014) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 127558584336488) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111123) (lf 1144008872412823596) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860085) (lf 9371783753541599313964) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353229) (lf 1022408384273760268) (lf 16980353229) (lf 16980353229)) (node (lf 3187075) (lf 972878684514353172) (lf 3187075) (lf 3187075))) (node (node (lf 10846928731713944436742) (lf 1135019265209892940) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 56630687948871) (lf 1135020364117164084) (lf 56630687948871) (lf 56630687948871)) (node (lf 811075) (lf 1022407286104293408) (lf 811075) (lf 811075)) (node (lf 3522861) (lf 140751985180704) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 1153035864822644772) (lf 1138823)) (node (lf 7046766629) (lf 125353251864660) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 1035951066443415604) (lf 7047028805) (lf 7047028805)) (node (lf 57731273252903) (lf 1022418281489170468) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403045515) (lf 3309929) (lf 972881985733640252) (lf 10403045515)) (node (lf 12819161231) (lf 13690830900) (lf 12819161231) (lf 12819161231)) (node (lf 122609573945487) (lf 8412679170193105797178) (lf 122609573945487) (lf 122609573945487)) (node (lf 7449927759) (lf 124809066807356) (lf 7449927759) (lf 7449927759))) (node (node (lf 46732801122323) (lf 14630469637) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651826838) (lf 126458199326806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 125352379449428) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040507) (lf 1153025967607234572) (lf 1040507) (lf 1040507))) (node (node (lf 14832607393) (lf 139646432870405) (lf 14832607393) (lf 14832607393)) (node (lf 139650796044470) (lf 8486511174787770613804) (lf 139650796044470) (lf 139650796044470)) (node (lf 122610245099727) (lf 846754801915494414) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162383) (lf 7674701301061115166742) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1220741) (lf 3375437) (lf 1153035864956862502) (lf 1220741)) (node (lf 3959791659) (lf 1144031962157006934) (lf 3959791659) (lf 3959791659)) (node (lf 6107521091) (lf 8265060179407863906358) (lf 6107521091) (lf 6107521091)) (node (lf 13282128667113555558440) (lf 1022420480646676518) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7527046280383705464964) (lf 3424633) (lf 1153043563014766652) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 119858981978166) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502292496) (lf 9372080998813587701818) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974947) (lf 1022425980218163268) (lf 974947) (lf 974947))) (node (node (lf 7896026202252887867526) (lf 16912523388) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416630952) (lf 15301804132) (lf 12416630952) (lf 12416630952)) (node (lf 1008925627905540248) (lf 9371954915616207143002) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304224522429) (lf 1153018271159943182) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15100813457) (lf 1026920779524898870) (lf 15100813457) (lf 15100813457)) (node (lf 4765294659) (lf 1026920777309929524) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 124809066479636) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293463) (lf 1153024869035114522) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598033) (lf 3490133) (lf 972891880533131312) (lf 598033)) (node (lf 33538393350181) (lf 1135032459483644004) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124497688531386436) (lf 981884782378696758) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811083) (lf 124809066709040) (lf 811083) (lf 811083))) (node (node (lf 3288604689) (lf 3408255) (lf 1153030369411907652) (lf 3288604689)) (node (lf 29140480991253) (lf 138550948364346) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 9371954907919625748556) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 1022439175163199568) (lf 2056419) (lf 2056419))) (node (node (lf 12416458905) (lf 963864887183458348) (lf 12416458905) (lf 12416458905)) (node (lf 103916399648923) (lf 94566053478444) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 9372081021903331885156) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204310257855) (lf 999920073085534222) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 55528894341157) (lf 1008908580172857402) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 112155823800372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709622460577) (lf 1044959918186889238) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227941) (lf 1153022670414479392) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384601) (lf 3408225) (lf 972881985465204792) (lf 1384601)) (node (lf 103915460010125) (lf 11543150636) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 8412634134196832010298) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693645) (lf 124809335210040) (lf 7315693645) (lf 7315693645))) (node (node (lf 3422724115) (lf 12214255623) (lf 120960776274000) (lf 3422724115)) (node (lf 34638307581975) (lf 125358150811726) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531270608053633044) (lf 1026933972792016974) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800631) (lf 1044959923018727518) (lf 8523800631) (lf 8523800631))) (node (node (lf 981886983751221386) (lf 102263641554996) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8389107757) (lf 9371864818334892130348) (lf 8389107757) (lf 8389107757)) (node (lf 53332690034767) (lf 846753702403866636) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293443) (lf 1153024868632461332) (lf 3293443) (lf 3293443))) (node (node (lf 11342766243) (lf 1144026464598868044) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821735768159698950) (lf 123151745450036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859779) (lf 1022418281220735008) (lf 1859779) (lf 1859779)) (node (lf 3391797) (lf 6789194542823244169252) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155655) (lf 3408183) (lf 7231952429390097743908) (lf 155655)) (node (lf 15503515811) (lf 1008919575289135182) (lf 15503515811) (lf 15503515811)) (node (lf 127008023109831) (lf 1008923970718318644) (lf 127008023109831) (lf 127008023109831)) (node (lf 13134568226422340206628) (lf 1022425977802244128) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 1006739467) (lf 3375461) (lf 1153029269094957112) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 11543412780) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523139599) (lf 8412643141396086767674) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941733) (lf 140752723574840) (lf 1941733) (lf 1941733))) (node (node (lf 10134659219) (lf 12483354682) (lf 1153043564356943952) (lf 10134659219)) (node (lf 101717107957911) (lf 14362001492) (lf 101717107957911) (lf 101717107957911)) (node (lf 65427317907479) (lf 1135020364117508174) (lf 65427317907479) (lf 65427317907479)) (node (lf 17114783959) (lf 140754334580840) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403094669) (lf 8926167092) (lf 10403094669) (lf 10403094669)) (node (lf 16980091053) (lf 1144008871808499756) (lf 16980091053) (lf 16980091053)) (node (lf 52232909938767) (lf 1022431474018287628) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178761) (lf 999920073488187412) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3178821) (lf 6789194543922755797030) (lf 1335435)) (node (lf 11879653543) (lf 138547391594580) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 1144040757645852724) (lf 15638012103) (lf 15638012103)) (node (lf 128108608413863) (lf 1022425978070679588) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7453250302387237781643) (lf 3539307) (lf 1153029269363392572) (lf 7453250302387237781643)) (node (lf 104465014505614) (lf 15033172020) (lf 104465014505614) (lf 104465014505614)) (node (lf 999913480378728646) (lf 8412697184591615311930) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 15906513073) (lf 1044938474623098940) (lf 15906513073) (lf 15906513073))) (node (node (lf 1237015) (lf 15033491552) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 125358956118106) (lf 66524279136309) (lf 66524279136309)) (node (lf 8191327264458147414166) (lf 8412697199984778100822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056411) (lf 999920072951316492) (lf 2056411) (lf 2056411))) (node (node (lf 846764701211852940) (lf 837769595309211702) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4228325409) (lf 9298194935630231552044) (lf 4228325409) (lf 4228325409)) (node (lf 1008928926708973774) (lf 124809066430478) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326223) (lf 8191246163922941165590) (lf 3326223) (lf 3326223)))) (node (node (node (lf 188423) (lf 3440975) (lf 972878686393401392) (lf 188423)) (node (lf 11611234467) (lf 1035947770123173978) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 927841586850152502) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 124809335062566) (lf 15638241481) (lf 15638241481))) (node (node (lf 13892722831) (lf 3187075) (lf 1153030369009254462) (lf 13892722831)) (node (lf 3557187603) (lf 138550679928886) (lf 3557187603) (lf 3557187603)) (node (lf 123709085573321) (lf 1008918473160163404) (lf 123709085573321) (lf 123709085573321)) (node (lf 679987) (lf 1044959921273897028) (lf 679987) (lf 679987))) (node (node (lf 2214797335) (lf 17046683655) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 139653412798566) (lf 1531963) (lf 1531963)) (node (lf 12765696389844702937114) (lf 9371981937213971415130) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9445872513899808129212) (lf 1153024868229808142) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3422904355) (lf 1135007170581987382) (lf 3422904355) (lf 3422904355)) (node (lf 13624729795) (lf 918836583665713204) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179297) (lf 1022401787874983958) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277083) (lf 7010501426313609642016) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1187975) (lf 3473751) (lf 140752253747248) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 126451891093511) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793849541) (lf 9371954895824997842998) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056429) (lf 140749300523056) (lf 2056429) (lf 2056429))) (node (node (lf 11879456911) (lf 125353386082309) (lf 140752253911108) (lf 11879456911)) (node (lf 11363464596172608782372) (lf 119860458373196) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 6107586579) (lf 9372081008709192351820) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 15235514584) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707987) (lf 1035922481355735084) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224218816401005428890) (lf 7527109346167288709164) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305051) (lf 138001326563388) (lf 15101305051) (lf 15101305051)) (node (lf 1148555360443547838) (lf 6789077440436839301140) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 125905692565667) (lf 1144016568994218042) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412634141899923931268) (lf 1144026463994478644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005191840) (lf 1022420479841370138) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227943) (lf 972881983854592032) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548875) (lf 3391803) (lf 972880884611383332) (lf 548875)) (node (lf 1384489) (lf 113258624122958) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093574) (lf 1008926169741606964) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003074085041039229124) (lf 124809335013408) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 2885804043) (lf 3506533) (lf 1153035866164822072) (lf 2885804043)) (node (lf 12819243179) (lf 125355869110316) (lf 12819243179) (lf 12819243179)) (node (lf 52232104501263) (lf 981886979388637242) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484325) (lf 1022421581634715708) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403111059) (lf 13825515598) (lf 17181671640) (lf 10403111059)) (node (lf 135802102669463) (lf 15435874388) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110882003) (lf 1008923970718318676) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577650871) (lf 1153018271025725452) (lf 16577650871) (lf 16577650871))) (node (node (lf 14832328845) (lf 125351036878853) (lf 14832328845) (lf 14832328845)) (node (lf 8523341883) (lf 9298122878036193493036) (lf 8523341883) (lf 8523341883)) (node (lf 12913288357932669026390) (lf 1022439170599796748) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3293449) (lf 7674593214670058078230) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3342661) (lf 8560118003799113007142) (lf 1597603)) (node (lf 12416524453) (lf 139646433132551) (lf 12416524453) (lf 12416524453)) (node (lf 14564335817) (lf 837769591886659638) (lf 14564335817) (lf 14564335817)) (node (lf 1108012517094375590) (lf 124809335046180) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 990906279847919676) (lf 81000834017446539126980612)) (node (lf 1369121227708629008) (lf 16912449588) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 999912930287337614) (lf 8486511182484352008250) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17248690353) (lf 140750105829436) (lf 17248690353) (lf 17248690353))) (node (node (lf 10256777044238889312262) (lf 15436128358) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3825639449) (lf 139652607492186) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 9371954913417183887446) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436586065690684) (lf 8191029986742780477454) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 990895282450497676) (lf 927841587856785462) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4094042145) (lf 837769590141796404) (lf 4094042145) (lf 4094042145)) (node (lf 1144036915530088654) (lf 140752723230734) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3277077) (lf 120960775798806) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1237127) (lf 3244369) (lf 1153024870511509552) (lf 1237127)) (node (lf 1532075) (lf 1135030260326170720) (lf 1532075) (lf 1532075)) (node (lf 14698504387) (lf 100063611879478) (lf 14698504387) (lf 14698504387)) (node (lf 893027) (lf 140754334040102) (lf 893027) (lf 893027))) (node (node (lf 1140973581) (lf 3416479) (lf 999920076306759742) (lf 1140973581)) (node (lf 12282388643) (lf 12482936890) (lf 12282388643) (lf 12282388643)) (node (lf 14027432137) (lf 9371909871923351961676) (lf 14027432137) (lf 14027432137)) (node (lf 2007267) (lf 124809335324742) (lf 2007267) (lf 2007267))) (node (node (lf 3825475609) (lf 819749699107340332) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665754) (lf 837764092583641132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610379350219) (lf 9298185957018279116896) (lf 122610379350219) (lf 122610379350219)) (node (lf 14093884496544902529086) (lf 990900779202691086) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013838499) (lf 918836587625283642) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 981886979388424244) (lf 1613893) (lf 1613893)) (node (lf 123709890961617) (lf 1022418280549646358) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244321) (lf 990888685782564896) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1187973) (lf 3440987) (lf 7231970454783723536440) (lf 1187973)) (node (lf 90673421238059478307602444) (lf 1144040758250029158) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724033677) (lf 9371981917422762115126) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859755) (lf 1022421581366280248) (lf 1859755) (lf 1859755))) (node (node (lf 14026940557) (lf 11543830572) (lf 120960776192070) (lf 14026940557)) (node (lf 34638441930803) (lf 13691191372) (lf 34638441930803) (lf 34638441930803)) (node (lf 14698569923) (lf 8265105228598277226574) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 17181728984) (lf 2023543) (lf 2023543))) (node (node (lf 1270064576834265106) (lf 1144008871808172037) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 4094124077) (lf 8264979109117012951084) (lf 4094124077) (lf 4094124077)) (node (lf 139103322218701) (lf 1022401787203895308) (lf 139103322218701) (lf 139103322218701)) (node (lf 17249050849) (lf 972867689397911572) (lf 17249050849) (lf 17249050849))) (node (node (lf 1026915284114751620) (lf 1035940073541779532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 1026933971449659444) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 124809066528794) (lf 1859683) (lf 1859683)) (node (lf 3375405) (lf 8191291205416773091360) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 990899681167441956) (lf 1204357)) (node (lf 7046766631) (lf 117656804573268) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 1135026961187029044) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 140754333990944) (lf 1892455) (lf 1892455))) (node (node (lf 10403029131) (lf 3457383) (lf 999920075904106552) (lf 10403029131)) (node (lf 12819243151) (lf 139649520484396) (lf 12819243151) (lf 12819243151)) (node (lf 114912858300559) (lf 1144016568389894202) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484269) (lf 936852083230507068) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161240211) (lf 1106004) (lf 140753059414120) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 119861129461846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881943) (lf 1026943867054456916) (lf 122610110881943) (lf 122610110881943)) (node (lf 206716307161144) (lf 990895281510252556) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 14832378005) (lf 8926462004) (lf 14832378005) (lf 14832378005)) (node (lf 140200551866551) (lf 981879284820557868) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025162959) (lf 1022405085873045518) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244301) (lf 990893083158052886) (lf 3244301) (lf 3244301)))) (node (node (node (lf 303109) (lf 3260743) (lf 8191210143922015158310) (lf 303109)) (node (lf 15637881001) (lf 1026938371845161046) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 8412553067204515938358) (lf 5302231115) (lf 5302231115)) (node (lf 66527500754985) (lf 1022413883576811558) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11611021453) (lf 3252619) (lf 140751985410108) (lf 11611021453)) (node (lf 1450153) (lf 113261912113206) (lf 1450153) (lf 1450153)) (node (lf 12396644407632502292552) (lf 9371972912422530613306) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 140753327751344) (lf 1022431477373730878) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 118209782145171) (lf 983047) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120639513) (lf 138553498501216) (lf 8120639513) (lf 8120639513)) (node (lf 1008925627905540248) (lf 1144031961552978006) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 208915598770236) (lf 1153009475066789902) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 6509830161) (lf 981884783251111990) (lf 6509830161) (lf 6509830161)) (node (lf 1441185969645944864) (lf 963870381587218484) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 193520556818464) (lf 846758100450377748) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211543) (lf 1153018271965249562) (lf 3211543) (lf 3211543)))) (node (node (node (lf 204805) (lf 3391829) (lf 1153025970023153712) (lf 204805)) (node (lf 1417261) (lf 1035953267547095140) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 9371909859828724056118) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007727) (lf 1022421580829409328) (lf 1007727) (lf 1007727))) (node (node (lf 2214731789) (lf 3539325) (lf 7674737355146901635140) (lf 2214731789)) (node (lf 31339638579221) (lf 125356808634426) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101206673) (lf 8412724216084984234060) (lf 15101206673) (lf 15101206673)) (node (lf 2023651) (lf 140754334302278) (lf 2023651) (lf 2023651))) (node (node (lf 14563877015) (lf 927836090164428844) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559979) (lf 981879282806980652) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245001371) (lf 1035953266674679908) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304358953183) (lf 1153035863346249742) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 55528894275619) (lf 981886982274367546) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734412161093) (lf 1135009369000722484) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890896033) (lf 1022425977131155478) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424547) (lf 7674674284960909033504) (lf 3424547) (lf 3424547)))) (node (node (node (lf 1253521) (lf 3244383) (lf 1153024871048380472) (lf 1253521)) (node (lf 97318390243469) (lf 139647037456504) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 7600977394952135344186) (lf 130306960629901) (lf 130306960629901)) (node (lf 1126029664382959786) (lf 124809066774584) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 1204243) (lf 1105972) (lf 140752253927494) (lf 1204243)) (node (lf 65425170178103) (lf 117661569302606) (lf 65425170178103) (lf 65425170178103)) (node (lf 186922681647172) (lf 8412724217184495861838) (lf 186922681647172) (lf 186922681647172)) (node (lf 8121147447) (lf 17181671523) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627467) (lf 100064484048948) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860077) (lf 8043699245025388494892) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135030266232520908) (lf 1022413881831981068) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3195139) (lf 990893083023835156) (lf 3195139) (lf 3195139))) (node (node (lf 10847144904496058220550) (lf 1144026463994478597) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98530627489893313900199942) (lf 1144027563506122804) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811043) (lf 1022408385615937568) (lf 811043) (lf 811043)) (node (lf 3211569) (lf 140752253616160) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 120960775913508) (lf 1204359)) (node (lf 3825606697) (lf 126452763508820) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 1135030259721961524) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798918) (lf 846766896543399972) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476787339) (lf 3359083) (lf 990896384243122236) (lf 11476787339)) (node (lf 104465417191590) (lf 13825065012) (lf 104465417191590) (lf 104465417191590)) (node (lf 122609439695047) (lf 963872582892437562) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523735119) (lf 120958896332860) (lf 8523735119) (lf 8523735119))) (node (node (lf 46732801155093) (lf 14630821978) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 14362280022) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 1144039658134208596) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007707) (lf 972886380558991372) (lf 1007707) (lf 1007707))) (node (node (lf 12684796045) (lf 139646903238708) (lf 12684796045) (lf 12684796045)) (node (lf 4228358201) (lf 9298167914032467279916) (lf 4228358201) (lf 4228358201)) (node (lf 140202699612375) (lf 1022420479036063758) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211535) (lf 990896381692985366) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1351813) (lf 3440973) (lf 999917875672891430) (lf 1351813)) (node (lf 3020251147) (lf 1008926172224684122) (lf 3020251147) (lf 3020251147)) (node (lf 6107521035) (lf 918834387595395126) (lf 6107521035) (lf 6107521035)) (node (lf 108807751456828358694338600) (lf 1022421580158320678) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1171471) (lf 3449251) (lf 1153049060572987452) (lf 1171471)) (node (lf 1466419) (lf 123157516910646) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502259728) (lf 927853681478058060) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974931) (lf 1022431477776384068) (lf 974931) (lf 974931))) (node (node (lf 963870386017198214) (lf 16912449543) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12416630936) (lf 138553766936676) (lf 12416630936) (lf 12416630936)) (node (lf 123159866572952) (lf 1026940569861783642) (lf 123159866572952) (lf 123159866572952)) (node (lf 139104127525053) (lf 7010591488410552565774) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 123156108083344) (lf 1035927978779656246) (lf 123156108083344) (lf 123156108083344)) (node (lf 97322144410151951708749891) (lf 1035927976698888244) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 141302345490653) (lf 124809334915092) (lf 141302345490653) (lf 141302345490653)) (node (lf 3326231) (lf 1153025968546758682) (lf 3326231) (lf 3326231)))) (node (node (node (lf 335897) (lf 3539285) (lf 1153035865627951152) (lf 335897)) (node (lf 26941055082509) (lf 1144039658134208517) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531386380) (lf 9371927874227233570870) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811051) (lf 124809335144496) (lf 811051) (lf 811051))) (node (node (lf 5436088337) (lf 3441023) (lf 1153035866970128452) (lf 5436088337)) (node (lf 33538930286629) (lf 139650460008506) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107603027) (lf 1026932873280389196) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 1044959922079203408) (lf 2056403) (lf 2056403))) (node (node (lf 14563942553) (lf 963864887317676076) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276715) (lf 1135001672419278892) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224362949183415074970) (lf 1135033558257041510) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153061709118619870) (lf 140752253468686) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 88253503491431971867082756) (lf 1026922978548154426) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 981896874993221684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441441) (lf 140752723296278) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260709) (lf 972880884342947872) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1646745) (lf 3440993) (lf 990896383974686776) (lf 1646745)) (node (lf 130303739076749) (lf 100067101294636) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 918836586618650682) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693613) (lf 120958628094008) (lf 7315693613) (lf 7315693613))) (node (node (lf 5570207763) (lf 12214919222) (lf 999917878491463760) (lf 5570207763)) (node (lf 65425170161703) (lf 126457662455886) (lf 65425170161703) (lf 65425170161703)) (node (lf 186922681532436) (lf 9298185947122674466894) (lf 186922681532436) (lf 186922681532436)) (node (lf 7986798679) (lf 140752387334238) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805797013) (lf 112159112134708) (lf 10805797013) (lf 10805797013)) (node (lf 68723570810925) (lf 927836089292013612) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701915) (lf 1022420478901846028) (lf 69825498701915) (lf 69825498701915)) (node (lf 3416479) (lf 990896381558767636) (lf 3416479) (lf 3416479))) (node (node (lf 100616656707747) (lf 113258758045774) (lf 100616656707747) (lf 100616656707747)) (node (lf 127007486189767) (lf 8053751860) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859747) (lf 846764697520144416) (lf 1859747) (lf 1859747)) (node (lf 3424565) (lf 8560081973902582349860) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p38277 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc0c46f8809917e202293bc8bf116322c436447fd919e1ff293ac7cb0f3b231c3ce5273916e1f3a678d27319e234a2939c5890b1a33d2433c6ff0a12219c30f4f0791921e5276bc15f01e2020a727cf071c9e187476b527181e6020a937c37b06e22f4a936c0470f6e04aa935c57f1a4d49a61e784f68f1b1e3409188a90f5d499e03284c124cb1e2c45b884ea4c7013415347dd916e1f72930ca6114ca020a92fc0e9010549760d28284a25344a41d9525b82c2020a678c58b19e1496611e837706a1495e15a82a2a3e747cc895525589d20f242045253863e0c5c087815502754946916855f0cee13c4277824b249f091c0185137870244da926c2d505a6474a8f0c72523c1492e40b882310e9492639287050ec1491e390839323e9491607881bea427484c3b04865917e2192921c0f5010549064118816912f22ac44b51b38e420e4c8d948d991b220343a7c71d0e9e1b041a6523f90fa16da91ed167119548ee390838d236548e6270857b0a8548de8e58676a46b233c43e52338df21a6c3a6523184160a82917c0e7019548b633686e30abd48ae1fa861ea39b220c8e6522984660d12913c4c5095148962208478a44710b404152218c621ac28ebc72922460d9c89282d305aa475a90fc1b902d61f2c3e0c8c70f8146968d28064a2471ca433a825304aa448a90ec33d2135486e270850aa4331ca41cc8764a42f189c32547858f0a1fba90ac68b0d61484e36d8360914b22943315211889619da3a2c5650e8a1b442ac520f8e0e1d7a8eac7290dce0b4c16a91d50ac1482e394920b0ab54836394856702f615742ad867524171b9c1b4477f8efe23328e1c71f0d02470a904c785240f232c3975205849e19da901d1d30ced4806394824f07321d9c36d8368a3ff1ca4127839906c21b6c3b351fd849e0e048fdc69901760a1a8fcc8db10d5473638f85470a8a19648e647538e3a1d4a8fbc407223d458634f875286c71ca41b14845a2c221128fac6fd0ea1220e38d88d911ba1e143bf88cb10da47d23c0c781110547d62a391f38ca21cb20a0c10f028114e62ba847e8a6b14d403f8538a3e31a048f6452d8fde09aa293c52d0db2149a8f7c44d089200c28f6c71d0e5a47ae8dc91e98e3a1be434d874ea3cf08d432546238be6188a8f2c5fb080e1c2c31751c58882471239bc6810e6d478e3b48760a3c30e643b051df87361d8244fc785113e198a898c5f90da60b348989173045618428eec68d056a0a0a439c78110e5476e340858b0e3a1cb4465878510d623648a751d9919e21b28ebc45123ab113c01851d3888e110c01851d18e9a457e8af886ca39f0e0c34b8282912b225446f51cd8d7e1d328e5c5fd0bfe00c28e4c6fb0b1a1d32420c8ab1081471e2b786950e8d1dd63ba879d0185471634c9186a38723643c288cb0e5946c633485fb236218441ff86cb0c51470638e874ea36319a42208449236146fe2fc86eb0d1e18428dec24f054546ee05d8284a37346a446c4895917e225219fc33f0cc5219e44b88ab10cd46de3318871115622928dac0bb051146ce164834ca3630f94309474d8e3a1d3241ec83d10d546be46c883d91b620f28d6c1610689226e418889aa35721ac8d4c8db1195469e0838124a34b22a43c651a385a21ba40898318a3430f04205519f8082026c23480bca33b00fc11281cb03d9466e185833aa3331eac8cbc8c90f9905c6274855a82df05c4005816e821b043408586e8a32b04e4387813aa23f1c3488f45158a1e14543745193807a056404151798c4e109c8bc5191839607aa8c7c053078e1104204518da30e19dc393817ca317089c1128282893f127c1e38408a31346248c5840f081a12641e08478a31710842118478a313127c88e51878e52092433b518582c210cc8c05183888219da8bcc05122f146060288229010545fe2ab8676a2fb091434c917b888a19da8bcc20d005e10328bbc053084e020a3edc8c90fb545c60289170a2e708948b9517582ba06fa8b9c051039608328b8c20d0032020a418c8c7106145be391868f0dd61d0a8b6c43101051cd68b6873511961e1440688ad069a197c364516d8c9e194c364834d22d722c445f8810a2d31374284516791b620328b2c71d05921bf41aa91450e9d458e8a585b4a2c3236c43d515f8efe23728aec4b3086e117a890d1210ac144fe2f8867f227d456e19183b4a2b321ac26f83db0f0a215427b460f8bf2183a1b1c36306ca1b4c3358748a2af1ee445b87a0a2ab1c3c37451538552099a8a8c727088a157a8a7c71d0d3e10ec3a686bf0a8545363918695088a1d24368855e904323941db87838f0620828a5d12710f5452639384e90b3a112c2ac51478e4e13a42ce844b0ac14506341837f0e5d44ee38e9146901f1c748a08785119644ec407877f11ba451e3a9864d0e5d451646e9143919e203a8a0c71d101a23641a786c10ea144fe0ee8608a27b12cc2da513b86a2194c39751398e3a21ac43687850efe232c46e872d0c9a1d3289bc24906c944d63188714a2671e74463884a9143198c46e833f919e228219ec33f00fa0cf2898c2cd05a60832897c6f5225b0cc438b512b8e3e137c2a151299036449e46d88d88e671a0c1be8732a24b157c3738366a247157c890c4ef09e200c288fc5fb041618ba88ec3c70821446e3848766a233160421b83f50921) (ReplayFast.packedGroup 6 0x10e4895519b80664a628c4c72724a1459638d8734a29f17e49675131803a49fa433c5f310cd449691a9252a2431c6c8f951198e4e448246dc6ff24551d163938744919f1c9490948c980a64622463c729224922fe2c5914e917b0e4c8b248b78d3a4462310c5f30c4122d639291a891671c948ef48ad8e524a6a455c047250122a62f9928e914f1c8492c48a58e3e48e2399c71b0e65228e0289130913b05548cd48938d3246d2445c72523c5222638e91f486a31c841a846058be21812090c0350241187e2f9861e83c300dc0f041e3806e078a0efc03703bd0f7e01c83de87bb00e41ee40af806602ba055c033015502b601980ac816300cc058412d808e04b2095c047025504be023812e8253011c09440c1808a0302061c045018507de02481f683f301240fc41f5809207d20fdc04903f5048e01a812287f3012c1fc43fb80960fea1fbc04b07ed0ff602583fc8ea31c743a843bf919e0efa42bc8cf10ad221646788888fab236c3ea478f91b61e3a430c8db1125214646d8860900b236c40240139152004a3efc8a90fbd1e6645487988f4722a43d148379152214241ac8a9106d1de645b8778905722dc41547e7916e1f9a3dcc8b70f711eb645b87ac904722dc41a48039046200a3fac8230fe921a6442886890bb221442e4843910a210a43cc8ab1149072645f81c890b322fc45e47ff917e1ffa429c8bf10b120be45f888a90332064417483b9032214a414c8191075209643c889c8ff321e43fc47e990f21fa23f0c8790fc11dde46487768fdb232441447c391921f0a3b9c8c70ee51f8e46387e28d9322d436447d791661b223eac8ad0d91198e45386628f23228c33143bf904a0efa121c7ed048507263eb81c88f1f1f540e440658f2201923c4c78f00c91e1e3c480648ef71e1c03240138ef6004a3bec77d00251de63bc80128eef1ddc009486d91ba233c436854aa2c31c748b0434d8e420d321aac72106a90d3e390834e86a71c841a9472d8e361cb23aac71d0ea9151e38f85468a971c7c2a545438e3e150a2a2c71f0a89152638f85488c0f17c430346098be2182296fc05325bd4b8602992e0a5bb013496e5197809e465a917c04d245d4bee26292c8a4131a2c90452bd8d164af292ac05324a944de3949136a4af091492b520f8e4a483a8cac04f2329469e01e91a6a343014c8d051cf8492473a0a0c04f0281471e39191c6a3931a7c8e441718e4e05c224fc053093d46461129190a2f308ac8bc420d80a20832206c0530819104602984108817014c205440980a61022207c053081d4476029911c8ec71c943b147618e4a1d823b2c7250ec91d7e392875e8ecf1c943b3511b8e4a446a0f5c03f03d51576393855c8ab71c9c2ad43698e520da22b0c7270ac1156639385588abf1c9c2af514d8ad245320e9c5ff03a50f362fe83cc8c5f17ec317413b809e04ea09ec04f027904fe027813e8197013406540bd807602f2092c03d024904e602781388c2317e4308462d8bf618b2315c5fb0c5518a62fd862883d300fc0f441f1807e07c20f6c03f03d907be01f81ee87cf01041f343e580820f921f5c04107d50fa602083e887db01041f643618e520d821b2c72906c90d9e3948366a2831c6c8a046138bf2184a30ac5f90c291d2639187488e8f1c8c3a347438e461d0a3a0c7230e814b8e02692e2a5a71c6c96952ab807e4aaa952c68d254948b6393922c9e1b098412e8f0c8ee71dcc00952f98b8e14da97bc0a10ced4bd620685fd07921ba2979c6e902324baa978c66f04aa094c977c6e925db13ac2768030a5d719bc33680a723954ba67f190770762413a973c49509b2165422952e5836206ac04b80bc8c431a6c31052e381d2125c96e52e189264b7e1e3840aa5bb028406552db849e0e5415152d99606163459052d78cfe077413352d5966e15fc59652d38e3e1c746a552d180a6149a967c5ff0cde07b414252cda59e4b3293fc029089a49fa967c5850afe33d2966ccf90b1634ea965c16106754b2622084aaa55701ac01081eca46b013c028831ea413131435b4817902e208c95548d98e364822466d2351199203638d88d88f0b1e1440652078cf61c6c90352c78cf61cbe38d872ea58b0df41b88952a5870b9c13392c190021fce45587f2a57f404c7be82e320ed4af601d804109a2120a95dc43b22554ae601e803f1b7238841718e6ca56f1f040b547318e361cc295ac4c90d6d46a61cb876091b31cbc8d488d8909322ac42452b38b121d32904d20910194ac646b878307654abe38d91eb0e5d4ab616182e6a55723948f452a985ce223644688ab10014a9e11e836f24754a9601d803f056a091414252a3911622fc3f852a185820c8c18048b1917e136c458516ba2d61b2294fc1dd1c414a761088e4aa50b4a14032529b85220a5c1b4529980ca4a14058529789921ac294ac24f072a0a9a949d167103521ae43588db10f616d2948c8ab11191dd60228774818b0114062528f8d36187a3c5c8b70f1601923e9c853037220643e9528d897e49969328064a517222c45f88d0a513055404147b5918e1ed2457c8cf115e1b223c6c78d00c949ce0dc92730f711eae46487aaa50f019405592859e0e1e22941c3b11c2d4a0607c812aa32f055c09c4795a32e1e5293fc40d095d49f626b8082a4f7013402882a097870b0c1648bc2a4f3)) (q (ReplayFast.packedGroup 6 0x52de3da8128a96b19ac33a847ea9671a1c32554b18ba2173c35b54af90521efaa21c7890ff31fe415751138102510a820d041222552b6040807d0a6d52ae094801103e952a62d88534a94f15ac9d354a5884e103aa51c69927d552860af853ca93f206c1da4775811a1dd2a4ed0690b66417aa4dc4190f155266386820b0c55525e334867505050c7623284730ced0c5618e86db062951a60719468839f073c0f654958b9e14da086c23100560434a49c60b03d9524628c813aa91f0c3c18386e8a91b18341f4548b88da0f92a44c0fb0245521e07c81230f521ed445547b18fc21ec2a42c2f9038607e2a3fc08728fd520e783879ea8570484a15812aa8ff030ca3f879ea90304040b6812b0f721f12a3fcf07015951f604480ab02da1f043c9547b812a038c06554798dca1b5c18d474f8e4251dc43c881311c21d3aa3bc6bd0d8a51d68e09145069951ce11681eca8e308bc0f5546f85820c8c173546d81e245d2a35c147289a04043d087b90255488e020922297af18341f64b738e522d3c394872316e62f5c1b78b5e96e71ca4391837906da2dcaa34c0950179519e22094658ae24e02a31c4f710ae22eaa30c58926fd517e5b7837d1961517637a857b0a112e3e1b88b8ea15b42d485685b31fbd516e32691c0a8b31f5445c545785924592a2ad28b0c09514e360834ca8a30404094544f82b20d12a26c08d01853db63dc8128897b00d401c80371ed912de25b805d0979512e1768342a8930c2c09f5447a5da14a244ac6f923d222544545445853619daa21c07f0685510637c91e9268a50fe42c88dea87b070c0ef4dc7818602346e3543b84ee07aaa1ccdc105ca38ca935cd3124d634aa5c7c36f171d2d3e1be837106f62d3aa1bc041007611f2a1ac6d306cd5076166941ca867137427c543182a604faa17c2090c5d50b6090942b8f561eda9e3c2c1278d50a61668318a7bb0e649ee540da81a4efaa13c21d234950961cc824f23c21b6c1b454238cfa4f82a10c7990f5d507e161836d069d50761ca941b849e0da2a0cc6f10ea1505e0b28366919f0e644675415a5e20d82a09c69707061d0aa08c2cd072a501aa07c10f027550362db885110f5502e35f86590a8550261608302a80f093c9e9540584920e041b0540391c623543a9864d0e5922d638488b4a8031a5c3a153ff859a1ba29fec6f127b14fee38584070c514fe60ee8606a7ef0b0493b53f589be1bc49bb48b38e1222ca9f9c6f324ed4fc6329872ea7df091414353ed848a0a8a9f5c2450ced4fa606b80b0a7cf077417353e589be15129f1c3990ecd4f861ed8608a2b70dec8ad53df8702092434c91870dca0d9a9eec24f23c2233c36d819106d14f6e8f78676a7b31cb48dc8750a7af130c2209386a7ab19742a153d386d206441b053d1812a00c29e7c681265944e689c91cca79b054409c53cb8e1618aa9e4c41f24c94f1e2f9870124ed4f1642c8716a7871f5446553c1810201f429f53bf89ba142a9dec2c9069d4eee0ab813ea773200c36453b78882169a467c24f119d4ed60af853f00f606fa9d9c6550e994ec60ae8342a6870e049a153af82a604e29d6c69107d14eae98591ab23514ea60bd91d6a74f11149c053a591be1d429d1c17b272d4e8634b83870e914e7e1b7823d06a14e7642c8810a7371bec3a8914b0b6d4e661248360a72f11142b5855e919b1cc446685b6a72b093c1b3539390a6216493b84f905ae1c5a9c8c41f0446499693284baa71f21cc4718750a6ff1bc49bf538d8cf61cb29c5c5750e910d8e1c28362a713137c9bb528f888a4a3a9c3c407094d4e161e283e4a7071c143af53818d3202ec23f537fa272150c32886590e5a46e43a65377a24244e42a188dd26ed4df6411884ea6f719343a65379a24e150c9bbc6590e994dd6318937387de18a29b8c8730a894dbe8dc872ea6db073c0f4536b90ba23529b4c3c108114bf698584b325fa23529b3c72f26cb48f41a7485b87b613dc22e884110b54c76270934e8adf15bc98e53638e0a10942198628a6c3043c8ca535fa3b2150a9aec3ef094d0f761ee935b903201929acc68f0dd61d029abc3850739218643088b8a6ab18c43895353915e23729a8c8730fad4c7e347931ea69f0f6c929534d8efe22ea9a5c15502714d260b0853ca68f058429f53458c661c529a1c24906cd48fe890923ea6832164437533fa24222ec38b533d8f124cee3f481f4a6730a8c152824d04194cde10b878aa66b093c1b0533385860d3a998c63323e719f48f95253a4a646a2997c8dd23b246a2996d1ab0e5d4cae341872ea65315c42f6462184460854310532787b6439a890d1d90efe4482992c4dd09ed4c8e3bb879ea64304b43da877aa63f1bac307531d8d2a1d0298dc09d245d4c6604e80caa62f19a43a0531589861104253531388722292988c605261f13dc986c85d111d4c2e340872ca6131a542b48740a60f46ac39848b7896622da940c44b25014c16340929b260746ac39653018aea1a543a352ff8a2614f297ec7810b694b3e34a85750e814a6e27092998872150a947c5630ab14a062b38558a4ff08b40f852598876150a929c4f724a3214c4375239821e04e2915c4390a8d484e293852509da04e28fac59109d215628f9c3db0c09211e42391e390ca1422820d0410c3a43ca8efc6330e2546d63b9877aa353) (q (ReplayFast.packedGroup 6 0x4a5e3439296abe715dc0c8916e85230a4433b426f81f60b8c090426584ca194c13755f18c164672af7c1570a2e04eaaf6c147020249cc09455eb8a36044c09d55e9821e465aaf3c2110386078aa43c145290d579626c95e38d1612028ccc1b92332048a8b6c0f522d9522e214948aabc3023406055dfabb60e9c74755dd87520e8c72a4e519ca239541d88e6c9ca30eb41d78e50abb70eb41d18e6eabb302748e55439a8723aa2a35c0d128d556ae33795aaabaf013c0289478aba7137ca8855d1aba2574aaeacc67071a32caae9cadf071a2b22ae8c38f07222acaae3ca9b071e2ac26d9cdb31c3a39b41728db4ab6b03446d24de1a24e1d425f8c6970d9e0e1c3a187490cde17e42fe82570aea0facada8de12b8e38145f881a12ba12fc6ada83872b8e38046f086970d9e1d242ba87431b62574c5f882e505c237d4aaf8dfcaba717e42fe83eb1c0a19bc12b818f2ba30a1c6b895d10d5e3822ae8c45b01b602c25f8d5b52b8e17e434b86cf070e1d0c33785fb17e2384c35582830462192c2198e0c97e3571c1c381a7016656d434b86cf0e9215cc33795b30dc61b947068bf10232472cae7c06d00d214fa5f8c5350cda17ec2ff804f02ae550c28b91cb0a7e381c7088137010210bc1068e09094e37dc244861d17e15736117889cab8f1a5c36783870e9219bc0cd95ab851251cc1434de1ab6a1a5c36783870e9256acae3818f03363782ad5c7970f5a56d434b86cf070e1d24ae3819b016606847008db101f656ac6fe95cb85c2053409055ab82ca19bcad9955f2b560a0aae4c14501f204a2ae3c6970cde0e1cae2c2b5050d56d615a95b4ab871e5c0da878aab830a5c6d055bf885e14faad5c6e30dca08cc1a2806902aa04648e555a7ab4e3b1c20d8edea53b56ac94e8e32ab7b0b94a1e55b58d2e1b3c1c387490ae619bcada8282ab73052c6de55b5ab6a56e2addc42f0d6956e6adc808100fa08bc29f8e76ab7317e42ff81ecab6f17e48ce55b58bf217fc0f6808100fa14fc1d68e9cab6700fc01d8288ab63035cad7c089015551ce2fc85ff28e556b60ad853e9b6756b46dc82df1b6556b617082e31c4156ae10e82171c3156a601c80371c49569e20f841d1d7d5696a1f91e8ab47035c06f8d86ab4311d41f5559f806a00e46dd4d99809201146cc4e379c6e39841098e4a9c6f088410b8e36aadf1094ab7559d9c1a3b642d98ee8ab370584212853eab331eec095559780f201dc1a2559580fe02041a255938bc2175c3a05591819e4692ac7c0d7011202ac3cac7950371563620b8786ab170cac5dd55898bf217ecac3c2370c9601fc1a2555f8bf217fcaaf5585a2ce1feaac1c49b081556063018e04aaff051c0954dd78096011c6eb557d82aa1b5c37185fb0bfa14ac2948499081555ee219864aaaf30cc45f155678dae1b94ab355778bf217fc11881eca62319f41ed9310aaeb1274a3d55738af613842a255718bf217f41f4556f8bf617f4289840c87cf11b421483e69b8338cc6e082e31d0555b621483e8aad73a0c1d88e60aad3383c73e83b11cbd559e09b831aaacb03bc26c55638fc61deaab0c58d15f5557e11781ecaabb180c173555b9c2a3a1c1d88e64aab30ad435955578ed21d7aaaac3872aa71bac3a4555182f205d4018554f8b1215fc64d554d9932160c6525217884e485aaa2c0472a8a3cc2aa5d19d2a7a5526349860ea42f08ac90b554787820fa2aa2c04b1ea23d6caa1c1570a32148e212853a8a3b147429186e8aa831f343d58120aa7f08a410651a782a2469aa9ec1cb03d15176270945caa770b4c1298360aa731854118860ea3af05ec2b591d6a97f1bc4a5f85b6aa6f1a9c33b51d5888a158c2ae51198dce475212ac67504a6095488c553589c2152aa99c39111120caca98d3c511bd54be1cb911aaa5b08dc0ae8344a6ef137c2c59376aa5711042629386a987530c45c5529888a1562a93c22f03e154960ab853eaa4722e438b53cf875a1c5a94dd3cf253554869b7874caa3f07749dc551d8d161344358551b8be6236aa8cd22d0ced545e0a9813a8a9b1b9c2a6855522460da2a8ad1ab0a91544e39691ab24b154464359258aa1f1bd4a86c72d2a174d343894fe585821c0c3ea4fd78b3e1d9a7e5cfcb1fca0e947eb5509a69a1c5a8eac56108a24752a83c4e90a495416203870b0a494ace37d92b2aa071dfc39751838bf6460a9ffc72927fd540646f88590e2553fe8939232a9fb490447291c0a9f716440b854f98896129aa7bc76d0ebd532e33f833103ba532aa7ac391238153ce2c8928e90c32214389461f90c2187aa78c7fd117553be8e0865b06994ab619892aca9db0b341b054eb88ba12c435854e98c821ac2a73d43f238153962cd9382a9c70cc416188af11761c529dcd46f05824ee2a70d29110e1210e2308843111d537e2ca875ea9bb08c40f854db885a0fb2a6cc2c10fa9535e3b7856ea9ab4cb492c54d386560e349539293a5260ecaa68c23d0699533e2619224a99b164429254cb8c0e1c54442c885117553260af94c781e606faa62d1272381530e893874ca9830dd439754bfa2961d32a5ec17b296f13a49cb54a385c6077a8c7d18f0ced044608981110dd1524622094a28f4f20a43d34483a96e1dea23dc157292111de241866908f511ae23b846b0ced52ee06f87d3097152e6169825306cd) (ReplayFast.packedGroup 6 0x1f52b92c20703a653743155047a08e0ea47ec572386620cac5e244f389be15221e5c3cb09e5482e90586750ab95c8614f922f054d5c7e11286250c21465e8cb852ea4c70144931571d81960a92b8dc53b02ae058418a5719ae22020421681e90c215c5e0aa8344ae2b1c7c26f88aeae27095488c8368ae231854a9c81e8ae1f08140184d118de21bec688535fa56613842c4935f11b95c3634686b6ae175c2c1c7838d18a15c2e64b8391185d5c26083813aae0f16649075705856a1a3435982830c620754b7f5255849a08140e9449fa932447c2139255093e157ab81d2c71196459c893867b26ce0d44360865b23815c0637886fd189d5bfe33d8606adfb11142ae56fb8ace5bdab7cc6f1103a206c3bf912728b61cbab7bd6f12aa2156c2ae84f12deb114401856f38412074ab78c4ef089e1562b77c44501761a6424056c18dee5b02b76c6e30ced5bae2c984aaadd31a341248282adcf1a2444586cb0e855b961b681dd29a2561495656e386e21cbc4659167071e1bf491d865b26dd5b869b796b99196196cb5c56df849253b2b6ec2452db71a3433b56d9a23e5264b6bc4270811519e2619466adab159c9d454f389d253ca3a2c7470cd21d12b69c7f511ad4dbe9b791c0a4fb135493e54d185860dcca6856d1864e1bdc38a56cf8bf64f6aa0ac7292829228638e88a097af10bc5eb43dd882a0f72b66c159024954ce3789532a333052c8cc54d58afa53529cdc58327354bc639492f0a5eb014c97a51b38dfa46cab11c1012c455b2e3789520ac970404b25554f828e06e2aa6d54f2a9951de32a9476a4a7137c929514f8cca453ab5ec6892d7949c6027927084df053413755ff81aa57faa9ec0d52a7957f620e95fc815f035405755bd842256f2aefc3212bbd5b260a58122ad8f033ca3f54a38436528a9a2c6f3268907262fb81c88f1f17dc3c743bf8bea0efa46dc69d11b55afe34896bead43109cb50460d84621832a49c231292558062e19600ac7708dc9655607845658eaafbc42b2c0d56ae38395f6a87b0844a1e55558d1e5552aa3c6652b55546e34e951aa9d31a1ca74542f8e1a50baa1dc22d287551260aa94488c431be431048ab828a22aa454c6f911515516022954488431084aa356c5885655c2a7ec7050ecd4da62109368a5c3108c97051a1884246828c8c03f232146ce1c994fd236522862f988a123d15b0e1cb94ecad830cac38a56bf8aea5552927c76922dd462605d85f9088a4624240867702ea05e41f0924ea7df0ad49f756bd870e1da43a356bb870e1d1ab5cd16706995ade2b69552ad6b11142b5855cad6758c431454758c9a194ca3a56b18e1a18bab57c4330a7d496e119925aad5b08b40f456ab915e201c18056a9885e14eab53c4230932103ab52c1c303c1003e1fb800f01854bde12892f6ad470144018820902715a86313840aad3f03a424e93188c1b18340f656698d1a1ad2899c0cf010e12342d9953d226612e28b6c0ef2cd1029611a916c814702940518676ad3b1154b18446f88de58c2b4dc5130b4d522e1e0948aad331274b4bc0e909b15a5622096938d1619da938c15324e15a463838760ad1f0dec19892c7269a4d12a69c36f29a55a369a191872d1705dc0b991caa5f71a2c220829125f55a2621b845cad0f1c5c35f84f6ad0b17f42fd86e30dae1494b41c4230815455e5918b050b0e2cba35ed44d0202455a35dc79d0f6a030c00581288cc71af435d8662ad03093c1b255538d1e554ab3fc1e703a54eb69d6847eacfb4a44304567b859a4cd2b3cc0e5263159de274859f0ab159d634582350d5a488c23c50ff8496029a7accf5921fe122c878567382da1f043d4567188360ef42449618a32b4654af586e8acdf147c09d566d87ca58c41e184a6acd71a1c308566988de02f2b33c78b0f420302b32c62b0819598e04380cf01594cee99d87bcacc309cc33b565f877a5892b2ec4892c49596e0e181f4acb300e420d91a4acaf007c00b815b2cab10bc0415653884a020aaffc08d2bfd592e044803301be051c023877b0f0e592c3da87c11e0e04a4095816d02d656c405684e1254e492c94c47958f2a02b2b28c5cd037d593e211849b08115936214846f07c9592e06f85b3008e59268d296478fa206e2b20c0e92c815916afc947aac87145c29a54a9a95206e297cc42502be144c97c52858112036c942962aac83126c065428b82be14fa140c2810cd60a2ab1fd4af07f5455e8ab8128ac7b18a4106563b8c4e0832aa0d541037158e621683e8ac6f109c206554983d255240f6563582c210cc29d5633810e0302b18c3c108420f92b17c46f09b158b62158536ac57036c22d80acac53022405656278e0e168c3b35625882e0fdab11c14724e604aab10c2370105587e0af80e5037d587604380cf0185586e2128408ac3314141fb5617846245dab0ac949128a020ab09c2370689526e025949aac23005c00f8082ac1f005400e8082ac1b01dcb05c07b0a7d582608895eeac0f11d41f243dd80960ef41ee5605846e192a5ebc46f17ad52260a594888133026404d8676ac07145cafd5601885e055c28b8536aa7b1234061548d885a5232112c2252a7957fe24580c28f1b00d43c655fd877a18741fc40af810e116c05755fb82ae503aafcc4970ced57de2d193e2abeb168c90751298dfa0e4419191292381)))) (q (q (ReplayFast.packedGroup 6 0x1114a798f1716ea2f646518733066260b44684f178e4e05ec127951893cb5e543b68f771f725fe42b3872b3056234478b85e10b92135c7a289e513ce2f641c496fb06624b9401596cd20e53c5ebfc982b11a221642b3872b1e8a2f641c483311e2e5cc46514f4590b2159c0bd941d29f65c8cb9897d118ad3c5e8578c810b22452485c8c8b091212348548f452c6251a4852845b1e2d3ee67bb85670eda5e543468245056a5d2435a8fb90c625ea4340872d11a21ffc42c9781305e609c19887150d820b9c0ea8283050a0e040c694fb194560be1bd9826ae93159c2e496f10992134435486af09621db4ba497a913ca279c6458681086e5e743968cb711a60f6c420845cb05b2164b98577daefa234ac15c7330e6e2df2bfcc36b06fa2dd44b897f8a8cb1114a32582797b2267c4d197caaf5332044fc89fd2f953ee634582b52f521ad27bbc76d165e1db45a597951eee3ee43b684df1f2e0dc439888d130561ffc1b8871b15922a5c55892ad05860774c13582b8ae20dc439888d110a6137c26880bb24d211dac14c5f30d3a10ec43c57fb826e13b408c4fb98eda2cbc3b68b4b1f725e547bb876d15e60dc439884df11a21c6c55882c32ff6609e9f98b41304b2d1cc11c64129314fce2f993f2b0435e04c0fd7f709ed60463198ce29f735e543b68fb91eed5fee4299456aeaf235c3c188d110b20eccc088714ae4f137ca2bc3db09ed3e5e1b88f969f73137c1b88ac916963e5e1c694569eef3ddc3b68b2e9eef3ddc3b68ade9eef3e5cbca868b09a21db47bb97270e623ee4a0e572786f62ac27dcc8cb23f22344429857109be05942a4843524d211e27bbc571257a1ca426f97950d1613443b685b1067a5c8c73e97fb0e6241cc46591f92eae3ee47bb838b049e0da433b82bf249a5c9c53b86f713993dde39888d70f06234419e972309be1c6c1da83b31eee2b22babc165031a5d5abfdc36b2ff6092415a91fa9f2f1db4579876d1f2e2cbac0ec15524513e5ebca876d1f2e2b7cc0dc6810e5a232c8fc97a72e89487e07d808901ae487a7cbc76d2f2a606c3b6972315925e5439888d110b21db4bef8b4a9eef03745a58e7b10b25cc49fb96232a823e5c8d38f76b0375c8c1bd8c29178a2f9cc0ac6f70d026052c0cd6310c1d605e340832b0dee6056a84872cb0270cacb6083b3302318c415486b48e6b0dc438d838d05921c0c39a580f8cda1ba28b2c2c922c9603608d81a8b0171c6cc04c4dd2eed127eb6c849f2de11b1632f86c50699601e225855ca2cb13748b258058b0e4aeac01d0552091600601d803d03515ffe20f878a9fd31b442af4fe19fd20d647f057fd87b65a22bfdc37b06fa2d82bfcc9752da95fde31883cf0c1d12e620f84b8afeb1dd442557f3a47a1ccabf8c43710f145963819164afdf0c8c17457edaf025fae3189498afd30144029862eafcf19d414257dd8c625f72bf2c8d12fc72164bf0c32b2fbf1bdc38b54578dee515abeec3cf0c255f6ebe897d991a21cc2bebc7b70f8605aabeac32b2e615f4e1bd8730afa31bdc9e2574987025d22be7c6812f9b10e422f57a782ca507282ad7a720a95f2e1c096d4af93072c18d520d8b2a0e6490657c78d26184abe2c39728095f0e2b3817b29f55f0638393e2ae93159c0bd9748af7f030c93ad27503711e5604480d70f295ef61d283b11fd15eeea168128af7303ec090554181f6052caa057b7806a00e427e57b58af25d9abd9c57924015dde2f99776af6315e48d4477d8fd21df2bd7c2cf24a95eb622585930ab95eae128824d00614c369868608af5302ec9c094b508ee0a14221948caf4f0e9c7e757a58cfe1812bd1c38d27795e4e19586f705920e349538811102a459c404885910e6206c18197312f265d12bcac76f2f295e86342836d03ba0f6c956888d0c115e7e2f9869d10f15e7634696690b921354b7b83e503ce184abcdd4592e615e6627486e8af2f1a7444f57958eda2d32bc9d62307695e4601783e12e215e3e1688030af1b08f41b6826725824ab2b76c44b0b265bdc12696ec9a8f52646a3578b8a9219841a857898d821bcc1a78c2707165ca2bc3c36d25595e160b2855caf071c34105831a9e4743f422d8f22af031bd4389577f81be588abbec7f304d55dee12291faa5270dbc94994d0aeaf5d5c23f576faede20442a4865d24ed5de631896c0a36b035c8da57778dfe49dabbac5f30de65c52bb9c10902495dc608f82e8aedf1c84437887524ee4904bb6c65f06a95dae21583e4ae9b1104ba65769849a081c0e957678736446abb2c1f30c555d8e37a850aaec3110423f575f805a05f2baecadd06de2a52badc5f12a3d5d6633486b4a2f71a2c8bd5757886a1522a78d4f128dd4b962ea84d125c94fde37b93f6aeab0554b09575381da02f2ba8c68510f10f0e1e18452ae9f02ec0d8574d898612aaba5c3992d01095612a911906cd5d262ad855d0dce19d41b357478db21582a0dc39928355d1626f84390a915d0e40288b8ae831f54443573f87860faab9ec23306855cee1d9878311895ce60ee8b40acf70e54b3d5719ae225c641f2573787860f92b9ac56729f55cce5a5833115615cc637a8716ae5f18c40ea8610ae475c8c614832318e55cb602984050061187e30f8714ae57055c09d572984160a7a823d047074a0e9c7e656edadda1562b93ce7f1cf6) (ReplayFast.packedGroup 6 0x2a9ac34c38f1671619e7808f032dba0e24c2a90bc896f1a2c22a8485098a482415a838930aa3ab475890b1052212dc7a3884b01aa1e740624afb96722c942c58afab0cb329465993f50b163212c31c68306fa4dba9facca519624fd46595861885a55c2966d2cd1aa9616652a8a5114826164503585f885614fac2ec6d10a5d616e294852709d6102a1a5c3711a76355467c86f10ea210ec1a588dcaf2f17cc21d9796abcb110459c8b25166e616457d4a4fa5f64822502c68b008200ecc188a04947f14a429386df0dc613b427580532bc928165298a4f147e2814c2cc6f126ed615e0ce8eb0b0ab0dc41b78b9eb0a70e140bd914cb0a31c94902584d97a25e7461a584b8e423ddc19e84dd0dea5cc473a88bb2e1e22bc1618bbab09322ecb9856d9aece1684b6c575b8b421d7ab3bcc1f27ee3192984caa727ee2afa716cbd127ee30d24eec695309105dec2889dd2cee610429a844502ee1a2c392856b30964c243a393592d7a1b2c3688385195a2dbc9cb8bd1193607740c684dd08fe120426783e9005e07bc716975ab09715ac5278a51196205ec891922d22f559de0bb89dd0d166134c28967730961c7c26f8b370aea1d1c9ac96bd06d60e146568b6f193630d45e885f103ba1bd49dc585193ba05dc3458b370aea4d643a096bd0d96222c1c598509a57301c69596e5171561465538b312dca2a32c27c6310c5561363459691166e0e2c2ba8aa70e8e4d64b5e838516622a34b728ad4aeb71a2c8f088b319622f4461a85750dee1d1c9ac96bd06d632b4bad8b6eb09734ec65298498aea0e143a35845981e2e4cb728d38b08705ec89158418b3e483abd5c7090ec159de45a8ad4a7bf1c1c56a95ab27c62bec2bc92ba9e2f1b1445749dd8ed205dc59b49db8c821ad20bbc72502ee5eac2b584452cee61149ef88bb0efe11142b5868b1e2e61045b789dd13b64b1c8c48caca7bf111491b984302f64f7ac22d7ab02ee6112c23c859306961161b8856b088a59dcc228f770e622344bf288592e62314ac22c3710ad61114b3b868b0e4a5d9c2d09437306a22ec3bf92c7151a249c8c48b30b0872e2c8978b58b0730dac1bd8bd12d862d62bd5d83902ee610439888d110b260d438397ab27c62b52c20c36b06f65dec5ac583f97263294c1ec3812ef560e6c1c983b964a2afc7cbc4df1f2d60e61b897672f561cc20bbc73311a221640bb856b088a59dcc1a58378e120b34a978397246a1532c1acaa7225e2c62c19c53521395f063998ad52f5654ba0bbc733306605dc39988d110b23ddcb9898352f565f0458c58358e66232c8b3837d306905de46591f911a221640bb97670b4648dca0e94112cf60634c1b5237993644bc5e84177aece15e41cd87090d161c9456a82cd283a093c91a816502ee05ccb9093e5040a28fc8e99236b0671ccc4659167254e2afc39997672f5715e446591f911a221645538b2506624aecb98983289e3137439a44ef89de13c4af2d7ab0ced50de03a8041007601bcaf29436b06f1a2c2629760b06b2b5411e923b157d60ce57d85a31631518ea3197e0b0631314220847caef70ad4bbd434b89be4764b8a834b0a9560be21483ecb05b046c0b281aab04f32c461a97f9afca1cc2bddc32b071a5f84462878307695ea607c81452f755dbe39086f7071a0b24bb797a2a73b5e8c9ce97e0aec71a542ba9762af3b5d5cbf05717ae2e0c7a9a0d3411a655e561c2967aaf13057c0df56c384925b0abb1c3850e921b4cba45757a9b222e2ba4c3992669536637b94d8a4db22940b3816924d95c3e39082c90dee5164bf056ed8dea5164bc053eb8d2e2fc49f5558b88560fb2936c4df071a0b2437b97e1117622e442b9715100a5edc27c85f50bee0c0418180490eee051493655198dd61a3c30a54658736589a9a7c81124754b96259857d24d321ac8d45255808200fc30a50af96c60de45dd4f778662562a699c57d257534c631893fa99e7214c42c87190e2e18c435f92690c1d333e26f934e98af0cc41958bae93cb56549a3449f893e1db45a5449f9eee1db4bca89e5093e2e4426885630d16111423f80a908f24af4a798371016a315c46988d10fe62164345837116465e0431886b505522a5c11e868304d5315e3938733258e25d45d185f907c245ec1269551006213c49cb4b9189a2519224fd2e5093d236e0f39254893f3ddc2b390af29f65eb4bca89e506e21db438d88db3056234c46897e510b25cc45c88ccf19e6315c11e8683086e127cbcf8d3291b73ddc2b390af29f65eb4916979513ca0dc4393876d254a091415a96dd24f6113c69887370e5e4b1c6678cc30c9e3384b98979d118218c4320889711b6338a698cf770e4e159c857922d2dba113c12282b524f64a94a7d97ad0eda2344bf288592e62315c24f8d330de64d1438a8d310c625e729f6c4dd2ec542bebca89e51eee1db485792e58eda5cca857c17902ea05942b38371215e60ac46888cb2fca21648b39731164616448a491f52de219d456492e507165c844a289492e1d4b96453941f16c142be0bc817502ca159c1b883470e4e1a349528245056a49ecb7691cb2dba113caa887311196459c857838b073a507c102978905424b8cbab50af848a4fb4b90947b03960a12854c4d1214b1a2c7dcc563088a11fa7a2c85309ed27967bb876d2f2a159c7dc89e50d16)) (q (ReplayFast.packedGroup 6 0x555c2bc91a910e24a444208de123e54ec696693b098c321bc63093f71835517ea6d83ed08521ac29d8cf77067a1da483b836d154d4b363b488b2a15f05dc5744de18c6253aa5e1c87323512e6e51f87690d121d0a51fcb9b16720dac51f8f77178630d4bed8cb097873ddcc1d8c651a762f0c37b838d09be2e7678b88bb2fbd28fe1b58a3e973705dc2bb8b9b19661dc46aa837121752e6e0bb857717360cf47bb907306962f441bd8cb0973728fc25b834b04ae60e46584a3f82ee5d9c2bc8b2515d246a443988d50e6e2cda502c2332761206e57483db16610c46c2a945e82ef206c0bb9853140905de6f08aa706f205dc188881b147e42bc16092cd06d61a542ba87492aa61b2cc1f977b07224a0c5cd94bd173960fe1a3983ea15f60f485754bd8be2318a966cc2106da0de4659983d17413a2e841873d20fd37866f0881b070a0c4440d8f77067a15d48394de186223ddc74586f1259a0e44a5e9477058232946f09283195e1c2c16083910de2318c9e2865511be4702c32c3911cd6318aa5ecbd1181e0b2426f86c8a59b0c445dd947718693a2e1888177184232cc6338d3d05861bdc1c684df1e2e2e2e45d97e09037206c7458b8b06d612dc12486992b664b3452891d6a59b0dac1bd898d23ad2e2e9668e8b10360c4419e8f7702ee1dc4a95907730ea0e448418359272e13a45c552cd9d16206c188833d1eee05dc3b8952b297a34ba745c311259a5f647bb81770ee20cf47428e891d1634ec60f8f9789be5e72745d2cd096e3e5c37883111eee05dc3b8833d1d163a1c1bd8c0f26ee52445f657d997760dec63252cd86223e5c96693a587222afa966c3111eee0cf40bb877120ee206c1c08f970de23a2c743908306ae5f6496697db173d4b3640d83111eee0cf40bb877120ee420c1ab8e8b1d0e5a547cb86f106223ddc0bb9865259a5f449d2586586223ddcc378732afb3316463293772d2a310a7cbc311067a3ddc0bb87711d0a3a246108c671aaa34f437b82c106f6137c629d2772fb1206e188833d1eee05dc3b8952b18a6206c7cb552b8a0248b629a90949f2f05dc1888c211966319c6aa836d2ff1314e0bb8771062248b46298c3519662f44658986506f654aa629d87b28ee314c60f8f97181d61ee188817718ce35547cb8d3cb0f3162c95d587786fa2e4ac3ac311157d61ce2b48748b0e30df4bfc586fafa22342c36c69f238161ae93b9867a3b24f52c27c4c50d69318e26f832b0de21c74b8a96ab117607ccc2796c08d931c743644c538622318c62c481b98a6206c64d4c538de20e3c40d8c531a5a0b241b896e3a8ea5b8a40dc56b088a1bc4274939710361562a95c32b07225be41d982a92411318e1c786f1062231941b893772712310c2bc87311196449c8f4952b18c5612626e9848b0b30dc4bfc554d87de447a39dc2c306da1c8419886f509ba5cc445d87fd115e4ab42f885f31dda3a6c0ea8d511aa61cec32086109bc31bc491b954d1bc222e2c24d8491e2f1c848a18f16a45b4fd4a6286f1245a51dc60f8c0f2f3716249c453f58ee214d46978c211966137437a83310e420b0c776979aa45b55349fa44efa45a13bc2af574f8e1a18aa188ca052f2a0c42502ca052ac32b54677d477154d0c46188853502ee1dc46778b3923121ca41278eef2d2a55828fec17b283933be0bb83112e9e0b3459c81770ee22e2c67785790b122c940bd96b499df1bc43b885350ea2444446f88dd0b5221643bf817b2e624d0c1988b590e66307a5c5c6f1180e34b4198837b2df20ecc15491fd17164824c31869f19dd5d3e0bb8771062214d459c8eef1de25584a488389096e42daab0c5ad1dfe4442a62cc0728ee326a77fd5611631134ea6288ca862305dc387831109d211142b584d30de24e5c2ac881b062213a4222856b0ab215e40bb870f09a61bc49cb817b23121d4446e91431dfe5bbe1c3977a9dff05dc0bd918902ca2b54a3b8efe903715e40bd918902ca15ac222881b2dde4e04214957122fb1c9c8be5189b0d22b5240dc75111ba450c3bf881b0e664e7c658481b973e2dbc1b8880e89a74e5c0bd8cb330d21c9c9cb816502f632cc610833106da0b0ca0f88110ffe0ba408d91671036490446b868b14a605e40ba8a55239615ac1da81b3231235542698ba1070e5d3a269cc212dca354437584d30dd146265298a550ad61c9c39992c7174246246a857918cfe1822188ca3f2f2a0c4251fca05147e2b52af2d15f24b151de1c786f106620b0c1b693c525df20449774a3f871e1bc438e8b2509be2a9c161836d0d9328fc364927724824bbe46f94eea50747a4bba88dc9dff4e7c5ac4a3f8cbe51da502c1771671134e2ba8c2114a6295434a87230da61b9416782d10e92474c1c3867717420944b7280312f223542267d4d117410d2e1b8836d183d0c460bb95e5062205dc502868b0e1e0d2a25bc4b7183e0de45cf44b786f60df45ac434b859a1ca41ca941d240a48d4b454311896e11040bb8afb02ee11042d59859088e19b433a867115aa61a4502868b0ee21c3c77f90d3069642f41c480bb056a1adc14286b325c60a8418895f1040a4bba25bc17715aa61a4502868b0ee21c3c25b98590b56619c966986b151a02ec15a82450d6e0a1435984cf09a655dc11880832dba04d47348a3f13ca057c9418e8ab0d71ccc465916729a2) (q (ReplayFast.packedGroup 6 0xdac1d096f9076a0ecc06e9623151a1ccc62188d1228e611a621c73330c6234434f880917da50246214c679eee0c441b5817718ce61bcc154b9f86222e7c1d04fd78ee2443a69cd23d114d335e34f9862973f47f41c448a38d0a228a267c3a11a7205ec90083a11a7205ec18884cf19ae06742a78b9f0a6a3ddc19e839928361b6c372876130a21a94716d04720f9335e5cf85351eee0cf48484b9f87422a9e383859f27c5133e1888d39070a0e841b584cf16322a9c198973111761dfc66b8731173d34e618883a11a720cf47bb8e2d0a6a3f5c64d84dd1cf2427e73a984c9faf34e41d083111c5a14d473fd84b163138b61c487070b3e555a6a7c53f212135360378071037e600269cc311259a0e22695d1430d8a0cfa67bc5590322158266bc733166d303e1d084b78b3e5d9a188c3a1062212dc40dc56d19ae1b4c60744b7896e206a677c57927b12d8e274859f0ac1206e5b1881b0ee20cf47bb90769037206c29a8b63067a3ddc838481b86220e840bd94b916c605dc274859f0ac219a433a844f06ce1b4c19e8f772e325cfc40d906e99af15b45b786d1181d2dbe0bd856d06ce19d42af4b63acf60c4251fc17b228d133e1cb8a3e86232d8c5b784cf0e9639fc1888c3506560e4419e8cad873a41b2188cb6316de0c4426783a10ada1bc4aa98cad27622f425b1ccef099d2ba62b6914891471a7c21b874e86230c444519827099e0c44451817718f632c45b791d12616234c9488685255e32bca4c98230c6238b2451c4cf06221d2c3b8838f21420e7454684cf06221d2c3b888a302ee1bc41c7874b0ee22ba43429477157e2d8c1ed90a707da10ac85b4b639a9e618c957869f1a9a47dc67b4abfb046307c9578c1c899f133c66b8b631a7234ac55f8ad49a7334e45b78e7f86f22f4269cc36f06da2d62695cd2b186a0cac3b4833d20ed34ae1d08769249e610429a984b1a55336634487690d65335e26792cd16c732cc5d08c2102ee33741d097a12d6e3542267c311099e2d8cc138abf871a2afa668c5a10ecd2d8e26790af0622609c7bb8b63173e307c63294d12fa220425b1d30b2fca232c5dd8b63173b459ca684a418e0e3f5a51fc59f2235133e85784cf166e4c2c4688859148228fa5c9c9e520ed29061d097670b3e60d251fd8691965228e29a90b6899f42bc18883a114824c2c4659167147e228c1cd84cf1965228e18883a121421dc44519766947f28fc6104b3382a25c22520cd55147f5d9c1cd88a38b3e60ca1d0ce7f11460e848578a3f02ca5d1455f839110e6238c43784df0de21c748e08655261128fe4518b9316661a5c51f824907062e745209552973b42bc5c98a3f16660e0c5ce4a41831e5712451cb33172628fc1c182490d2e56cc5f883a10de21d2ca5c836706ca0b541c58cd1114634ec1248729056a481493d91ef15f5228e6688a3f17262ccc1c1824906ce52e40bb8a410da60e0c12486972b662fc442188a31a71334651f8b9316660e0c124836507160d9c36d82bf0da60e8473f869702ee334461e928319b2318c63085f119ad2cce5c98a3f070a39fc59284df07421c748578b3302ca5d144378f77067a2a3455383791cd64c22599c3a1164a39fc7bb833d147e093c1b38365057e1b6c1c59283157e2a345538b3306f2619273fcb93147e0e14b3d8a3e9a7b1a6c4504d3ba65e1d425c9cb37074205dc2bb874b0ee22e4c8578b25303628fa5c9c33d1eee42621d0ca3f07420e148578b931a7a28fc6aa930b11a2232c8fc974502ca308419897d1283a319a5c9c3a1147e0e141d08a3f07022e4a62cc3690db61d9a5c9d0af02ee15dc51f8b93067a3ddc73d8e7f18b2137c69d974523520594bd94d3b90de21ccb3b88d52615316669d981518b12e4e8578a3f1726427c5cf930b119647e4bd8952ea13f28fc1a397c1166d2e4e51f83471a765f045c950498d2e473c355861091470b5436d82490e520ad4902828723de3184a3d88a305410e8659c83a127be28fa607c6890e910e868578a3f02ee15dc84f8c0f2cf60cf47bb9073096e0e8415a9048a13f1dc46aa8c2106f642ea607c1770aee28fc607909f067a3ddc8398e7b096e5f6412486f727c24c2c59b53e189be1c7c46888cb24ee47e415f94172e89427e1cb96c3096e427a607cd3b181e0dec9f08331067a41ca9f0c3972d8661dc84f53df8ed2233a9d8d4cb0c6218cca4c8caea3a31d2c8c45135a3a246a2716d1f3195928feab08a3e9af3210c60d4ca58c824fea630c6412d66183a5cecd39108719f41ed86890e460ad49f58245086a525c14381d50152210c9f04a3f947e2ce25cdc67d2e824f825bcc2c9071a0cac37b8b9c947f28fc3b48b79194a1c7c26f8bd1066222cc19e8e852a5638b464d886f27bd2de65cd8a3f0ed21c8434488b3067a3ddc89a84df1af24d643a086cb2aae222c2bc838b16f237848d48e7b18c12de60bb8be119ae5b941c38b789af344d426f817711663ddc19e836b032206740d181a5070e35e47dd8fdd1ef23c5406b814b2b1e5e4c55f4d799eee0cf43908be1187a2de416186f7071a5dbc9538f171022201c9fb83031af237ec0a38794a26b1a244598f7706d6316460786f7071a0e1cc228b930dd64a9c40887ff10b24ab40ea91350c212e6e51f876902ee45bc5cd86cb2762329463d8cad1bc319f41ed84390d12) (ReplayFast.packedGroup 6 0x152aba8c5672ea15ece2bf929899d3160c2bf8d0d1a2a33a4bbc93faaf6313242c997ad030617a2bd0c1650ab55e4e2c2913caf1f0dac1c986f705925f8c977577b880e14babb7c69f0b161d52bb2c6f72dc54c5e2ad855d0da24c5abadc69f0b1a1d52ba8c5930bd15b8e16483932dc55d1e12282a0ae3f5c7c0b085e6ae8319a4359571f8bce5aa42f457098ae25c1626885e8a7af165c9eb56f5959a4fec56c56ed816a111c23f56c38d22474cb618030adc31c2c29456c387c211e2b5bd47526dd5ace26f84d2a82f505c3a056778e16190431455d5a3724e32a95c01f2a5548062d0844b2e8e5d6a269d2010c9e1954269872cab8b1c14bb255618ffe0b9aa1bc68b008200ecc189436aa5701a4092538b8d2a4e2aa75d1d909be152432e9714a98b10041e654bd8d965c7a9fac6870c824fd2a2dc53f0a5541f6222856920fa505e3688558a46f0e4c16485590abe15e40b292370ea15026365888aa7ef08f48d953f5b03218b29efc1572d5d4f5646888cb24ee47e49ea53c3a61646e48e453b1a8f65a7c23f4cef8d0e33ba9d2c43109b14dd622596dca61315e4b5a52ada48e478c46f865524ed4976390823d24a310dcba85237a28a0d52900c71b115e49dc46e88d11869478e38f874d11be61ac46e51d189ba5bb28e7d2a325ad453e3868628a15f1374c10509f85860baa83ec69530e53bfe161823d03ba0d4cac282ea9d171c344c64d7989ba214c42c8d7909f539fe3b488b49af35fdcbc04d55a4ee21bc2a14d5189f249442a14d398cea0a8a697d1f30c621aca67cd167110d33be32086b299670ddc69c932a9963478c46f4cafa29206148a34cad8ad654a264dc6870c1d31ee16186c898cf1a341424c65840a0c5a61ad45b0e593086b7896f50ab1307e893916729dd0d4632d835082f305e42288560983b0814b904c0fa2860d4a603c68d050d2fb631993f88c471a6c3114bd18b122c625ddc2c328ea5b84a604a8da6064aea529c5292b3614ba4c6c6f509ba219442c850926ea5e0240dd16b29a1155e1bb932a87430b0c9e194c0869746ac9f2431181ca032a0bbc34b06220e840bb8383103505de5298f770aae1dc419e8e8706960c441d0817702f60e0439d90772fb21bdc124836507160b54a5c87270d1a56cc4c6837b14a22a34902498d931a2f8460f8c2122321a046774a5386220d2c1d082cd0e7705ec9a1455786220d2c12483a102f60e041cc836486970c441d087270696155c64d873b19621a5c5f88a53196648dc45c912723923214122921094a7155c39d8bbb19611cee0bb855718f60d2c985934d246d155e1a585350aae1cec529984b1a5d1cee2ab834b0a6a0c445e8869717da51dc39d8d2e97db0c445f886970742308460386f109ba1c9c122921117da16348e488df10ca14241f783f5223e30725e8c55719f20d2c29a831107421c9c9fa87710de20e3ca3b8c1f1dde1a34340824524223bfc9ec4557869614d42ab8e7e97770c441d08abf8ada5af22abc311074204363848727048a5d9c1cd85a124ae1a3495282b5009a51ec14f8285040208148a796dd25ee113c2a7855725ba4b8c01880e52cd204340d4434b86222eec5f8869706962afc61a8c0f19660e4437b83a10e4e09149088c850d3e470446f834b17a22afc61a8c438dee30f619893c4981f0e84383859f2aae2eee1a58bd1157e32c41bd9826957f1c3c1a58bd1066205dc63d83a109d20c4425b8abf261632c4696834b07420c440bb8c7b096e2f441988abf26160e1c6584abf99661bc446888cb10b2449c38a8631293232bc8c491e886970d2c67c831107422eec55f836b06da15b4aa98d78957f0c445dd8abf0696310c7bb833d070e32b25ddc34b157e310c7bb833d0ee22cde1ce908286970e842cf87072aae2afc1a58c3d02ee0e84188833d1eee1c1c1a5859f181e2eec6328c67166d303e15a868d048a1c9c736828705064844a3d82a122e6072c8ce8c61292618a4b3484232ac92eee0bb8be1183e605c5dd4abf874213a4188870f157e0dac696834a957f303c8c4870f074213a455f8311070e35426a9c2cf2f1d35461d083111a5b2fc434b8727048a484415a93eb24f60a0c1438d2d233a51ec1504d2d97e21a5c39386eb03ce1ba41688a8c957f303c3b88cf906221a3415a86b30c622afc19894771aaa4c2c67dc8d110b21c6255fcc1f18424c2c34088d3157e4a448f98c1a99f305dc66e947717c1336e3498245056a1adc35982870c8e5592633c2c3066213a467b86750cd24c2c34088d111ae4d9c3ff878302ca4ab41d9817103aa0aa492e4c6587162902621c38f2ba930f60bb8c3d2ff2336a407c38f101d2e861229704973f536c1f684290d692a3633a844f08a256cc0184a559cf239d43ea47918dd61842267c6890ed21d02188c311151a0e142678791067a3ddc1ce91891d15294e38e8f77067a14d4a6284dd3096427a3c8c79106222a341c295608f230c4454683a10ada0e14267836b0e4e05dc6598ba114aa33745298c210e4208f4342833105865e846a8868f3046354c2f986f3278a20441a9816509de10d422587910d3a33ea546c4cf06220e843b88b9f07120cf47bb817b2a562a346328d551a5a0e4437b97d1228e237cc368cf8951b133c5cf833d0ee23ddc1d08311071205ec7dd952b18ce4e943788f770622))))) (q (q (q (ReplayFast.packedGroup 6 0x5c3c37b85b12fc222ec8ec907d190227e44fe97f319aa5c54bba8d330be239d46718cc3304e338283ed7e111861e0445d82c106561bdc2ba85b10d2a42448398e7b0a6a0de4b8a982b229a41f422291490af2144c9d885b5211248dc7a0582badde2e62c13cca50a696086b878bd917ce267c4d197f30d2a15d4bfc8c1902ee137cbf0946311760f3c8ec8d3317ee607e22084c508f15fe624f91c6a6a31c7c98984e126a15fce463856d30855eee00987c702d55e868a0837f03ba5586ab088d0af2f0b549ed578f898a4852bc2c4e10b0e4962bbdd6ff25164e32440c8810b695db631891beaecb161c94d4d418d1635029f8c37127e15d6ebf992a6ae8710e443c570f8c0e5c260bc8b14ade746fc112862aa7e3450c3bf93f124752fb633f8bec96df0e145b756eb8e3e5e5ab73c72924095b6625b96d8a4231c9c908517b8e4e45eab5dc4c92dd5276e34389daad131becbad5437a57a50da311c6f90c4559d63459830a7f30b3cb7953d58cfe4fe259bc7692dcd1dae3b593d4918f15b41c2817b06ce1b4c59b88c6a55319fc9fc81dd255150ae34586b2910b19fc31993f9110a4d129eac56527aa1d0436594dea7ab165433493bda9be1b642ac539d885e13629b2c6972d754d8e26f93d50e5e193c328926da4ee21bc895526b8e0a18a291bc48b16094636268847f08ee110cb1c951c9a83134435b4d2f8d161ac4b3a86b69a5313142534d2789a215c4b8485e303765fe268ac4d10ae25c242f197f71dad3436193833d212933fe32794c099eb1dac665c57326b1318e8ec88a48a1b012c023850c982f214c42c90ae96f32de49c64c0b8d1e49525afc3db16bd2e06469884116bd1e163c2834c90c318cc430933096f318cca854b5f89665a2259bc6690e91201643783558d1e1bac429885906a916663b6970686ab607c389417982f22de429a817718c60dc41b6859906560bb419e8c0b1cea33d2181c1451a0505e6195838d05921bdc5bc81772fc222e4402830103e60c0c09388bb2286318c1b7837106da166459b8b810e0e167c274852f0a52109429f807100ee2d7c2cf870709d214bc029817906aa091415a8b8b81960a825c0cb7902ee318c1b88b810b322cb25bccb8b16f20b2437b832b071a612459b8607093e5c1c2cc97e50e6234a42ca8cfe9717181c24f8b371716305ca6f86d90b2a5c1c2cc838d06560b242b3855b02ca3434b9884dd199534361b8836d1815305e1b8836d0b32305a5c5c371166e181c24f97070b320cac16484df16425cc445d970f2eea3a147768b4502c24d8c29d4599966e343463181770b3216542b28b8a8b333434631817716f20b2437b832b071a612459b87690d1215cc9ac87412d7a1b2caab8599180a2e24b728d269a1b2cdc3b4868906560bb41b5836d0e861b2caab833d1a1a05dc5c090950a6a167c5524d0d966e1a243b4836b171d0d56346844b09d216748a3817902ca05d41aa91cb04724632681c0f928552cde59b817718c60db43038ab099ff159c5c54b378c0e127c1c6832b068e0bb419e8b3697170e3437b82c91716450c78b93bd09b65e8267ac4dd2e1d2de626f8b7899d30dc49b28730999722ecb8791432ed9318e5c082c90dee0e3419597e11172201418188bb22866124bdd939d069a051c120948097035f8445d91d906561bdc164971529d6197493648b1867a4262303d78f0c0e2e9c4588b810c0e5f8c923857907261bdc8e0865523d25e3c3a582c902ee48dc2c18c63065651dcbf0970f117622e426d9143100a4a9c1818301024e07cc5948ce927164fd46788b8924d6210c6654cf18e165dea674c6cb0c5e101c6024c63afc622c40bb923717020e4c37b91c10d3e51dc5f548b18c0e5e3c4588ba78d121dbc5c7c5730e8d22c64588b8107261bdcbf191c10d3e47a492382c906562e9c68c8d130b12343c385840727f618bc31881f3171e5b025d3c6f70afe160c68a8d0d0e16101c31781f319d22e3eba183009703181cbf192470af20e4c37b91c10caa196c16497e111765c3c8a184db06aa05942b6855a91635f8c1c986f723821a7c57a4607aeca22c4c1083930dee5f8c8e0869f0caa47a492382c90e420cac6318607165a137c2c486c92d560dbc5c781f323ca2e9a303c2c907265f8c92391e90dee470432a869f304222c46318b8109921934bc78b450d1a1bdc12282b5050659a44ed81d50c625b0446088bb25225c543038d4098c733d46788d030e16318a5c0d7e3248e4b54458d7651162159cc1097e3248e15e41c986f723821a7c32a865b2f1e1d2c16487712fc2230445d970f2522450c26d8355254e05942b08669089611146608b81056a336c6978cfe916351dcbf192470af20e4c37b91c10d3e196c458844b17e922c6bc288b0b0435d94589581b856a59a2c0cc6890ede1d1abf1d7e311bd605e1b682e6aecb0dc4bb257f1856a1ad2aacc68d2ab1494634f9250986b22ec45c877f224e30d29ecc57f27b10c16024804706094ab634097f0a46f1bdc45e44ff85ca13fa45ec2c90e4215fc26f92ac91630e4c164872106aa22f491b88110caa22c2c0ac58522c14fae39193eab00306ec2b3844b0b26132465784a70a46178abfcc53b2fef10cca8e532fa65e1d52af2d76f0b165792ba8c4c92ea11d162b28744afb30cac84157d1848a0ad414f57c18cb2) (ReplayFast.packedGroup 6 0x180c76159038cda17e433285fd0852640623f83eaabb3043caec58ff8a32129ac7ecd1b166963ee21898bab1f330a46128633184d63de33586b29a3705dc68d525f885e497ac7ac177166959b67fb91050b664452a91c02f0412102a50dc17714355186216966ca3af1bc42bf93792a4545566a99154a20f1384a3050f98d961b44c6f50f58b9e475a7aed1031eba122c87a4f579eae123c8764f61a20e43e42458f60aa5313a4a9458f38e0e13a4c6f58f1889612bac77d23315b163b603698eca44f014c0268441244d63b6034853ca3bf1bcc8ef52558d3e4952c75c7052fd163a6034806d0a75639e33484950d616396212842f094d428e85190e2ac2f00fcb0b58e3805a1022950c6fd07224a82c70c6f310c1637e02780530a5d63762b198db898611da991d3230185636638782cf0dd1635e0bd98d58ace5eb2bdfc0872f7d634e1d783a92141634617c81f8a79b041c9e6565380a6594ac67cb2b0afe2d2ac66c6970e91632e0bd9136b1930e3ca6856ab85820c8cb5548a18d3608f434288a0a86b1a5c1c18249286a1d22c63d3f90c1618aac06c0a930191e463208790b01f1c9cc078560b18b137437d86c8b1871be43aa45558db215543af58c189be49dac5fc8d906a5198e331976eb17b0e1c9f758bb8bf617e432558b9a6164a2ca11480d847a0ddc1c7880ca9df0b0ca7758b790e6238c43a924130e954962159524adaf18bc31583c72dad62d611b8340b16708c40f5425385a6094c1b458b1888660c2be0d12723f213842c497c1256562be04b8030af331c9cbcc56b98d8e1afc1b896b7871e51d6a3a96b72d721cbac56cab702f22b32c53d8a715a1428e39e90a2b1571a1c60b58a982f22b1a694c4411a514d069a097e0b14f05e455d58a595a605e455e40098012077a8ddc6332a351a6634c91bab147109c20558a18a6616ba9f7c68d27dd2de63798b78b13f47cc94888c10e261afc988589d8cf651549c65897b12e11e2c4dc68b09a26266222856308f1625e0d2847cb12b5e0c325588fb11e47cac49c67508f14ab6bf2938c8c77127c58a425b8dea45a2121c56723e9071610493ca81172104948867b0be20f6c21b92ad23e6508c23081c504b618ec04581df0fba090ac48c633115160fea0e983f15d94dae1ed930b26d64c92ad2c3912b4a5b02c47d28b2615335e1c88cd6b11b32443038c4cb117476c57a5889818e12b2c43cb090b122c1ac42c26d01b2099ac41c21b2dfd4de68fc9378a2bf34cc8af97f8b103485c18d587f84165f42c3dc6f130f531163038c44abab575491944018802129aa66c6d10d965332b5dc44b2d7561ee1b892c71196449cc3d5563aac607eac3ec6f130f70e3c3a8587787222222c3ac38f28a561ce22084d10d16129c2b88421299d096e330825ab0df44ac4399402b0db10d427954538ea61d4432d9452b0d718bc32553df91a2214cb934cf199e24f7c9fd5869999e31fac32d32d2575618e3b694dea6531344994585580f6614e03f81beb09b0f3c99244fd89be0f6c27e542d81f20514a1651978da21b2c8cb8524ae070e3cb8148bd8dfa22f2bcdc6fb2f350d2e1a5872cb09747cc945872eb093137c33d9512b08f137c2be9512b08b1bf4b71584388961582c1fc16523575d148d5930ab077012c0248622b0734d349855835a56e1ea2c19c57101761a648c658318d165b9ac15c683151d4a062c99280b04f0e3cc10c371238260068dc8730afb30e44bec57f98d3e162c3a653e188764f82ba8d8012ea1096e12d8460afe746a4a709422afb715ac8a457978ace4522bbac42508195cbe22585a10ab14c0e34086bf26064a62b88d1c328061d4443986bf2f655b560879621813a05f2a7ac4d108ed52ae2189620a8c70cc438a53e18d3e4d7a9d8c4b30b0216d221ec43d087e5eea9c7c58926094956378874ca3af1a243a0514d849a484289ec2c1115d41f637e94f49f2f151c1c5938e9d131ad435c86890ee1352e3dc87e72955342e3ff885928de5cbcb684d0589fe300a65cc3a92105322e26f84f689ff322c27f970f070a2b7a645c4ff06d60cacbed8b4c89ff0bb419e832b2e1e13fc6518cb902ee3a2483b8e852fc2322c84a979d11860dec29a84db09be1e0465e8a7914f6352c9d1817b19ce451c12a8d0b0af244f265cc4ff19460bb419e832b2e1e3a2483b8e8519160dec1bc8cbd14f229ec5d697cb1f2e352a651c49f0ee1322e27f8c2b1346267cb878bd905da0cf419586f7191605dc24f96d520ee3a1460c837d16c24264124857117ce4f849854c8b89fe30acb878bd90e52268c4cf82ed067a0cac2d897e10ee222ec83b8e8723b21dfc1be930b16c22f9c12491d72d2a30646998bf689ff2ac48a682ed067a41f40bb97e111764764460929105820cacb8784ff2aa615b46828cab25ca5dd49898c8b197232946514d0585da0cf48a6817720fa1bdc19582c12fc222ec460929109fe1a2437592550bf21c8c9d884df25ca5dd4a75946302ca0f3ca5c931f2e221904124934314de5e5c68253b1aaa615b459744ff90ae11545a083db09fe41bcac5907089ff0f6c27f9422a29b0bb419e832b093e453291bc37920ed45362b99098a0fb0bb419e970f0dee608483e8177093e5fe48b78c8113f227f467096d50ae64d942f88cd516fa1c7c26f908986f2547a83ec2c10656)) (q (ReplayFast.packedGroup 6 0x54433286cf0e8215d42f74ce3886621822f7c1510cca1b3c3a0856d0bfa17e41f5866502a21b3c3a18bf10bf60e1476485ef1a3e348c6908b871ab2300a2f7c5fb0bde0f6c6728b7d19c62f9c6acc6f3299517be2f785f90bf635646ad8d43196e3094379871f09be538aac9c76f0cca1b3ca2795930d6d513e33286b30d6e556c670c23731f5218611a98ba8c330544aeb8ce124c21dbc357944f302251e433685f90cca17ec77395432d8a3b3c23c8b1516962d045a38af30c322182c08d22902c23b9aa27cbf12d1e19bc37285f90bf6063c0d281a106ce63e46d989e51d3a642c1bc944ea4c319943678743034a1d02670c15117e2575cb4786650d9e338435787430e8206440d1981124520554034807124c16046318991299c305442fc85fd19c20fac29cc66d0cca14e2670c66d0bf219942fd847d30966044670584b82a218c433286b117e2575cb4785f90bf64fa4bca984b0e7a58dcc85944f0c06098c6c1590b97460dbc65b584b9b1a3b6c22d8ec2ad1f17e42ff990aabaf18c40a886650d665a14b47984b0bf6575c0a8584b8e7a17ec5f8944f0bf217f42ba981125620fac1ed8e591b060984749568f8cca054431886b50d665a14b4785fb2baf2fc4a2785f90bfe63e40f795d6ad1f17e42fd85fd0e7a11c4c08819b25620fac1ed8e591c0a5a361d78e92ad0b17e45a053e99c5235cc22d8e24a46b37e412e8e008baf3c1c9f441518bae5a1491a81511e095a2e3558eeead0b645c3b8556b86da32f2962c37b06e22f62530c279031a4b122ebd23514c20dac0a885d7064255ac7824a6194c200ec0a88ea906f659561b8837d0cda1b943328bd913465a345b0556b8bf217ec651956aa46b56242eb4a6194c248d2b1bcd7f1d26116c74c556b9a3e3484691956b258d498636b86e30dca1b7436792f3052a0a5c18f52358bae054433786652abe562491a8285245205847755235871249845a78ea894c31b5c3728395283a48d4530968b254a25c2530c6d70dca0e5491a941d0bae17e4a08968b2abe267c53095d783ba38baab5d34d268927e64ba89712d15175e2eb89f92ab6328c58a54378de65a3a962d41d071127e62eb815113f24b1470986ab1c294b1696283ad1d061aac7434b8b886662ea4fcc2b507120dacaeb81510cda17e4a0e94112d1650dc53c8a6113f219ecc258a2c8baf175c15a8b8b0712060ca0e4b8b8bae2e2c15a82932ad6054433794ed24c22d3c962cea90d563ab2930c5f9175a59546154b8baad61b942eb86d7062e0544aeb947902a60adc5c580f1056a59ec962808324c2559e5a78bad06de32f2930cea908663a725c5c199072a64ba2ebc66d0dc619945c586b7325249842ee85d70b964ad42ac968532314b1653c899f258a4ae2930c6d70cde1b9418d8153037e03941504b8b8cca55ac337992b0506575c36b866d0dca1dc493085e10b9a64d418d9937317601cc03c8b8b2ace643c8e598a3019212aa5c5c66d0cde17ec2fe96372a2e129c0128b8ab26f17642f0866d0cca01ec213842d321e11e4a8b8b33004a043c05e81aeb26b1dc42e6866d0dc617642ac85e124c21994ab5866f32560a0c2fc9217321e129cb3d91571d4a2d3cc8b592baad619bc3728665325606640c1828532670da41c4593180f201f40df592b8cde19940cc8285072a0e22c94c5f90cca17ec35b86b3086208ac3255655997a64a4c95556b82a251ccabb86650d661dc4ab58e1324c3199435985e10d6935762fd85fd0a32103252fce190c0639020a8c63114be0544531c66514c529b6b45836894bf05442fc8a5f326a3bba52fc5f902a218c452f947902ae0adc53682b924c129b62fc8665085e64d435841519daa0adc2fd99370c62297c5368ed51aba575ca3c99310cca64cc35899131dde03d40a89654b26317ec536866d0dca17e433285ff321a08b40f5993106e25a3456c59318bf664c475659378c662d2a536ca6d0c6629d2c08d81119c93b56318866532661aca52fc6310cca17ec52f86b332623b52abec37f253d513e5d5863317513b56318866514be298e35985f93269297e6ae993714be18c433286b11daa298c7564ed5b21a38d43018ec91bbf10a4ab84a638bf217ec1bd98f894bf18c433299370d6208cc1548d5d05da17e42fd8a5f14c635646ad86350c6e55f476a861d1c9a0c3414a8ddf2ab236bc5d1873311ae1e0c1be8321289e370c07c814502521eec8d280d1077155f62fc8a6514c203d411986d70dca1b742fd86cf0846498492d957d25e964de2fc9933326b328c68f59338bf664c665192b19a4218cc6914d65a5624b1a6b1d68b06cd35762fc85fb1aba358c3198d64a8f31b5c3728319052651e2ac0d5811be94d4637f9350b25b19bc332992cb25f19bc3328389325b0ad4142592b86e63882c94cd5d03ba2eb2c93c2e31c5564967658ebd08b63612c91c2c306ea0b9ac90c6650d9e06640cd8748b23f066c23c591d9c6a399412f8d92b23738d474382e31b8564668ab8f00b22f127c69258a38bf617f4c515915aad6384ac89c5f90bf63c1471a8e871b860b8cc7c59118dae1b9414b8295062d39467288e011bfa0eac6fc590f8dae1b8c2e685df0a4964362fc85ff04ea642e11681eab2133ab474383ad1c291e1611e82c307620e9c3c292d6b20f0b0c11e81dd25ae4b0417359059c5e) (q (ReplayFast.packedGroup 6 0x52cac65581a67a055433782a9054204fc09c8025242639041098049006a17e42fd95c11c0a052c3c384132b0157060aa933d0cde0aa41508139004a032c09f81bf1d82165c33685dd31fd484e36b80cd01c203740658ebf1c0a127424d81bf0bba484aad4d6052b4d564e0aa973d267b39043f282ed267a0c2cac98ec7042e07d40e1959faabe3892ac9cec90cde1aac14f4cb78426085c72c8cb71d8d560676a96051d8d4cf617687b7267955f628085fb0bfa141476097751d7955a618682ed267b57246ea529f8092085c3c347d98092011c720830d1ba90ce676483390286053c7028ec10bbe491219cc7d906724a7c10a80490bf217fc95c968f2876095c6c180330f0e1dec78387e303ea003405552b980923894ad481c326790ce619c82ed05f24f346ea529f9d921aac35795a6867351cc19c82f91baa36ec71281c3029a567c10a80490fb23b2494f877b0fc607dc3558ec70c3a3af495c84251d814ae66ae8ec0a53f3b543558ec69dab104cb2a84191017357475e43399b760534acf821503e6012471281c305c607d43f287e30fb6202caeb83390fb232dc3bd86391d8d32de3558ec894c7104c43095a68fb3085494f8e2503863b5472c95690fb238143f18a6303ea375417981531d66491476082970bba368406a8ebe8fb31f646d080d51b823afa3ecd5691c0a1f6465b880b253e389402c8215052e3acc179839f06723a4c17181951b7532de94f8e25066232dca1e8dd504ae0ab472c92b91c0a55a61d380d12b823aca95cc0cd02a64ae46d080d51d7e4d5e0df85dd1d814ae60a992452572360c06d8ebf0bba4bae2f08eeea5733874a3484c328f54a7ea398e591dab037406c83ab1c0a360c719c1991d2532de1958331042a38940e1943d03ea095c15687e91cb21ef465b8e051b823afc06d8d831c3a03546d04e1d8cda1994c8f94689b831abc7644cb7875a035c74995c91b06067c6dd4c7582960482635d68f04ae02aa61dd53f1aca39c453cc3b11cb1298e10a82f903e927e606880dd1b3525c6aed95df1cd905464fc815112e232f46b28a6292e325c41c5866f054e314453c95810dca30ec4a28ab106d20c8caec8dcf05fa38e2628c66f24c530ee1c68ade93f32ac42ff8bf10bf207bc61d8c510cde1b944b8838b06d229e4ac09685313e27e2628ca792b0217e465b989f16e930ee4b8838d14f329e461d877102a2127c6284a7982a229e42fc8c6b056a2d94b4792b91c6930ee53c958118761aac74386650d9e1d043a18971074e067470a4c3b987629e45f8968f02a22d942fc8e3318d530ee0a885fb18de17e46e08c6a94f305442fd8c6f0bf231ac4b8958114f2370474183a51cc129e64b8838b02a219bc65e829e92e356040a88e1d18761aac337866502a217e453c8c6b1daa31d461d863112e20dac96388d325225bfc0ea929f050a56040cc81a52ad14a7e0a885f914f231ac76a8c75187618c44b8836b258e234c9488b6527aa2f1276acc3b17e229e40a88b650c6217ec63785f918d631cc37994cb178925c661d815114f227342fc8c6b0bfe3b5463a8bf116ca62cc5e28971253d3b5631881510bf231acbbd81d50d563b5261dc1510bf629e463785f918d630ec6e0c63318e530ee0a88a790bf231ac61d8c7517e22d946e08e339c664ae60ee8bc49b832fc46b1c5f90bfe07ba61dc15114f217e46358c3b06d64b1c46992912dfe07546b181512b0237045e24c3b82a229e44e589cd1d520dc430c8c3a9dab05442fc8c6b0cde19941418b652afa2f1253cca7902a2560470ed7231d0d35962fd85ff044e083253cced5093e387415492b914f20dac2fc8c031a4a359468f4ed5a5721dc26b2c3231ac938765588e1d2572298eac081512e463a0c76a8a629c3b4bacabb8a792b0217e41c083231c3a5ce454b4109807a17fc2fe809d021200c2975c3232b0205441ce8e6ea573560495c8e6f14f205449ab4d059a0a30a295cc1512e4532f62fd85ff0456083253cca79197a3a3a6e9c1a125d532f6ac08e6d197a374cac992b90c31564eac08e6d197a267c30c4dd382a20e7265ec04f00a2374a53cd5810bf225c400f80692556268c0928db292e329e45f88971133e2d841b7861917b125c61bc836d12e218645ba4a79ab2629e4615836d0c3232f2ac9c37b2b25627e19181dd1c39374e6e982f91c79612e775841f1db10f9e2fc85fd07cd604603f9570acab107476055d79c4a579c720553f8bf617fca9f4e279d7a180c7135593933e5952ac0c15106794fa62ed853e9ac7068c77a4d219e0a3b243018e3499f3560470946198cde1b946b145efa7aa33e4a68415182a2199436785ef0c321d0c3a08ba3833a513a30cc1510bde564c30c8ba31a42356621996af00fa62ea690c5fd0c3217bc5d185f90d5258e40a88bf10bfe62cc33786e51dce1cf42ba8d2103163a741b3990b27d2575c0d08d58abaf2e1c1b78c96a7d32df41b78c809ab30f6cc4f93e91cb209745d54d218bf256246d98c251852300cc4f8be69747199435a81512b263bac217853f02c2057cc8a45ef8c3205445f8866d0bf21994367968f0bde1dbc35586af1ab22eac5d18b87313e34845be4d599c6617e46ac8d5b03ba30a26acc5f91ab230941988eeb13ca3a0a6acc1dd0cda19943678c03313e2f9c690ceeb27165b14c4b45ef8c32) (ReplayFast.packedGroup 6 0x62c6dd4007800e031c738821f04363964a398e24800f1f6475f80c71ce205340038dd501f2077c6c1833902421ebc00887df01c255a472c8e4128f2359219cc0c71ce217e42ff82e305c23894749827d03dd077e0038dd501f2011c3ec8ebf018e39c40a680350bf217fc06d801102420b8c71294732aee07bc72c95a7196d004607c80471d7e031c738814d006a17ec2fe87a90f5e1ed48d284132b4e105c75e840d0a0204b417682f9197a3902003c7d91d7e031c738814d006a013c53c880b0f5e0ce40038da1008a1e1c3ed8dc11c4a0b8c13781211bd603dc00881df1c66360c1318c6a9c6717fc2fe803b315d37063ec8ebf067229e40038da1018e51cc72c80451ce2053401a85f90bfe07bc65bc2572885001e3ec8ebf0672202c3d78a79009e031c738814d006a17e42ff8dc11cb2001c712803f2bb237ac07d812105c24674abb81ef1d263904763825704fa4a7c6c18f07196d001e40587af1b8239643ec8ebf067229e402780c71ce2053401a82e304de04846f58007002257643c3803b0fb6360c12f81de9b83013c0638e71029a51cc71282e304de04846f580f72bb201c4c8881388673031c73880e101aa39646d083391b81202e3ec8ebf0fbe202c07080d52ad239646d08dc1852a3902405c7d91d7e29e40638e71029a00d433291a5009601240228ebd1c8236844058427052a1ad2405c0350fb23afc53c80c71ce205348d2804b101529e620984171017202c76047d9818e39c46e08e0514f2370470280c71ce238cc3ec8da09c670e9c502c2971d651f666e08e05140a37ac07d80c71ce205343ec81210f521e7470ec0d12bc137060638e7101e6370419c8e411aca51e40a993569b8338747128a051bd603ec0638e71029a1f6409087af0f3239646e08d8304be32da6e0ce59018e39c40cc8dc09c3b28146f580fb018e39c40a687d902421ebc3cc85f90bfe51cc0f78e5904ae32dc6c1827d1b830eac7494cb78112036405547d9940a37ac0638e710fb2053408d80350dae1b8c37286dd0bf217ec2ff85fd0d9e0b8c1708e251d2600fca3981ed2aee4aac0f7919d04fa39640408ec704ae39046c180d9009256bc3cb878b29363b5475e958325e5281650292b91c0928160638e71074e0ec47598e5905260ce472047d98446087c71940c78fb2281470280c71d8639640c8968c98d756347494a61850a0e22502d2b9018d1f666e08a04818f298470280c71e0e37ac3ec8d8318d639640ae8a051d8217749224c6b81b23874ad74a619bd61f646c18a05018e3c1cad88e1d1b8239623eccdeb0fb22814635955f1c4a32dc5308219043a38ce72c86ad1d8d32de50285fb0bfa104c02e8ce11d8e3b5420c95a91d7a1eec20587a3090a126ca268da08fb301243ec953f1c8131ae6358e59196e38cc07d80c70f560484172959e996f057450280ef0076031c3ed81451d823754217918124e239041178e2503323a4c12e95bc98d7281401d80fb018e1eac1198c6b024205147608dd5085e49c2635c5ff0bf250ec71282e51c6529865028deb01f6031c3d58e0502960484aaf8e2505ca3a4c6358e590d5e0cf49308a6098d738140a58deb006a03743c587a128e200d4702814b01ba1e2c3e7803b140a046c37186e50bfe17f40268095006204640aa81b90b6256fc7604a05818e1f6c01a8a051c820124ab48c6b1cb2084c99e8e05029632dc3c587a128860ebc12b8e1d1d26360c3368665312e0634a348deb28e357846d0533d98d6396406387db140a3904ab48f07267a360c0cd8ec2a67b3874ad78deb257306147614e1d8bf217fc12b825f28e23892635c0c70fb6281472095691e0e38746d092b91b06021c6358e050156095cb47933d1c4931ae70e8da12572360c04380c70fb628147209569009232dc75f8f07006a052c6358e252cc608443c587cf0f42030c25981b8a57338746d080c70fb628147209569009232dc01a85f90bfe50ec7128211257206346f5808d033238140a59666a57317fc2fc943b1c4a38741198a051c82031c3ed87ab0cde3a4c17295bd04ae4ae404b8deb01f604840a28dd5113a0a9a95cc66d0cca5d4c23c818f033637ac7028c7581f631d213cc66d0cca09e40d2847928d138765028e41018e1f6cab4955f196e3874702814b257156360c88ec2a573389410882971d664ae417682fd1baa0554b9e4e1d818e1f6c5028e411c4a38746c1933da67a3a4c13195bca67b06747614e1d8332387499e8e92aad33afc2fc85ff01c2035406d80df1cb236846c18e05033250ec70e8e931c4a4cf612b95bc940b32dc75f8a0501c2035472c82951b4132de209958c940b2814a9f830d1baa05143ec82ed006a46943dd95c8940b17e42ff8a050f761e8c65b8e59052a3684b1980c51b061214245943b1d7a3894c51821d1d8d32de2fc8219233a3892063c7b7018e2816ab4953e818f1edc01a8e4100924cf40638dd5028a32dcad487872b82281475f55c1ab8210bc7604a0581c2037c72c8a051c09570676080c71baa1edc0b088ab0a0255f476285c30a6d56a66ea85fb0bfa104cac68ce11d8e106475e840d2b271404455558d8bf217ecad440c7818e564c72c55818f3e484e0679632818f055499e8e41009200d433785fb0bfa0aa410982a1027e04e401292132b0201ec06380e501d2102c7028ebf1d7a)))) (q (q (ReplayFast.packedGroup 6 0xd9c56c8349052e3602412c6031ae509e609980d7107603446b482951aea568c3568d910562361430e8007321a35cc30185f90bf62cea099c0df026620ec0038e05079e09e474c829707463ada31fc1c300ba016c3f487e1104a07e4af383270c7d297e0288d6524b651e23dec05900ba1ef2099c83b01a204cc3578dae8563126c0ac41338266063c0268cbd007602548e580f7056236ec6ed49f985ca340a158c83b012a48ba099c095107604cc91741598bf617f4b41413390761ab409986af1e0904ce2ff883b0bf250ec3568095009a00ec8e58159090a127424d89f90dca1b3c36b86e3301e0a5402d8007079e19bc2fd8dcd052e1d9c1b481510266297c3018e272bfa388c30e883915b21fa41c981fa8267126c24e804d007602548e586d70dc617e459385890afe2c6c59885250266130c92f82b128d1373637186e5023206846ed49f990760a5400385f90bf639247188ed11dfa180c30e8b3a8f7b27e409543f7877a0fda0acc83b012a013401d91cb0dc61b940938119052e1ef407b883b052a013402c80cd0252373417e82f91cde08cc0ac925f1d71373671f82f51c72391411996568f7b20ec14b819f009a0a542ff85f92876016c3de87e91b9a375471f83a31c7937562ff85f9287600ec02d80cd05fa0be47118e6f038608cc356815903ee020c75d84230c3a3ad26e6c7e91b9a0e8c711965b1c7d373671e965b1c41370699d81289b77049c02c805d000e121424e849b1b763b3c09583bd13f31eec41a83f69077037406f86e30dca27e472c8e5b009a025401d91cb1076049c72f818f0342046241dcdcd197a1b9436786d70dc655d4c078e5d1cbe11c42e7946917e215da1f3c0d729125084b1440bf882e4692058c4192349001e00396c5000e61842fc85ff0162083c77580bf04423974a1d83e687d717e42ff8e3728764a721f3c5f90bfe07acc8693ee817f3bac10e8e2a8163001c77383e7309602fc2fc85fd1db2037c0588dc12b420fac6c5818b08aa37bcb14879b107613026e0cdc11d9a02c405f80071dce0f9c76c80df1dd656e46de803529363afa058c0070bf2108474983211d7a39c46c580bf000e3b9c1f38ed901be612c6eb8dd508aa55c40588def2b8658a2058c0071dce0f9cc258ebd1b163a4c1908e711bae375422a80bf1db2037c2fc85ff0102062cadc87871e0e02c412b81eb1c56098c0c88e9c9d7f1f3c0dc80be9ce300dc0198e709baf390c6f58dd69d7b001c77385f90bfa5682759c0fb0f193a4e0038ee71d2617e42fe83eb08ea362a749c0bf1c0e001c77383e7309617e47758e931b7a39dc75984211d993ace11180bf01ae00cc003804b29361e5c01987870f5617e42ff85fd2ae20fac0408455015a466c0058257024207acc934dc19b82001a749c0bf01ae00cc70380071dce17e42fe83eb084211540c58def011202b43cb8e9329363b32749c2231ced39c66b9955f1af5396606e80d71aed37660a38dd89c87012c0248e429bab37540034e41b1ea2c2a703c14f1ced381606f95b49b4334643198d168b9b2cd40bb8bfc817f001c2e68e07017e3684072866d0bf26044ab884210852640ca3d9651094d368670385cd0bb2001c6d080bf9c0e173405f80071b5217647024e079c0e001a719c6650d69381eb628e0c9bbf08dc8c945cd800e61842e68cb69b430394c299570996f199435845cd9bbe001a29cc66510c21ada05fc0070bf217ec2fe80bf090a468429c957107d658e42148cb71b42381c2e6951c9c0f001c702d8552ae137b62e3978896a712142c28afa8a7317ec24291a11c0e122c70240bf800e17e45a980bf0842381a05fc0071bbe001c2fc85fd2c7238cc6e08ed3017e375422a81811bda107c06a97f5097502fe6e08dd50cda02fc25485389c6717e42108eca96a7001c5a98ddf2d8a3b623d2c7e90f4938960a981be9c0b377c7044deb861a54fa5a9c00716a6383c06a85f90bfa0fac22a847528fe35c25a9c0070cda0fbc05f84b1095217e42fe8e0507d614e66f58185033a065cb6284550ae214e4ab8807f010238945a996c71ad53896337924523f52d4e2fc85ff03d63a74372866f06ce2d4c17296c71ae53816336866f0dca06040cd99210332064c1b38ea11b7e37549c085f90bfe07bc71782e516a72f245fa837716a537ae33685f90cca17f4c804dd58bf217f41f54dd38cf64aba6e0c5f9084136ee7798ecf0a0a376a6d0cedd09163b426c1cee91d9a14146ec4d5d82a6503a65ec04f021e38ca65bc48d091e3b2a635d483015530ee2128d5c800f3b0c0038ec10ba23b22003c0071d8129e602780530a55031e080812a802301ac03698ba800f001c0088517018d28162d18770800f001c6dd8b33018f375476180071b76062c0cb8deb018e38123eec04d27a1031e0a38101000e36ec0d181a11d26360c04480c72b621e5c3c987b90fba1f04094816b05da0db41d68c3b1ce23904aaf943d1c49202e0ad87d9885e14f219cc1072bdd004676180111d8104260268108802300440038dbb03bf056cadf40119d8a3afc0ef83391c0a037c0088deb0fb23754abe96228fb30ce470280071b761f640d18e93075e0e8c5028e588fb3001c6dd8107007a013c0088dd28673001c0cb8dba83bf3afc76280071b7616cc0cb8e04818f095c13182611c4a5a3c72c4011800e) (q (ReplayFast.packedGroup 6 0x290a53ac68b0076010435486ab1a7211f250fc39b00de0054a4c820b0d565c724e5c9c702f2278a4cfd499143d249619889868033006448a490987062efa00cc07300e22424492834300ea29d41c28019138e2664538899f0582272c8f094250e0e064429d909093971bdc038803d008201d424f853f2fc239e47ba90851cea22e427a87d4803329d448489250732093c00a8019003601cc03a89cb18b2509460585a10b3e28b4204972105460834355926a9817242453a89cb284a093c1cc8c590af20da437286d3070a0dac492803f00821db439888cb23f235342bb868b0c2a614421a912b1815272e1c2838106d60e64492824f0e5201c4037801500e601d40b2817b0322310c924876523c245c42bc86d70e0e5c84153829f0a76128c14886791395310e0b2807300e20e64127806f002a006c03a8c4309be1cc446591f927ca15242bc843527c653f43839171081a5c8414f86af094d310e4db898b1492258462188d1265529d64848399124a093c038806f007a00ec01f804106c20d948ff88cf0da605940bd857914ea1cac952876d037e06c42bb868b0c2a2ba41a58c0b936e29249568a4295d319ec341896294eb1da449e49cb80e601c41a09091133e0d2c4e54a2d80de00542d080ca939726dc4c583271491267e4e38999064e29c2492c709116a0b34a0e976707321ca4038806f002e005401f804100e65044bca8345063204ecb0195ab01964b6c35286ab0c261bb47739194921301c40398a2d14ea2424a0897951946267c1a283312131242651689cb09fe29d2479c087019e31acb1948eb881614ba412c5712579202e9ea8373239d0d7641280830af25d9cb08880b2c2a1c74475844b122a0d7409d89190b061bec26e89251816242463d892915d2340c4794ae9803615e45744d038be21c34a4c820b0c6247cc44387d5057e0b0c18f8395120531ee48c8b19127a31ec49794990c6224d465ed8392f0131ee00d861715d3103426484a686bb2ba449e91f7125e1a6c37c914722920d74c13890286bb59ec1ca835d280d23ae48788eb127a23ccbca890328ee24d2475c585124a163448c97c30b0a24942c6891929e62424481973502ca23cc1c782c30d0223aa605c03b0082637248fc3db227d23ae1ba93669017302c2bc9767104a020c475891f101600ec0209615127a15fc2c58925121e31ec481824f283a53b40b28191122a46acc6d890898f747dc497869b0df2609c49e4c0b8af25d9c4128083123e202cb0a858b121e20940419795123e15e48fb97672c2a245449789030be61be447982c32e2a23741c791e896331bac6054817902e53424a2c387177d23ae4128083123e0e541c58825010615e4bb389450b16240c405890f23ee24bc37c869b122a137cc10893d16320dac1b788eb177f091434b95b296331be436482c311e525162bc97671289297e1b68c7a904b15e4bb388252c2927e6028804f0dce1b6418f483b80a2013433a82a6904b209441d891b0b1a244a41dc053009e15e4387852f09d2244c2c58922904b014c0268579095a12bc22589230afe1324493480bac2a247c2c489188fbb00cc02295908f7b0b4408c47b18b16612224cd54d15b104269c9886e80b3017408480591b92066c6ed42798de230d438a41338932056202cc10900ba01640c981a11c1d0166084805d00b206040c78e0e80b309e4084803b00ba01640668007079e1b8c37285f90bfe046409987bd1b62365c07c80d501a638246fc842f28761ab452f8df519f237dc3ee81a51c020b9409087b12bcd1f7602e8e0e8f7b1b8c372811904f2042402c85f90bfe057c0cd81990f7a03540698edb0bba10bc29b85011cbe50ec6df8ea113f238ba3dec19b026636a213cc10904f2066c773427980ba3832099c03b0bfe17f43ee41098212036413c8e5d026609e4158c6af1ddd04ce09982798212036c158805d1c12057c06c8e5b04f24912158c0cd04f25e2408480d900ba37e43578e1484f3042402e8279056217742e78e0e8563036c02e8e090bbe3b8213cc05d02664bac70641338212036c76c4109821201746b88d8b0bbe364a084c1091b0a04cc6c7956f1b1504ce0848d8500ba35c406686d70dc615e409997890a5104ce36b86e50dba17ec36792f5084a362a084cd6d000e1b5c37183ef077a04246b580f9026615e4282852f04f20ac44058d69091e1ef2405c505000e0ef40669319090a1ef2158c5050af2001c1de86d70dc61b94367980f0f7a2c642be8b1684f314146b580f9000e0ef402e8d710f7a12246c385dd1b1504ce02e8d711b1e09e409985c11b1904ce02e81331ae109e60af8d8a826703340df410980ba35c40cb8d8c80bb017400380d701a220ec09995a31ad21ab414a8d911aea0ac46c283bd0c3a09e46b681091ade0404412880b07f652bcabf480b8562361428085051b1e362c2e1880a904b04cc06b82791ada568c0688d6910760a546ba86ad1b220ac46c2861d104a013406685fb1ad6362c217925b28e635eca3c8d7305c60be45df4109800e0ac46c283bd02125a7c6b58d8f0a0a2cc6b1f88aa84f3035c099883b2b461ab46c880d11ad20a546ba82b11b0a1874412804d2bb209e2412c0070bf217ec01f882514ad09e609980d7107603446b482951aea568c3568d910562361430e866f0dca17ec6b782791afe) (ReplayFast.packedGroup 6 0x5c00d8935007e234442c8925133d005e00d8015002e006449a807100de00ec020807300ea155c1ae803f2baa234c4659291224e49543d886312932282cb3a89ed07b644fc4c947b1802e24d42ab86f12a1600fa2abc01b0032005400b8935104a21e44d2823d0aae234c4659127118e1ec44d448c7a52217c438e936b311e4cc492889b50c6226fc9fd89ac8f6300ec0209675135a1ec449789b73136286a43cc8250036005400b8019126a1bc401d8041049e25dc8a081dd11a662e494889a917da26fc2fd917b2cea26dc9bb89ac904b005400c837d126a0cac49a801b0032005c96388d110b21bc438b408ba2820c9ca84403f80320054341872f06d659ec5df401b802a005c00c89350de201c4037807300ea1ccc46888cb10b2449c00d835d2466506492a838b071e00fc31887150662022c4ef8a5713962822045d823132500fe01f80412932295c01ec6870c25006e00b8019126a005439988d110b21bc4bf0803f008226f434386130c62231c38a4015a54a005c49a86f100e201bc01f804100e601d400d801512c6184c3188641129a259419895a50e2a253c45c835d29fd005600d92a5007a005c00c89350de201c4037801500e601d4045835d30f64e24aea89650416254c4b085fb252a093c90880ca8117006433d92a5002e24d4378894f065625341bd95090e5d006e952803d002e006449a871d0d0e1a2c00d895526164dacc4788d311a22574318863310122594a4c93fb2796253c4ab81f302f21a7c950808a807b4a944ad401ba54a258a00cc03d104a310c00c803d104a21e40398071068a005c3788331125224244aa803d12b6209400b803b008224f44b0967512ae162c8af801b0ede63d2494c825007a21e4494894512a524a6a3b801690f34a944a64825807a4a944b6403d802e21e4538803d13c651dc4cc403d90f2266400b8879003227d45388a270e9601c401e804100e60cc41a288251ef2421c27a8e8512512096412877092530cc400b86f10e3a00fc896979d1176271c457941105ba402243cc01912d224a4039807110f20d140ee803f12f60cc41bc900292f700fc19889d2925321e40ee8017144627c41bc892913c224f452483790076010411e82c3071e0d342ba8815257a21ccb3a8b351a66283a43cc879132d24f634a803b008224f243cc07100de00f401d887912fe15d40d892bd037d21e64bf8879070a25ea43cc67f0be208f400b86070d2a1bc438e807100de00ec020807300ea25dc1c7857506ba1d4424088e1086a110443c869f1301262ea98875092d32c644c88b1914b6005c50e871d00e200f4020807328ee0cc41bc834513be0e14735906f1ee659ec27a979d137924f62228569090124a6038803f00ea403c80888fb8ae614fa00cc93d163224a400c88fb254a25a247dc0191316302c1ed807300e20d0c01f804111f6265c0ee90068033302c1ed807300e2262c1a1804100ea4a9400c894f0656421c3b7853f21090066605898b07b601cc0388343007600fc020807518b225dc1959087200e3c443b7825f04c614fc851801898b300fc02081dd118e401a605c98b163201c401f8073144628744d8898706820c9c952895b06f2077480189d3a01a1cf4804498b9316274c511499f802e1bc438a93450c62267a4e9cb19143a005c4a2979512b6274c4c389d7871e5b924c5c07300e201bc03a835d1632005c6058c6b2f2a262c62c807300e201bc03a835d235221bc42988712522137c00b86f10e3a17c41ed867d2fe64cc430284fd24ee18c416e8c7a9317262ca3b89d698f752644c94c6b9632296c4cb8a492fe60774621c94512d1302e58c801700e2010403a87dd128a15b4605853f188643841ed8c5993be51dc4c84c43807e010452d8969132e0f6c0ee9016981715b4039807100de01d41ae8c0b0b2201d4038853b0ede443a605c56d163201c40398345007a00fc02090231f0e439484b83db05c6264200cc019221e1abc8304bbfa2821cbc1bb897a96f3162494d49e1870a2782574c047264129d68dc930a94870774bbd4a2daf26452c92a49cba83a0b348fb820b0e1a44924abd2a512ad270e1c8832b076524be2c2925492331a1c30a49158be249da487c4e129a9240e22d966291f7231c4cb83231385231e195833112ed219e16193668fbb093c463401780e201bc0398075002e585200dc07100ea426c84c90950b7614fa00bc0171229006601d80411485005e4e5801900e201bc00b8015003601cc03a890302fa23ec25b96d92ece0d7429d813b1232103449785a1145a243c34e803d007600fc02084dd07ea3c7c80c8f8321b23e944338f4d028a572420e821d0fba1eea481c935003205e44814a439e4643824e5c019139624545218934948b0fd48794a43920622cc0bc88fa9397272c49a4a1f87ea45a24e5c019122a4a943b48a1f139623ec0bc987112a5287e48a876d143601c403a853f0ed24a94037807306ba290c50f89e312da0dbc03880731489290e03880750a7e01cc52189e312da0dbc522c3450712266419890709487290c985873312a9290e50d88d50f0216dc0d9803d00760e240d34a1f80e601c4037807506ba0e6cbb392a50076005401f80410d1659d450f8a430c26032c53a4a4380760104574872d119623548fc87810b6a12c423e8477086a153c8958a4516f2))) (q (ReplayFast.packedGroup 6 0xa6c9718676a0930dd4c2250258de2518a80dc2c306da0d3280cc1f323c9202e161880a8807100c1e65017864e5f7a804c4df200f0f6c987942293970b0cc62420b849e0e54105941d13965c8404e82a69ff726c435b4fef858624527f6c64119353fae1c791c1228a507a7d5c2472cfd0f161e283e89f4f02240b54fa58d121da43584f87806603648d24a2d8b0a28b27c1c36729721b9416a8ec493c70dd44f14f758ada4e82764c0df0e2e1c4c4d493909aab196432a8d549b83589c09d4d5f82f63b226a5cc690afe4dc25e1cc690afe2f0a683c6f10df22d0a3a9c57f18d21d443a988732815003611198828017084c6a587a10182002c0068dc098e3033c93a92128eab1bf463488730afe1c7426f85430cb219743aa913d11b9108e211849b2d2d31a6634857f11c6506446a8c7098d315fc4719419102a3dd46af87510df622248b087231f06341c127967b18d25c027c1d45306da2ab27bac8e30afe1d4437d888922c250647a6881506d6514c1c28d0715b10d3e363834e98e31d4437d8f4d22c21d4c444864d0e5a31c26afc57f28323d345a14c7198e2357a7b9ccb517aa4f545b84d35870a15da683cc9f191247dc61c4c698d12311c62a9183194a30fc6678c6898e334d463891f71a0d3d3634d98c29e6b10e4a8a930a94af15e4bb38a569e471c8c344867698f7026405e420384061914ba74a578afe15ec5a38a5723ee2c8a52bc57d0afe2c12312c62522e51e160ee878518f6295c1d48b9d0ff53c7e38f97429e23409480d861d1ff53bfe3bf87309dab00dc01a8ed49dd31a3415a92b49dc30e448f44edd806e00d41ba909e9daf0bac960826c9dab214c3ff97b70d8e0baa423c37b06e22f1a30cc6ff07ea1a742c3843b09c2211c2484015802a1862768c0152ca53b2e00a91549d930054b894ec7802a4ea268ac0151a293b1600a93da9d870054b614255802a09526a9c0151aa5308600a8c2089df00542774ec1802a60da75fc0152f953af600a96fa9d770054b964eb7802a5bda75ac01524f93a8600a96a29d27005492d4e71802a5542052c0150149153600a854c9cdf005488c4e59802a5b3a724c015288d38fe00a94149c7b00549764e27802a4bc2711c01525e5381600a8ed69bef00549264de1802a448a6eac01523dd373600a91d29b7700548d84db1802a472a6d7c0152301361600a91849af700548bb4031802a00c2041c015010535d678c825f202522b600a86e105aa0b4c12493da8143093c3949721054e0a7c04e80a10d4a22b437282909adf17c489e4d6d839609dc0f44d6b802a10bc9214d69829204a26a6c71b26c502fe02580be9a731c7cc60413982ba04e23c2c36f0f09347e33e97fc9a0705dcc464cb98afe5c4263dc373320d2d4e3a58b5298d717fcc6c4c6186e63bfa524c6eb1491286e0a28a1a98b303ecae543f7882a0fda053c44d014d272e1ca89ca98870844b2d4c0b8bfa62c2275c4eb29892fb62d098f0977f0b44bfd4b198b3e63ca538c7691bc129b6345918c94b70934b924a578586605a527c68718c129268249412944f5ef482a43dd80720f72511c015086608d476b4a1daa7a16cc93a4a1b81f20482507c30d269502fe06f80be9417116c4ad4a09828a03e4282800f2b3127d61ed8bca93e32d3cbae49ed9fc60e9c83b49e38efe450c16194c10ca60d324f0c6fb2d6d277e00a817b0a9a5c4a4dec0150cde29b24a4c6610cbe1c7c26f926c924f01340298927095a25242d48053009a112c2544949929201340298927136212b42bc9149137a248c485806900da277c4a089b5122e14fc3a489b71e46494a4efd1c32466274e49889c78e165fa24dfc3852aa526f60268053124e110425449b780ce00741c380bc936b01a4029804f00da1b2c368945a936319a42544927924e25224d6c6cb0da214aa493c93912261bc4493892f11be216489688f69353053c38b49a59f4e122c7d5499f80a601347f78f3509163fb24ccd1a929c247ca4cbd78f241208d42628441094e293c21398ba9327128c33b4991811a03443d487ab0f3a1f043e6944d02da15f40dc45218a2e4eea09cd597037d04460aa95eb291e04e409f85210221261e00a91a32405260632286b2813f4b8c06584d9013e5a4a4bfc48516a62bec2be8b2e92f70054a5549778a0a588a007c7a3106a003a4b6c6e92926182ca17960492d3106c01c80df029e1e1a4b2c15b30bd258ebd585a892c30fd4a2e495d8b1a2c5a4adc0d72c51202620d841f21b50c0642c88090dee0c9cb6883010c6257124abc39b30fd255668f82c310160d1c68f81dd0c6225543fd916729a25c2ca4c92b092ab5e1c691480b86e608f440592a9074a17ba4a9c0150dc24934902494f85820c9c9f3494d929a3fac1d28fdc929b0ec465c4945806e509a053c2510192029a49ec6510e5d24d61ac810f063d24a634b8281050e07340f64925802a013c944490985ea5722463d32d09e5120601484472dda55b424048798c861ac2412c19120cd1ec68278f0f04c640022abc2cd063d0dfe39e8fda80eb13242c994f880e710ec8db8d3280e30f6c871406f8df6160c3a640418d024cb48d4403f87b6005a01dc6fd06e25b8a00dc38f25dd00662bf98b72f65005e8a0928b227d005600c8935002a006c00b803b1362261c8a0837f03ba0c9c16095608077) (q (ReplayFast.packedGroup 6 0x150c3bf893ca8471a2cc2748bf8e62232c8fc9127117d207e40f83b4a8434de443d5145871e63248a28752a82b0e443aa541385920b0c5dc4df180822b84575867b30c9377633d8a8e9b23001c1e795a71c263b7c6c88df12c9637725b1cb630aed4b7696e8290a81f598ca41921291d718ac475540b82be49123b1c7070ec50a3e1478676a7b7625c2bb53d1882e2cc28a5c4172295331e59a8177198d4f2e0468a1ca78b0ef420a83faa77b16cc0dc53b79baa129a9d6c83107f54ea62be95d2a72322ac00787baa70b0404abf515182ae56fa872c4e922a12bee872847692ff25fc57d84cb160922b637288ac943b037c50e4481816a1202998c14b266147be90791eea6e31c7cc1452038cf6480a4aec58b12b94db61089484a6c70dc4b8153578b365d32096c14502593ffe3848ffe8f231a243c84f238bf63c8a9a5c2112d494cf611781e8937b1b944de533b82a64912275c44909d5261e18a8986a663035cbdf44ef8e4e13ba996c7b511554c86274859f0ab54c5e0ad96aea57b4e14b18852ea4e31b2cc2e5205891a4412681cb351a0663f2898c66b054125364a692049eef49c47bb51038f761e8c90950e5a6b210ac95e958a9e4f440c793845b21c943fe5ba970f16c943ae112936d062d3d5606f80d11ea93d8622690fe9ea73d4c8754f57a8d244c405e4d759aea3d5c7b0530f83ce1852979c19121f54bc606c80db20bd4b06960903aa2e312248b841b188da06c2976c439118d3d4e2478f52a5d7170c29a52e98ae214d296dc0d101ae3c22960c2f91f514af623b869526b211fc22183e8a57311149db52b186461eb463a52ad874e41328ffc6cf0dca1b8c711437786ee2b6287dd1ff21f54aa625182908017052400552a588ee00a422393aca54715442bb4f8f9f1e06848174561a5ba15827c7c6650cda11e26d8c6e50dc636c2005c2f9001520264048f8f2c91412e2159736a0170204805407780f601dc29d500b80fa14ea7fed803144e0ea483f4f779eee402c7fe821d20954a8611a8b38a52b1994337828884f7467418d427184e209ec33b5275a2e6525a7b3c6650cde0a1a7b2cf671ec9435e212840ea0f70c8c6235045839a07ba7e5cfcb24d540d6b08960f02f940b60ee8b7a9fff0e5ca144fcb8a2653f213fc27f2cc13e7633497e69f2b2ab456d837315253e3e20e841921ad3e367e5904507620ea483d4eb382963aca7b4c0272529073eaa481cf24e93d967c68f6502923da27bbd00b1ffd3986014975e9c3712b4212840c8503001c1408d771caa39841318e1a85eb3ddc59a42f385e641ec7ce82f920690bce17a8f9505e63e3a17ac2f505fa40b294ac02b02f94a2e33598929b6304646d85289954a0cc4595528581be011c0a396592c8d103625584ad08921032404c0df03721f3c3e8878b017e202293ecb0315fe2c0454f943715f93d9e0a58f66a017088410c821f24e2402a7ffd2711ffd028e0518030a4eb17fc3745271841e552c8134fff8436088c7ff526d80a2089c041526181ca3892831c5b320c53e360a6814b028a3e32732ce691cca1ba259cc04d1671497e7db8f0f1416416292dd60f017943ee7e8904f075a4132828d051221210648765051883e105c87d5045a08a0e9c828525181a2588a7b3c14f028e3d9a926c04d01c6020a921c1bb037a020a917c4330a7948168268fd1074e415a901d455258d47fe15492e9075e0eac7ee51ef91664eea86cc25f21b104b607c812c8163012c05851d78f5625a28e9c68b303d3b8e3da95930a6d19ce0ab853c8ccf16c439187250cce1dc47714667a3fe199c3398f0296e7057cb1646738e4e16c48e946678cce47fc8f74667a3fe3bec0cd85b123ae49141b586730cce0a1c5b951ff8b621c943918770a3df615c77d51d78dbe1b540a9815f0a51474e3928b249dc73b8c70b85b31e05473e20d9284a3971d6c3b851b98a0214d2817c6650cda11f23d3c48b2bfe1e9c1fb502984ee5d4a813d029204e0884109902ea04f40a48138217209540a610a8223043e40a2818d031042641328dbc2232ffd46c626f91d69a97137c6a54cfb86f60cc467d872e9413123c5045195a20a3ca422d90e69e1b3cf4245905a9aeb3d8424684891ea11ec63d88f0d1ae9464e259857d0b6a4f1443f486b8afa21acbc2518d9aaa478a8c2c7051115460e2cd876482bb0574079897aa30309142fc86930ced254e3728952a2ef19d42ca93bca2e3105cb0c427384e607340f45159844600d40a6949aa2ab19b4254514b891657fc3d383f88003011c35d80c300021dea6e0c0ef085258ba49ac0e9009a05844bd479b90521e6a153d67b283a0b34127839b0e120c5c18f829f054e24d40aa80e71b824c621d0c71b07412786161836d13c144f676485b6a24b077496b92a328452e6e2f881dd1735448e2b29316a23317cc37f84dd07ea22bc431916883a307441064b3981ce020a592d0a3164a2ce218ac04f00a20c52871c87b0b6d4386028822b0105436e853982f21612d4e8ac9744899716c45a944c78996131c0414bd1809a014c2574b2597a22c92446d3e7111a44fa131c26321b3180c547495598062e1c4aa8c96a147428c597857b1645428e2c1857f162d427e33592629f8f173c9ce4f6b9faa3f1c1718f6a96a72d4c2bf8af8a10b30b41608bc6a0df2f3c1608c32a0ab) (ReplayFast.packedGroup 6 0x3832aecc29723fd4f6e7798edb0b66383a714c73d27b5361e6c38edf1c52098c74c55d79bea38046b882631c25575633297f0aba7476c5724dcb8092011c6e54e198432084c70c4da1966a05dc6d0454b8a6a152aae5cd21323a2a3a339c6650ce5373e33295cb0d6537266e78dfd029237226e7c147029e373aae5cce10d6d43fe87f8baaa45f53a4a5947d982ae1f6491755a589165692ae2c4a3093a0a4435b51918d0e4642ae1c69f15fd19ce28b8672a2ff1c9c8bf551f8c961ad2818d51f206116b62d590e50b595706a708a9906562ab2aded5bd0dee1bf45a555bd958a1bc45644673a67219ca24ac677092a1adaaddc729049e1a9433b5409a812133a9bec41707f24df425f4fe99fd21d02ab2c4712ac952ce35c94b30d6d3b3620a8eccab671c3c18d49938536264aa73c6f129ce1c5aa5ac21701614e468b78928a21b105c9c84c6f857252c25f9c6f718dd0bd6ac682f50afa2fca3d3c7a720bd42d6040807909b11e9e82d8f3d20b21e9c7db50038cd61ada234c223043a400a1e1c469078537dea5a847f1bee0da25fdcbfb216941ee373852a98df1bcc6374f53aaee09fa7a7c5270a521c2c2054e498a4e014c7244c298d961b442944c15891a51325ffc41f22192ed6ad98bb517fd2fee5fd958c97832f047a94bfb97e6162cb914bf397e651c483d4bd597f630525e0c489091a3d3a45ecbff18522f5460a88bd17812d665b08b590afe2d5a93cc3910dfa49e483e539189164e420acc159205d2ed61958bb49ef73dec171900e981314d47fa4bb7976e0cac6044bf3a8e22fcaadac4b3178d56ce1918331189d0dfe1bf8fd2ab530c8c1988c54ab43077433f826c9b5f1a7c2c58daeab07560cc3c549f867a41c260fc6f106620b0c1c78c1f293d543e0358069068a0c521c1c3832b41287e37f8a1ea1c74de48714bfb97f62f3c0bc8bb898c75e04a8788bb0ca2318a935c63107de49ac56c55a78af65632ad2c41724c944f689e85b486ab0d5461255a38662275a6d7c6f122690c6618f83192b2a36baad0d3eb2a763752acfc68d30255636ac68bb906563052abcc6fb2af1566637f86f51ac1564e268868b08fd5636198958cab230ad46a055798dfa55e262bcc572129563660a832318b9560e439957d91c6495263bc43b087231da9a9c6890ede1d0278bc6fb071e5a2478b88dc94bf17cc9a94643849a297a1e5c11307950ffe32183feaaf31bc462a5571872230caab7d11f15b155b61fa825aaad31a7cc134d01b0024952622cc451a0154862c6952086030b04180434f869e5e2a271c5f509c649daab0c8df11ba619c69c4f1789ba3c5aaa9d2c730561cba1ffc3ff229d5546a858730a45f48bc358554d8e060b2493b5037856a5c322b4c5692df93e8622295e281a742047d082f9206d002e069800aaa9719a4358553fb1ce12a2a8fc215043e40aa96dd2db019e3cda0e6c1cd29251a9e353828ea05f001c1e7902ea9c30cc41918ac48abf15342af54c395020e3453f5413aa7e4ec61b8837b15354e661b795aea6eb19243238082a61f10a4b9b50539b5e59927f3c6890e8d38b671690471fce0ec482952a9ac8200a4b27466788e2199c235506f8cd61ad2814d02904ee009cb564fd7b1a6413c1d190569edb03ecb398c749e471a949544ddda82641ba68bc693261d1aee16198be80031aec000877b0f42000c7b64d11aaa624a2681c7812761313658398a7163d2ff63418ddc94bf081c15049d78de2530c38a454b8a961b3c33287491fad152e7eb937513ae297c2a5955331fa63d4688871d1a26343c5fe8d17170613841bc85f12a3e59ec626454baaa66334a1a82490da605949cc8b3531fa63d4688838b1a26343c5fe8d1709c25f042c4833111721d449a288dd1a3247642a58f2294bf63f4c7a8d111a2632446878bfd09c20e3c52f49d79d8e3f5c9ba8d032aa62cd4c7e817719222ff468b89d71705340ec6686cb0da234b46815375a9c23b1c9ba4f1785860db478b4fef8e423fbaaa4cadf06de2a5aa2ccacf15ae0f6c5654fcd87563f329bad4e126ea2c8c9ba8fd72aa62b7c58a8b4116962ac439082c309ba17c437a945922594dd69ba8ad1163e51dc55153759fe2160c37d910b2166262c9ba8f9493170eb41d1898aaa7f2b741b68aaeaa7b1a6c406c683101954567f8910b0b6643f29bac72726e953fe1238030a6eb4dd42d647d38fa612faa70d0a329c153e60778c7aa9c316a488554c5887621b4bfc54b9887621b4bb754af86f22eb22a5c4350a9552ae074939ca9372d2c56f97091591523e33486b6a90b001c1e78e351c9a646c69095e6a8ab1314a2a9208a31b317cb878caa9ffb4674b3b91729fb70b8c12f8b50944f289c7fe8fda9f6755e466f45398cca14e43584f918afe137c8c64557859a155c18c409f81d2027a7b4c1612451155e0b0833d2b2e56546d785568d471a8c33b4e619f523ecc30e8f9081473da4730810f01454ce621995ba8c8b191431441fd854a081c0fe9338a90710bcb4c547f886610bc35c4ed3800e107420a8ed2a8e30cac1988bb2a8b710ec6a85455852212a2a23c6fd07220b04b59543d809a014c2564d5189be35421adc2d506b63b12450c43911410ae615b82b9010550a615d82bd0105509e5658ccf15ad4d4e38e86f926a648ca49ed6b9071e15fc3a998b711ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa4c94e8dcb0b561dec2428def0eea369a530cb63101200041b38a61196e472c4b8447d800e0f3c2fc929513e211f4b1b8fb31cd92d8e1b38001101200545308007079e19b465b8771174606840c58f8f1bc62d8c29a4ba38bf217fc5d1943b1b8e069a5d1c66f1ed247746fe480986ce1994404873d1b3e3bbcb5786b0901300041b3819114c232dc15a880894c3338cb454a058d5e1d0a4face9d23f6362a07ac0f5085e3a4a3cac6d70dba590caec41efac86388a000c00103de06840d1819713ea39445f8879493eb00040d181970ce7562472841ef80020d9c33281ef267256b20f7c00103de005433947958bf2557c95146738cde19940d082871bf90c2633786650506001c1e785f91be907be0d1800186ce00049da800106ce07bc4f28e5083df07bc00083670e7a2794aad41ef80020d9c36b86e30dca1b7436781ef030a066c339961f1c4507be000836703de19cc1848d631ece02ccaef430980020d9c33283090d6a4ce43ca81ef002a19bc2fc82831ae655947288161140a14f23cac1ef1ca207bc00a800106ce1e547048f670166063cb218db08f2b19943378db8861307bc00085f90bf610ccb028e5083df00041b381ef061207bc1b380010f2a06940c889f48f2b06946de8309a782475a0f7c3671ab200061b3866f0bf219942ff8a610002066c143813903de00241408e5b075639da004c5f90bf664c4c2a864a80032984728800914c20d9cac48d7702662fc470485750bf20cf4acb959509b25a642428001031e4a8a000c7952b7219bc00082a284bb57746fc8e5680030bb4185830900b238dc0008d9b1b2d00265308e5100122984337866504ba063c1438e091c523b3212ec00914c22e8c1b381a70dae19bc33291cb0ee21ad4238857719a251ec1514009ab722e8c53083670d52371cac495771b6638340048e9d1c56097472e4ba38cca1acc33283670d6e63ec03c807d037e513a530c3671746380c71981330f2a06940ce8d712b72064439e8007007219bc37285f923960da46f4857708aa29844fa919d204e390c3c38f07208e36026f4c77123961b5c371939719a227d485a91d693eb19bc33289f49b033604b148de89c072e8c39e83670cde1994354813f0aa20694abb89f5850a202633786e5239664ca1b3c3670baa173c777436786ce1744332880906ce1994a58480999c61ac21b3c57306ce17640ce819b002a551cae543679012062c0d189f50ae616c4aa383669bc70054aaf92951bf9375eaaf8e50901315cc4fa8809002a4fbc6fe4d778cca562435a48099aee15cc2d88eef0d56202415a8389137a0a4c2348de31bae38326f1c0491c89375e02e95b92bb536469f18388901335dc4fa81911dde1aac2df85b1101108ce11986d70dc61b9436e86cf113a0a5c7114809b21a37ac94e95b9000e00e41e786d70dc61b9436e85fb0d9e6074aca80590a52372c6c892f5101238326bbc19113ea35dc70692351cb935de70186650bfe4cf435a85b10bf217ecb028427222638346bb83091d720ea472e4d779bae001c7068de32b723b6401c81b91aee5922701c66f0cca0a14abb86b49b5b199435b4c019d1e36f24fac5710ae606940d0818f1b5a00546fe85f90bfe50ec00a8007016636c4c0e8db318023a74423926f06e227d26d6c573034a06840c780151b5a37f64f88e9c9b5b19bc33280b3050636c4adb8e510cde08bc44e829e9b3f01fc29c4d7f800e0f3c7008e991afe58dc6cf91331d4928767098edf1dfa28746d64dd99b0637626f3c2631d4936e614195ca98470dbc5e74c01800e17e46008be507b6308a6c7d547205e001c1e78e551b7238846bf96371fb639b2131c0070bf23bf46c782631c613726817857688fb001c71086031d5111a62348223042e38e2234ce83042a392a137c007079e19b4332847d28e619bc00a8893016a063c4f88c3b1bce38046dc8e6d1c423aa474c84691b4609ba4b8c9711c0637f41cf8e009acb0054a398db3000e00e402c8dc928f236c46b280b3253a27c48d28e011b72379c3d78c74816b02d4aefc18f1b61575e00a89f09c6b4a546c9c0070bf23ab47828d9304c638d26e1cead1b860b9471a55cb93e23ab26b9c28113e2396a130c25d04c235ca738c5ff0bfa15dc73881a6a3af001c1e786d70dc61b742fc86cf039d36d60a5814f1b6909be8eb826e9b7b19bc3328285000e0f3c2fc95ca9b47368c14a8e4280133b64003803900ba36f46f78e2b01f604843d787ab0fbe002410d8e76801300243c35235876239da6facdf519f248d454752a38502396c1d78ecca3f73bac86cc2631c553b3694a80070bf2575a747c007079e1b5c37186dd0bf21b3c11781ce9cb7001c2fc8d7f1c4243647544e29831e17e414083af1d3937e6aee83af1d1d366e02e80011b360ebc6cf4d7180ba37e406c8d709b8f4a8c0c7902e827f001c1e7866d0cca38a2022c51f027d0006022800700721dec3ce80011b8d38668fd85769c1317fc99e4de380ba38240708df894c319bc332955f14c1376600385f913d6285c1ed8a368f2b3b3400343678cde1b941b391a713e2376400383cf1c0258dc6bf87951bcd35de3e68e191e0e35dc72d8a0b1bc537666ec8e0c9c0f381c70655db9db2001c01c96489b47012c0228da29db3001c20d8ed89bd71b5c36e8051052a37ac8ff55b9ab72) (ReplayFast.packedGroup 6 0x29c05a84251876102c6ed8485028e06e4003841b00ba1f4441b84be816b00047798ef5000e3b6c20d85b10cca3b3c1de84890d6a12fc9be884b0c3a1e747238295018a36a2053c0010b8a3be2042c0010bf217ec67184331cbe58141d88e7c802b000477340099df20006000806900da002429f8001002201ac2ff85f9002a2fc40f5806900ce01b4777873d0aea496c77580070bf23a7486c8d8a802b0004004806900da14fc00080091dde00548e58c50802b0044029804f0dae1b8c2fc85fb31be63b46c18a3b146e28e43198eea80130004029804f0dae1b8c2b8800931be63a46ec4009800201b42df85bd0a71000636b86e30dca199436783670002002404281a10346062c0cb8015301e02d45f887430aea5a3c3558ecd0d5e2fc46f380070dae17e4aab80a70b66361a053c1510bf6029a05ac009010a0d9c05a81df056102d600481a1016902160048197001202140d08132810b02145f8800900020d9c36b86650bf61b3caab8151262e15d42b681a3002a1d0c354959d014f2cd40bb91891922331c6898b8311423462042c009032e029c00480850267068c6eb866f0cca0a1c2fc92a2814f021405a86a9014d02d637286cf0dc6000436b80090316603c1b38dc8814f021433786650012068c143801506ce1adc0ef8dfc810b0684004c00106ce021400480b5033615b40ce818517e25a3ca3686650d9e1d0c35586d7248a502c0a98e7728f236c4aab80a705ea098c5fd40b5801202141b38159016a067400a946d28e604fc3578232816b0564004808500020d9c36b86e30dca1b3c356902f030a603c2bb4009810a0d9c2fc85fb016a04cc5f8819b0012358c1408e5b04c22a3c2ba81391b662d745ad8b5131c22d52004c36700120212099c0b50cde17e43328159050e04cc6b182812bae396a099c0b50cde19940ac8287010a17e42ff98b302661aa4a9695d71b1d04ce05a86e50cde19940ac82870bfe17e4c59808500020d9c36b86e30d9e373c0c2980f026505660cd8084816b0674042c00106ce19943678159010a073c05a81ef17e21d0cb47825d1b6600540008007079e1abc54d8a6312e20a5c53e836f1afd09765f8968f0bf217ec5028f692b3a3684a1c85cc846740bc23e41ef86ce00040ac8085016a07bc357902f1ce107be0e7813fa8e638d205ac3670002056404281cf000e0f3c36b866d0dc617e4c8681ef19ee02d439e875f1e020544690991b183615fc60840b58cda00043718cf702b264340f780b506ce02140e78389137a0a4c11986af027d08ce00380391c2a3c14726948500ba36d420e87db253d07be0ac80850dae1b940c882331bd60cf4c0e831e839f001c1e786d70cda1b8c2fd8ce30d5a2184ace902f084e2cd40bb8d19198e149425399251a1e0fd467540b582b26434c96808582b200041b386d70dc61b9433286cf034a063cc0780850d5e11c43a18576810b05642fc85ff2876069405a8db306ce00040c781ef0dca1b3c37186d7301e00540e78007079e298c12e95570aea51a4ba985cd12e2021414984691b3209bc7088e0119f22d641b78bd284df001c01c805d1b6a1dec3ce80c11b5616cc6d2425d86ce00040ac85f90bfe50ec0d281cf031e02d46d986e50d9e1b8c36b980f0aee1734137959c816b1b9436786e300021b5c0c7980f034a05641b380b508e228142bb40b586ce00040ac81a5031e07bc2fc85ff2876073c2fd981d245202d46d8814302c251a4042959d1b4228720f7c6e50d9e1b8c00086d7031e603c1b381590bf217fca1d81a50cde2fc44498576839f338c35586ad2b3a370c2e641598cde17e4332867302b2073c1438d632545073e0ac8e5102b200041b386d70dc619bc37286cf031e603c0e787751ac5073e337866502b20a0c33986b508e203bc184800106ce17ecaca95651eae0cf437180010dae05641b38a53061609720acc1ef06ce1cf43b8815900021b5c6c841598f2a069433680010dc633dc332867306ce07bc39e8007079e1b5c33786dd0bf21b3c12b8285039e46747bb8d710aee4f0422a94231c0e05647698e432336362a3cac0010cca19cc1b381ef0e7a06943378e8f050a1dc41c4952f06791dd65f88e188ce719cc0f786a900020d9c33686e319ee04fa0f7c6651b5a07bc35986cf0dae1b8c3728ce11cca3ab41d58e8683df07bc0d28c012ab507be1b380011b5a19b43718ce131f608c467b81a5026719bc33282850dae1d7c780991b323a2d62000c0010eea04cc0ce819b0d5e51cc94a86ad1b2504ce4fa80010eea1abc09981a3321104ce00094730eea1ab40f78e3506ce27d400086650d9e07bc3a187750d5a04cc7698da3031e359477785170fb107be3ba83670dae1b8c37286dd0d9e06940c887950aea3bbca4181ee8f2b06440d2800106ce29841c489bd0f2a3bba530c2b50001281633286cf140927d63ba800101ea0ac23bac775033a066c0cb800106ce0614a369473205e005407886d70dba4cec0df8db123fe367c35580a7052e11f444588098ada16aa3bac00114c220243ba86650d9e1d0c2b6801506ce25c43ad85ab052e0e742d491550a3e51e23bac8090cca1b3c530874300022fc4b4785f90d5615b42ba8015000e0d9c9148f69303a050c3b489f52d1e001c2fc818f28d23a743ba94591bde0d2475c477580b2001c1e78a630072)) (q (ReplayFast.packedGroup 6 0x17aca7b876509621324377840108162ad455d9765156d100639293dd0801102e1bd8aab153e1864551440188022ddc5ca440186d62d3c34682b50fb228ec93a974680b31db42b885790b7a102c2cd85bd0af21db42b8857327ba0162045c37d14f901663b6859900b2010404594e90802504c5cacd4d00820b248424b898ace563419e876d21292dde5db8c4d0b0e62b252dcaf9162e546c5944847a5362c1a205cab500824f7402c44018e061c04666408b908e37c202cd037169d001e2b9808b169a022c2b98b13011615cc563808b0ace15cc96985710802137c1c886fd0b620cf400384c908162abca70839316920b0402c92830caa2d1480c96aa8817137c37e8d3b11122fcc5f2400787222d8c26f86fd2bca33040038bf48803022c1adc5670ae62cb20bbcdd5080200c202cc6fd0582137c02c8589238249e446f88dd1a7253ac6fd977f1ce5022e0458b1518a2022e2b385711896022c0bb835b07222ae21adc38b0e52296c3328391156e2ad48d5816516ee501cb40825314fe2a641ad803f0815296e1c88ac482ef022c2b3857102ee5c045888c3515c6296c31896c11571296e34091db27fa47b4c438b0f27f62bd20bbc08b1896159c2b884df17121bc4883866526fe5acc2bc82bf172a2aec55b8ab509921a048d591ed02ca2b0c9a1870b194a101ca828a5b02ed2e5637896b3186a199488382c116ee5b043188b9515c22a0c572868327f647b45764b958d0247b454f8c9115452e2656286fd2d660b04556408b8ace323c2b38c4b1656022c5bbc38104921a3439482b50fb24fbcb74818f2686002404dc6d327de0ad4346947b01365d1c8ce918b1fda0742045c567157a1bc42b3857116ee1cb4465912723821a7c8f68c3515f25b04bea863117124fec5ca808b18252e265c4808b1809358e1bd8bde9897159c2b88c4b1ac657443788d6d2d663594b8782c3153135963788c35220e4ddcc538c1b23e235926b6cacf2e1e2ae20bbc4ed02ed359655997792de9358e56d803b1589312e31b8c4a9ab313b410381769aab0e3cab84d2186fa619268cd0371a271f649719256991f0e4455e4b778d061a045bb4c4b989600ec6474d0f9ef23eec78a921f1fb933e645985bf2ecd33de9ee8bf099d72b3c55c98591621338e0bc8a9899c302cc0648f60996f4e1ca828407285e13b46ea4c91a7f62aaa63dd3ab162931465a584ff159130ee1c78c1f86da272a003c3910582137c003932e97370b045cd4c1b95962ad40bc8aee9803166c2f54a4f8dd6293a5fdd291123d293e3868a4e97e70b04ab04bf195ba2d24c548b12976f2c042c38b1e8daf093c36b4ba392ba2be25c5c31b02c643825c1c0e926312d8e2c58b02800300048bf49938002264a5aec0012b75125600084948ccf000433346a780021a9a5adc0011e452d66000914c966b0004a2a4271800209c2531c00129f11a8e00086a294c30004b6d435b80020d6a051c00101450a3e000828e84ff000413f4a538002511251dc00120a928de0008c7a8223000408849878002261a50ec0013061027e000809e92db00044b64a0580023b2a4fac0012f3126f60008ec492e300048e2493d80025b9a456c00130a12286000917c91270004a48486180024842407c00122f51f6600096dc8f2b000497b477580025a52374c00125f5026600080988dcb0004afc429180020a42371c0012c111b7600096448daf0004a9b451d80021472367c00127fd1aee000918e88d70004235431d80020c7233bc0012345145600085148ce700048c3466f800219da336c0010dd119aeae98af68ccb162cac146578d36609a31bd8a51655180e5a48603160621cc2c5957c8c072c4cc3c8b028bff2be4ab48ad28bfb0ef41fd45fb91723b222fccb1f0b9b5e6c5884525800219ac33a852488c72b142318b008abf46346a4453995a2181c55d4525ab8a12a223ec10f26c2541c09d446990d2096a231c69f20f9102e3438ac087d71bcc19a86370e290f0e346824900110e4e590858916590c261848b4c86cf2ca41058abc86132cbc579930516450bd600080e725b90ac61c78ad2850f2c7c8e48b008503526456c426f88a23a84315426395b60e4c56242618de21bec58f425dab522eda119c36d183d07be1ba86ba83bf54fc25641cf8abe482a0bbd43d276d05662ed90f482a302a496d413f86e2203a099c3711279031634688ac816b173c0ef40a78de22fca04dc09b078502162ee94c880bb118c9874059800e478a00ac035239d00263948f82800f195c6aa4001800e0054000815f0cca14fc9229338800f005400085df0011000600080071c1d00463018a58800f01740428015000e1404c7640078022014c769804f00b201440218001000e00e46ed8e471d9e3bd40a38217077a18749d6877a80bb0004707805d002a021400385f90bf614d4b0693c10a022e2c77a8da1014e020c768842f1d9e3b6c9ed804b077a590c6ed8147016a012c00380011dea107401c84b308b60fdc6c688310ef6088410e83eb1cbe35b471740b580023bd4707805d0bfe02d4aea81e8816b001c20e800100720f3cc828e2f07be08749ad40a7800e00045c58ef5083a00e42fd85ff0286056c0b081571b7e39f46ed80f904462ba417682f9041a391a042c015010a176c0044085800200542d885fb0bfa383c76d805d010a) (q (ReplayFast.packedGroup 6 0x3e46cb8fb6818303046c98fb68183054c18592610182389403d94c720be0d246cc8f7132622274826814d019a3cf4a2687a10f5a419c2608d9a86933cf4242848d1e1a41a4b37851f31c5030618592611e7a415c6cc8f7102a60c2c0df80cd01d63c3c0438d931f6e03ec060904f033a419a060c34902d61f1c3d180c08abf35542af450788624382185d0670616367c7e84503844602c2260d7b918b20b9482695cd20010c2e2d88d8306163edc0c78f0f1b220c2c7db81b30ace13047c996d50a06504491c4503809e055ca0880068617360c2b985670ae216c473485072b1e3c3c0d08f710a060c2c79e947b048a1324a478a608617360c2d885072b1e3c3c2b885670ae606847b88503016e03ec0d2904f036613047c9804f01a20234aa081b905c20b943e5904d20021f040aa822f02d6020c1a4905728920c2c29880068a073c3c5438a8b152a2a0ca34930b27563cf4469850310825f3a283c4c11f26141c8d38f708a0f15c412b89771b0615cc2d885072a8125de06b80d11e1e51a479e450781f6095c0dc87cb0f82141c78781a528d2413c79e83731a1d141e0dc87cb0f8203ec08d825702ca06cc0548089034e05ac1a383888a07052c9e544c1a0ce130482f85cf20c91306260906703423c3c2608da11fa2037c0a390670b6206e43e68f070a0e58ac056905908aa58c482d8c1520d225dc2814c15a0ce16ec8324507a0ce0224281c18b1f6d13066d08fd101be051c2d88e671cc63dc407c85031e1e06e48cc87cb0f9a1f443da87ab106e55fcae48a1b09ba1c0c16087d510aa13dc20d845b0981140e7b880f91b423f4406f90670b62399c73190650b7641a46d2954f2a821f2cb1189772bda46643ce85030a0e416c16084250faa215427b9285041e0c948268161249a30526d2d0671b47063c7db4da1a0ce367e2e990649b3706748274d99832e419a60acc151e79365e0bf8f709b2706148334d9198e23cf26c7cee30f9536360b085bb2d5d0a7610b829d2055362e20b841b20ca416c82c84a50a264da26c3c29d2061360e0a78147029641347c98f711b03041cb664d7fa5c61f64a344d7b846e35ea4d2c9a51e5d35e62d9908c9a0b0b540b99342978b34145e24d778c664c426b9c689127935c637e93d89a431a0c6904d6d9d6a0ae435b4d65a35221bc42997f305ca13f2526c29321f5266648589171246266449549fd93fa28c4526899914c9343e046816a99ef4e647d34ccd960205e457a4cc9968605e45874cc79e760be47984cc5a4021554b974cc18992166c2f44bc7800e179a4d4cbd3179e2f2c5388bc68c6b26a419b83b487e30fc431a8894996310bc9f44c91800e1792628c5d130bd312e341932b2da6099a600d50b0e652fd602792d0915348cc454857926b916b6b5a856b0b5920f641e8d1e97e70dc495d986510ea194c920923a97bb190431582252cd52dbe37a93bf0e3e13748ec885716de150c3d282c30cba22ba5b7c4dd23b2215c2a285432866024c08097d72b911d265fa834717e62b9437d87490ae615b466385830ea2237c46e88e310ca47643c085b70b6a06dc5ee8cc51992138490d8b6f082e51725eecbf515ca2fcc3a48573198e160c37d875111c61e042db81b70b6a23748ec88df10ca15b41a384dd277e45a420b8ae716df160c2a293e1114a040425d843f256e212a3a4c3850d121bec7f387490ede1b443698cc716de160c3a888df10b22f746008bdf225e334a600c6fb0b061d4446f885309c24e6c6a584f9036660b25eecbdd225e33225facacb17ea2a725fcd7a91af12fd65f98ae506da272ca3b8cc897e70e3c1c88acb2f2a2ad25f2c70530c52ede191837b22520ecc326950310392e8e26f8b958afe438a5c4c6f12a0250625bcc6412de52dde33f81dd102618c43f9915319b12d3e1b893070a851e962bd84e1277e5ea427c466b8f4a484a2ffc39114fd17e637d92b30b12138465844ab8662539a125c24b29fd003e06a848b001d0b4631b8b088083010445982d086131a045ef42d185a216f42bc85670ae201043959411206e0c244f8873104c2232c8938751071e2b2c5698b7915a1103680182a085a30b442b385eb099219cc2b880410e56504418482610bfe19ac88385f885a30104a0885670ae2173c2dd80410e5640dc5a782d10ce627c485e42d1a06e2e54206853b05a20b3c0ad8dd5095651a4b1081a6969f40dc3958388881b01dc5c48b77172a3a4cbc1840d052e2d3a5cac4332a9663925bbd00b16ed2e260ab95430a76129c219954a96ef1ae4a3f94b32c6a5e0a5a7c2952e35042eb0d90aa80b34a5c5a0404180b2042c2b392e90b76173c90c900b27062e243b2872b19d618dc60d9037052e27c470d8b770081042e02c900b259616ec9dd85b10ace2e545a781a30316056c9ca810b02492d3e1a38f652b82426c5a79077032206946874b9599d63134a4d979b0c6d19e633c86312a192e26a3f94b2969f0dec5528ab112bb16245514847960a2cbc95d8b148ce7455c5d1915712ba162457b461984920e049a1818f180d102e346867288031a1c9ba86b0800f001c02c876d0ae633da02cc00700b21db42648c0080b301645c4876d0b3210042058bb52439102e57a8587160d10062cc85710af210041bd8ae30af2211a200cbf9260a2f7202cc57117121db42cc80592706) (ReplayFast.packedGroup 6 0x129a5c0c04d00a612b44894ae980d201b453cc53f17e925964b28769140f01a4033806b00da58524b2c965009a014c2568a79140e01a40298051009e01b429f8a110a4e1bc45008583207e43c4a9989af0dca2834919861d2a0129e67208a6180a601a4036853f009a16147ac4991893e28c24b2c573009a014c256891300a60134253480d8b5647942d446e580a60144b5846df8d3e2032350c44b0ab20614c214643965e15b45a644c78d022e0439644af8afa4962253cbc11eb908ae1158cf109da479438597e9095e129c1038dd4895f13b436f93fb23ca1c2cbf486a10d5a131c25786431ba9131e14c86e484574fec21991e504561c2cbf48533098e62240414963a7f647941158bf5026a131c65b485b86560c8c5564825a02e3a04bab40bd81de02f2411c75f0d964b3a3d4c33d212a569c88847a78dea278c45d912c8f331744003473fa95a4b2a324c5950ab61b64a6f460da58a55aa2ebd2c51855072e34682b52e8e072c14145258e4615d48e98775098a265c21085248a3f137c21c885a89830e145c744a588965aec14892b487cf214ca1943ad888224f203dc0e501e2133403c807b2966101c7fd43abb262531c922951e86932cac569970f15790ca63878a7914090c5654d8adb15b22a0456b833111090b860d581af01d606fa16fc7230d1226f213ec68125d909d608793ae82a310942dd92fe816302c47a1812d80d201ac1a240b180a2013c7988cc707ce02c409683291e5904b60968f0900660f9c0298f51004609d479b815104fa106420a8f631e9652341a48f3884fb0f9c028804f1e763cc40a4831502020eb479981891e8d09d60cb8f5e825b064c0cf84a51e6d02c6010806b05be3ce40f480b104fa09dc7a383ab000902c6035802105be3ce40f483e700a2013c6638f3b042a3cc40a480531ea2551478480332a563cb409682e10f763d1c13a800501b23e1c05884151ec618347a544a5875a3d1a16fc2e305be3cb47a381a31ebd0f9e7ad850131d10d26028804f1e62331c1a4952b1e590d261718329a85a04b218ac21505f22ba2185c37906f62a52060c049266d02768d381a6800b41940028fd102be0c2ca639067000a3f440cd8f0f030a3edc0cb8f71033a413c04e904d18b21ebc3cc87a90f8203049788cf6853b03acbc440e3862a23fa04ec0051fa2057c185960b22e9001604e905f06160014061c5b31c81001604e800520ce41948348d8d0d71001683381b321f600140c88fb6813b02744b18f92813b027483280051f6e419c0c58f71085e038c78780d71b0606cc18580c3209e43ec0b08d8f03720a7483483290a0214142c0905b2d8e2982194c0f902560c0c3db83790bad0a76832842f061602740718f0f1cd20d24a078f3c81870014412409da0ca00147db906703163dc421780e31e1e035c0198d83036611540618f3d009a0274074969f2c8241a482d89631f2603e4282957f0f76147c041816125e5030e0718f0f000a3edc832830b01863e4cb0195fb021e055c23d90690a02416c247961d0f42208c1fb84c08187038c787808708aa41940028fb720ce062c7b880d71b060c2c07c829d0a0204ac3dd87a301861214b068fc6853b10bc0d9934925e5038e8338da3000b05948328d8306160014071816112c63e4c08085350a7e617cacd8501085e416482d87a70256417c1de947b0f76121441a962481c7001483381a51a1d00168328005234e3e4c0808f0f20ce0c2c0d1904f053a46e4abf400587ce3c3c0b290651b063dc407d89631f2600140718413085e417c92f964b0f2e1ee4194812881c741940b08648800b258c7c98f7101f60f9c82c8f0f011200cc83380e3000a05946c181b3061639a482683a720ae069c252925f2c52417c22a83d712ca1f3c3d087c502da15040dc93a90aee513439f8a3b1e79259602380fb0f5a1ee43c58c75064a04a2252c797094a1ee444e4963a0ca055c1858e410a7e590c217949c87cf3c3c832830b07ce54947c943e7a0ca10ac1e780051b060c2cad685350a7e3dc42808161255a0f9a252d2b10f2d0f9e08080890256520418187b709be3c1c3e184f72b6205ac5ce885481c739a407140059cd20014071c0df01ae034482f8f0f1e7a038c833429d982a1eda002c00520ca0c2c14e905f20ce2c2c2d9906906723e4c08081a11e1e068c82783e708b6259482c43e792b62b8c3c985750f822c4c1b88fa6853b419405a9066800b41946c1830b1cd23dc401a80fb291246643d487af0f82419c0029069132216cc79e905f009a03a4217809f0936416c0718f0f01120f9c0b684550af6147ca43808302ae3e4a071c4711afd00160d98f7101f652243d4879d0f6a1f0483387af006a41946aa905f1b2612940028089011a3c3c79e80e3009a362c0d28eb31fae43ec1078161053a020c219906a894b41946c1830b02da15046c88f3d0b4e129482d80bf065222747c9852112c651246c34329841e0bb419492cb2099364e83285010a2e521c7c94d91a0ca0c2caff80c320b61214b4d4d55a0ca0c2c734842f0692387479e4c159e0e1f0c60a4d0f836643ea60ac0d719ed20964128fb694c34aa479e497785f222760a394508f4f10bc21584250f4d1926185853e8a3f012c10780b1234a41ac20a906520b21924ac544c1b0be41621a4c49d013d03060608f930202)))) (q (q (ReplayFast.packedGroup 6 0x134027806d01620d0c34481eb04b2049495583e9097a0ddc7d190c92072431c7c090152182035420b80f9028a070c10883bd0f1a01943c395a50eee20a422b83db08b2023c1fc8d3d14c90dde1a181eb0d12014c026883b127a12a44e8838f14290d0e0268053139a284a147d50f1389004600680e3009a02c4029828f068240dc41d909f116622b400888ef11fe241ca698938868301a4033806b00da585441d909f127a0e3c483428fa192122c86341eb8d120964035806d31d6192c7d2400d81c6003402680530af212b46ba891283bf43e429d401180a20134154840c801b003450380111226038c49c81df116623fa0efc04d016201a4029806b05da0d0c1958586802300340718053009a50f491384a90896004450385a312cd004602680530952112c0ef89b10c62489c035806d128209644fe98eb0c950036071800d0716489c026805303be18c4254844b00222e245398a2514964eac4f94011809a014c254844b03be489c4d8874b00d20144035806d04b2192c37291e50c5e55e41a089890a761b2c3a087430ae60e14720899f212a0c8c45e400d8716038c0068011142227fc4c2941911ba47640f58fe7070a51dc4e841eb8aea15b44f491a914050046071868904b201b4034804d0162014c008848b21e623ec87b401183d6004212cc021004645bc9ac86eb070e15d4b8c4011804601b41f492ab21be004480e41eb80d201b44e3853b2201004602990ed009a02c4028806b00da192c884861d00210036071804d01620e2c028804f00d601b4253916111c2237c46e889710b20a3c4368809001a29740f5848b1f5a40f417c89c90dca192c4ac8a6a83d7014c028804f258262444e486e514d50036378877f2522038c1c581eb26aa1dfc0298051009e4144316892d14b24b1c006836b04b23eb481e82f913822e841ca837684b30134058805300a2010c02780d509163ea481d92c10292558a0f5c8970e3a038c02680b100a60144021804f00d601b430b83f10c42192c730814912b2239c44a861d21da035424391b70f121e843f0825903d6554a12cc0e3009a02c4029805120761ae4010825726963c44a1d92131e4107ae0298051004201ac5fe81eb151e5e7c12c8f108c3b122c30e903c912b24ac44a49598c666244495c48b221120264048a7290db0e2c8b088dd0efe237c42c869f1272014c02886f110da275c318862d12b24d144954959a71a2962436c05300a2297438a93450c6218b4535428f81c60a3c539886d0662266a147c0e329d20a3c534886d06622652436c6870d3e48844eb428f851e20261c5916111ba1dfc07190370e6625aa147c38b22c2237c42c80e30df21a1c9aa805300a21ae4727954b051d161e847848b2115129e1c58a111426506446e877f0e6640dc4ac42f39406266450940e38b0e202439580e30ee104b6127926281c7129c0968053009a2fb4071412d894e273c071c75b025a24e44898051009e038c19582f310da0e340508906939f202425385790b46489c4b3c91b124f242c982892286ef0ddc4b34809927225042c384a7124e20224e6c83b0951267e4c4970f13ce27544ec8d3b139d26264e689b3137234ec4d54809a4c61da4029804d0cea12a44044927894e161c3b4857900d20144027806b071626241a28991059a56cc4934991932228c4a9989b293232644378875111be21644cf8716932313fc4e649898b0e01a4036853f0ed2014c028804f00d60d141ce89892b661c3c83d49898ed2161c2538927924e15b42d4495f803a008c4fc83289013202449345878b0e1dbc4a04587894e161c4b28579246623744af8989132228042c88923133344844ff49918b26165c5199227238627aa4c4c4a70b0e25942bc923311ba1dfc985895f094e161c4b28579246623743bf89890b2627a4a53873312b1262628084a712ca1d2c2d792271215257e4b284a70b0e257c2bc923311ba448451284a70b0e25944af8579246623748908989094e161c4b285792466237c42c86f92259257e2bc923311ba1dfc4c889230b221ccc4af94a7261627aa4c8c93907ea15e491988df10ca096c48b49658eda26422c3c4a70b0e1db44c8876f0af2014c02889650dca18b43208631133228444d79877287e5b024ccc5790b26489c4cc4965941a29ac2c98597244e291c51c938f13dd161e25389650b0e29a453789950af2495446f88590de244b24d2c6f126a92596253857931d624e44b286310dca264434f89d7133f0cc4195897890db014c026886c92cb014c028862c90db41e42458f3e8b0f1d2cc75849f1441129e253876d009a014c2568913094e21b47208053009a248c58c891b0b02161a436c86d0afa3902436c053009a161eae78f58894f2e045c784a710da161c280806900a6013403685371eb121b6253806900da21b453c8a3c90db129c5c0886d14c228d2436cae9094f25945c7886d1702014c026899f134a2fd42e884a6934b014c0268a3d23b62b942b884a6933f25945c7886d13225e6c48b486d970229ec2c58a2909be29445e085b1009a014c027858b134a10ec2808bf50bbe29cc4cf92551eaa588c4364a5194f629845284bc180d2014c026806d0a763d625c7c91717022e3c2d8806900da29e45e085850b0228f25e0c06d00d216c429b8053009a3d625c7d8f51702248c029804d0ace) (q (ReplayFast.packedGroup 6 0x1403480110af2170c2de85970b22245c4918913128210ecc378efb00a100460268005003a01a4058801f0b620044029804f0a4e17742e78fc31fee49447d8403b803a0014033803b00d3176c2e48bf480cf007c48d403b8d1200742b9800500a6013c3a080e31359007e002801d017a003400f858d003a001401d91110b9e445201dc00d003e00748e488dd0efe00143b784d112824c2c485401f922600742648004803b0034096803b003e15d42b6801d0e960e440338b0b143215fc4c88a2480cf003401d801f0aea01a4036853f1c8204b42b6801d07221d2c029804f10b6019c4c891b10af2160c2938a3280cf2ab43aa8a4a803b1d2c4dd89b3135626e400e8bc2803f04b401d801100d201b400f897900ce269ca1a838512a20de429f90b280cf25e400694771389007e033800d025a1d2c00f83470739007e00f806900760494008806b12fa0e14170406b825a01ac034833b00da0c8c6a74067802200ec1b1890702b200ec0088069003e0494033838705c1019e006860712d600343a58005254e0dbc9fb92410d362394923857900ce274c5924159807600441b1812d001a25e44d39477051d019e033806d0ad2601c26c412d9c82004401d8069000a531c096800d02b21be434d84b1124615fc0214159801a1d2c034801f0ada04940d581a9136e489c2d6412d8dca24c2021d1630e9900ee4a0800d0076543c1c5804306e223dc0968938808700eca878395120d00ee006874b0ee201ac0348345007623dc483893911fe0dec1c897d900862edc1ab82a924f500ee1c78371007625e44e2812d858600863789474802300140088021017b170c2de85c9221d0146029804f135a0e2c1c8895f11fd0086008857902ca00343a5806900ce0144035806d004240d449185a9101a24c491988dd110647644a08547070a26d421c938b121500862bc8165001a05ec483838f017a4904472941912710046002806900ce00440c28085037e17848874011801a1d2c008801d87160d02008c165001a1d2c034806700a601ac0368011124605ec4838021003a0e7488f835d12623d3446e9143017b507c47b4021800a019c03685670ad6154c5e884d8803b014c026804f219e3e7c8618f490a0a123c48d9149122500460b2800d00d2019c026806b00da150481a801106d606440c4818d06b23f847bf90cf1e363d242c5857f2661004600680111c82352c48b4011801a001400e891b17ea24e42ed85cf00221bc485d89411fee30d49e7401d801a001437d84e12bca1324489401181c60562006c01112ca00340088005003a29bc02980510d5218b200ec00d14ee00440028051009a1dc435786a92e8e00840358975003a29940f491be803b1bcc31994cb1345003600680110ed200143578051009a0a941cd812c8023004400e8a06808701440278f9b004740cc17c9076803b010c05e801d30c605ec0e1401d817a001426884c90e4a007c00e802308a605f436b8051009a0e6415240bda84a02f20efc5670c9102f602180bd0ebe070e384812d928224e40e188fe817b001426880430e4a019c00e802300da172c2de92e7025a02f20e1d859120d02f600284d1003a06b405e827100d201ac1a290fa825b1f641c440e380d201b42e181de808715cc3b58cf531d61c94002801d004601ac03684c909a21a24a0484530cde192c35398f6806f19f428f4011940e019c002806d006e136400885750ad65594c7584b100d2390429f804301c604b450b886b13fd04b6033800500da136422a804d016212c49d496c71e49038e0298a4714662914501404380d201b429f8053009e1c1c907852b0af2136c491951105e6010a01bd8eb00d601b4afa80370c9663b40298051208224c201bc005098a014c0268bed00221a1c01b40c1850606947ce403784b215da008c053009a00dc5f6801131d61c94002806900ce007c035806d098a25049b293590d123f9c531812507560e1481a81a8806f00444a0800500ce01b426c98eb0e4a01ac9ac9409099e208c32589b528564ae435340119c82001400884b116321c1c3af8579124600dc021c87d0b6900de8908916802363b4887400d873220ec84f88ac800b038c029804d001a00440e18005006e1d84384812d107612a450889af30b2274201bc053009a273450a883b213e24f41c789d0800b038c006801103860014b48876504ee00dc3b0870900d2014c0288043009a013c0588fa3219240e486380d5082e07ac25d8f81109e00d40a280c10f16435410a98b5210509de034806d0b2a14f48664037a4c611543b285792d22014c02686750952249c500400580220034029804d000a273450a4005801a038c8648053218e105c02680b101aa014481c804f1f46070c0088043004201ac01b94e92a563e0401a814504f212ecad2884d042608447838005202a598c0f482771e3909e602990c7009e3e8c20b804d0162035450490d304f21e84427944d097e3efc65c90d10aa247c452342798d02013c7d18145006a014481c80430f16030410a827923da29a20f5c0d50976212c426879d1e0e5134b318fbf030e3c7201bc02300da4aac80a803707d2430201bc0512072084401b8053218e0134058804f1f46010c1de81eb2a563e020f5c41701aa051403295a5105247c41fc41c380220034071806900a60144021801f0046) (ReplayFast.packedGroup 6 0x4e0c00093590629072e2b68cc4816f168405b8c84837f06fc7208adb159e072cafa9841037e22cc22a833d03da58349ce81cd211e12cc56641ed867a42540e6d47125ca56320e5c1bf1166327c61885351a1a2f320dfc1752e0e328464f8c8d2e0e22cc61886f70ed6326426f871f19ea00045e68c9d17362daa0bacadb11664c2c468885902c75f845594131840e5b5a05bcacd0167160497e40b1aa121cca053c6fd0e3a3e4417791b081470e3c56d409da3ee2c9204dd30d09ed01e69f2843d0a8500ee63e947717c50006000801c803f0a4c141401d870e2e9c720400180025564000809b0b621a5c3918769003a0aec744801f14760804ba3401f8ed216c415d801f1d11007600085b1003a62f200fc7231a250076b778769070e1a5c391824527d60ad41418e891afe01740e5931f03d9000604d85b1070e1a5c03c87690d56000429a93c1276a5abc0ab815b0e1e058400f801d1a2200ec0d3401f848e0b3cbe48282803b02cc05d85350e1e4f04391806d003a00b400f86d31eea0274b188ebb078e55ec7a98918813b14bc2a685aa803f0e1c34b87230cda0c6c3759493242e2e7ca4b83cc803b01b4387872304ee0c7418d86eb242e447cabd400180f21aac3548769013616c400e8001003e028c053809c8147026c03c87690d521aac00e80010076007a04ec3872aaa0fc4c988181125100ee1c3818f27dd007e2d883870076007c9f79931070e02dc0c9819b037e0274c66807f0da6625200fc5b107e215b42d4801f215900ee1c3870f007602043238427125214ac05986e700da081418d403b814e15d41c3803b27de029c0d080a2814f1c3c1c398cd2aaa029a051c0b3016e1c3c1c3809d07da028cc6680a78da662044d640a38e1e15b40cd85ab171613ac13b409d816e55541de819b02c500ee38783871852149c294938b27420f2437384ed04960c6c60392170342028a000c6ab0d521da42d883870d2e1c8c09c95952b2e0cec000803b0356069c2ba873901660274856801f0e1e149c29480a31c920f2490b9605048e4794229866e803f16c4592801e8147293c3878bbf0162616a04ec0b306760e1c2d485ab177e027412286970c3a0a0a04ec5ab0b520fb4b0284eb101a0824018403b8b6204e4aca9597067600041c38697048a301c141818f319a5554a8a95f1101a581200fc03b1fe500062d883870d2e3dd42b686cb0da21bac0d5951507e258140ba80010a561014125401daeaa026c1c3801d1eea1b2c3688d2c803b01e435585b1070e00740a981bf016e0914603401d8e461a5c03c91a7013a028c35586a90ed2026c2d883870356069c2ba8739016e02cc05390ad003a3f341d8801e81631a5ca3095391a2e246413982de814f16a42d581350a360ef41948b9f09d5007600e8fd8813b5e5404d4079813601e4218903680f316c404e838722de08dc03c833b2c0a249415a8079070e50043688697260245bca2f8fe70e465c349c884d9031e1ef405394970506100c12540a7839a04c413f409d80f25e5404e4079870e01e415e80b72721027634b8723048a19bc1c394010da23f9c2b6916f2602029c09883ab013a06840c780b082635c341418493233a08c4b58864a81630aec1d590290c964fe405881310f79029e1c393010b624e9481b409d8da61b2c144827b02a6028c04e409b814e1d2c2d883870d2e1c8c12293eb27de0a7c3ee8d050706026c0048053031e06040e598cd07e2264c250919681371f741c382b527d6525c9f78245013651ec30c82a12aaa46721c1c2b527d6525c122838301364cd214fc387056a4faca4b8245073a0a7c8b985872339029e0538abf0fba526a053c387014e1da4b5e833d056a4fbc0cd90fa814f172cb5f85871696526c3109723162a029c2e446219a0a0924524861d83ce0b7a2e5c387293660f427f8ce50b96348a27fcac909fe2c522e5c8431ab5172662f84ff1a91161e3758fed27d60ad402e89da814f13fc0538c41232631222b4c85116dd154ec708a57199d153612282de8a974ed409c909089ab135443c454783aa5e1a29ec5832f0250fc919453b880e165c28f89630a4d147e2cb822a89df051c939812e8457101c11544bf85920d3225ed7bb0a8d12b637b83272a125f4a002c0050f31129e0028c90890f00145e342df800a0b7a22bc0051ad9092e002824a82ef00140bb4401800a1002206c00518dd001e00280068083001402043c3800a0f0a07ac00501e90576002815c87e300142a543e9800a37da1c1c00507050ef60029374839f00140e740a3800a028a15cc00505710eae002942886ef00149214363800a357a004c0050011031600280c486bb00144a94359800a277a1abc0051ad50d0e0028a22868300144bd433b800a377a18ec00514090bce0028ec685c3001468a42a5800a34ba147c005137909e60028ec284ab001412a4277800a354a12cc005184107ae00284ee83d3001475f41c3800a3af20bec0051d6d05660028eb4825b001474940a5800a0292092c0050a99038e0028e6e817b001491140b1800a3962041c0051c7d01b60028e3c80d700147134069800a3812033c0051bc1014e0028dd480a300146e64031800a00c2027c00501050136333831d2a2900ee1d7801fa0c6417200ecd79212500462b28fe8801b50842da4005803e246c01d801d001a))) (q (ReplayFast.packedGroup 6 0x5ca678421093e1344345844109524ad4bc78b35052a0adc21686d530d504663b78524802f09ec0fd8037162a15041418017093e180426885710d1611e408c86ed0ce2523caa5823505c209dc15693290376584c85990912ace59ecb9142ad8d160a26bfb98a108ad09de2b884d10d160e240cc835d0bda14542d7411988861a2c2b8848109a21dbca6b91c704ee523c36886d30332067c0c6823529ba17b4bfb957b05725da40ab81190061005e300803703f62c5413d828301720f3c210919f002e1dbc2688571238e06642f697f70d161304054828905322f12144c76f238e0dac3458601051243fc14cd11f2a3a479c6a042898e4644fc44887f52b4208e433740178ae2134424f801718562fdc5b08d21220a122487b4017969a005c54b428383f600dc2b88b150c02127c536427b83f6180401b8b150002328cc1940378a8218040fd827b098a110434580370e4615d4292877523a6108469484a916b6264c14c86b5101a10b4b02864b3262289a01bc60103f609ec1558b1508aa0ab42bc8d29084259d405d82891562250c4a38b4d15be2a5c141823d006e312a156c28909be180422a8ab11286251c5a68adf0cf61cbc46988cb169e1fcc8b3866120360e2c1568a97050600dc96b42ad81765f448ce829e85571a2c1d642a1a08a1dd214fc2b5048a319a08fc11f09f109ee582829f162a15044bf81fb04f64aea14fc5410b5625fc0fd8601000215d45588b4b05060cc48119527212d0a0e55881dd152d09ee43988d504f60a0c144983d06f652ba144c60d0bad0a0e9638b4c83b717c49038a432f421c443ea40738e3e01ca0e4d41d2cf605941b588c6806f202c11e836d0586137c2f8871f05560ab4144888d27ce0f641ea88010ff607243f991670faa047cad092a706a60a0c0ed81670f2e1f9c01b877885130ab4155880b0cfe0e9419794d10392204c1ec967c84cf0e941334247943a302c127941d072a111c0b98c1d006107ee58a801d803a2ac4579828900022d3207fc0ff01f61522055c09b1a4900de0fd878e803b007455886010be21c7c01b895509be02ac4fd89f716fa320433f81dd05860dcc11e8247053e4b5cc42826d044207240ed80ad023e1e5c1758c610fce20043fd81672522459c3ea860929a20f543bc878f05fe07ea14fc3730586077426f87f10ffe3fbc173871119c9072611e83730586077433f84df0f161dec3cb87e30506047414f826d0fe21fbc41787ff1fde459c173835329a205a417b81fb0c1207241ea877283f7186c0fd429f83b602b2141c23d06e60b0c0ee867f18c23b5c0b480ac848f18e467241db86e6022421f82468157180401b895509be2ac405581dd200d02ae01b8b75003a18044aa8bab0c6218cc0bc8ba929322d9201bcaf3162a0074558828305122eb45a98037201235941c284df0be21c7c17282d909fa21543ea8bab0c661bdc5b28ba714ae346a01bc2831562007480483db09be19f421c803708c23d1441f403792de25cc01b808903b60d1c20f80db01561e5c3c9878b0f820cbc08f972710be200c17482c702d50a2633e837b27be1cba141cab104d3077480441d78b2e147ca82401d9562180400e8ae30cfa09a46928a4306f61cbc46992912dfe18140ea81d703b60f4c571837b0e5e232c8b391f911a21ffc4698841170e1a345158a2f056a09fc64b824518ce0a0c0548199034a5f3c258966905120e2cb8597292b0e289a144c2c320360d3c120816700261ddc3d787f705123f3c07082ae85135b244b482e884ff0e04b744269803a18042a0809b801200044aa401d813609fc558801d1562339c33d8cfb19c900762d886890ede00742608b7d1016320204dc27f051233744fb89fb09be2ac404d8ce70cf6544c9c6977b313a48fc89088d103b60f6443e88530b6a13e406f811f24c9026e4fb89fb09be00045be867f03ba4f5404d8887111e22441ec83d523f21e0442e87f51a66150c27c8661087e047c08e85b70b6a037c25d9265109e21343bc8f07058a1e3cb15821304d10a2666e84df15620a240008b7d27aa221c94888c119ca17c438f94d923be295c620428999ce137c9c6977b11a2214c42c84f905c61c64672427f89be4c4213dd38d185509de3b786890d61092e11e82c307b6247c892888d110e0e945ce424789be08f41618353102a21cc2a441ff83fe074a004c247162a0e14b3d970116122e9c585857f176a0cf46b9824f0d12091c00485ab20ea2a840008379150d0026585857f086a0024224844d02ca05cc0188f972a75091e1c280010ed239fc5da833d154248dc5434209961e082c55c420792ba2a920e6cb2702eb15fc720416386be01aa05bc0b715ba1da40ba40b7816e1cac98588d110b2058c2bc859f0399058e56d976702c502de568820901661cac98588d110b2091c55997670af2073410380b6848f5f8456d42099c82081e3b6817483db17042dd8006839b2b4c56e93ab159d06fe25988b7108a16d20bac17515ba06fc28081ed039a1dac100c535221d07360f688b300022b6c0df81cd0af24d6422a8fe728120dac3ae89a9159e080419382c115ae4c741ed888d16d907b60f681bf0a0215b42b985a7039907b656d81bf1166072c0e6859b03d908066198c2f199e30da0f6c5010a6a0cf462b41cd837e140445981cd0ae614d43d48e40839b) (q (ReplayFast.packedGroup 6 0x10bc01c93471cd500e60058e970762078c729400b80b617d42f8841b07be3a7c22d8d7d0016063c6f2400b80b617d42f8841b07be002c6db8e9f08b635f40cd8dff01be00e473580491ba2019429a85b12a8257b4192928480cb01246e880df0bea17cc2808b312c463a542d985131d4500e62fa85f100b6106c1ef845b1afa3a7c01c819b1bfd00e62fa85f100b6106c1ef845b1afa3a7c01c80df02c201246e8804700aa063c6f2808d0f961f3c3da80650f1502360dc85b113c9019644e820f2895002e02d85f50be2056c0058ea7083a0f7c03080648017002c74b80b51d3d01866588eaa801717c42fa805b001601841ef40659d2e018622d80579afa068474f400b82b617dc2f880630836105474b8e95014a394c0058dff02ba03cc3f296170fb6387c0f0825f00ad002e0ad80a51ca6002c6ce89350421002e0ad80a51ca610cc0248dd100c20cec8708e6b001638ea030c5f70be603bc6be80611c7619ac0fb406181de35f40248dd100aa133431396a121ae00bc280960705da440c097405b905a209c40c87e90f3a1ecc02d841300c6106c20e8e9b1d2e3a9c0308db700ca03a40778d9d242635f2030c7b500c101960248dd10bee17cc0ad833b21c239acc688e3a80c301246e895c914360bb4191963b1cd5016e0308dff104e1ed40248dd11d36016c6db815b00ca037406f80f7019a394c74b8e3b1bca03d44bb8e6a80cb00e440c8e9b00923744023805500ca083c0468e53043e46b4735408d809237440238055103200e4032820f1d36016c6db815b0fda0d5c74b808d1b3a2ce42198ea7253e03aa046ce9b00b636dc0ad882b0f2e209c4188039011a3a5410980ed120635f2046c5f50be6086a02dc03910323a6c41387b5106201246e8804700aa17dc2fa85f301f21dcc455850100b601940c3808d1b3a394c0438d7d01da085473580f5025a3a5c2128e950437122c1fc42158092374410a89091c760a4c746405b80c237fc41687e100b6037406b80df1ca635f474b80f51cd63a7c0a184712052387a0c3c0491ba222ac280804700aa01940468e53030e0a5c746418780923744ae482fd01d70a5471d408d843e088404640cd81ae061c6be40af83163a7a030ce9b105a1fa40ae882b0f2e206401c80491ba2011c02a80851d2e086c06680f101ca03ac0328e531b3a35f40308219015e38ec70f82570449086e0428e9702be20b43f4815d104e20c401c80491ba2084c74a96711bda3a8a109c819105a01246e8804700aa17cc2f884251da2083c03280d501c2367472992a124da04b41168ea71c7639ac31f8e1e83f3177429f415d809237442f9841b083a105474d8e971d4e3a540af80f30a0e0574b0b8e3b1cd64db470f4049809207e402482ad04363a442f994310a02084c41993c51d2a146474d421380920ab413a8de501f6086c74880390bee17d474d85191d2a012c10942ad9bfe086c748804900aa17cc9e682ad1d3657a49dd85210a3214047518e95082a17f4720883103561f2c2e7805f1d2d0ab674d82ad1d2e16c48a842ad809216cc74d85211d45086e74d81571d56314474f4211876239aa0fcd3cd1b6d078e3578eaa8093012474d41438bee17c417181e2817b08d405e404982ae01240a18e3b061a39ac111821b043e3a9c70f8e53086643841598224828701246b382150422085c0a18e6b1c3e3a9c38785110a320c1c219896c8287085410b808d9cd658d47534049855a023417685f70be6050c71d81f90fc61f9402491a71b6e00d42fa95fb1bca03ec3bb80891afa57ec6ff8db7006a055c02a972b005a06acafb8e91055e3a5c06f841b0ef50abe2179494855b023417685f70be6050c71d81f90fd620a48d385f50a02145c28c8ea31d2a59741fe8e97090a123c6ce947b1706069a046c2ed0bee17cc0a18e3b03f21fac4148d670bea0ab428085170a3202347518e951d4e59741fe84331d2e121424785dd013e3672156c2ed0bee17cc0a18e3b03f21f9402491a71b6e00d42fa8d5d1bca03ec109c777011235f40c9c19b1d3d050e18683131cd63a340a18dff032635746f281570bea17cc1d28e531d5603c411385df1da20d5c9308e951d2e452c6ce4193828637fc1898e8d061a39ac8d38db7006a01542fa85f30a02146474a804b03263a4420a83fb10621dec0668e9f0ba65e220c9c42b02920e947294149844e01a20a1c3131d1a0c341d38e6a81ef037c06e8e971ca6089c1ab408d8bea17cc28085191d2a10641fd40618426085c72983431d4d017e06f93bc80ab01546ff81471ba2052c6db814f1b0239aa02ac05500be39ac0a681491b6e4f346e8405f867a015674d80551ba205146db81971d3d015e0c98d7c80ab0bb402b805500be17dc2fa85f30286367403080f7021e041c6f28db7011a05343bb8e6b0fca0c340fc8e3a80c30bb4030805f0bee17d42f9951708f6140474a83fb10721fa40fc82ae8287018402f85f50be603940a1951708f6140474a83fb10721fa415682af9c760c3473591a7029a36da0a1c06100be050c2fb85f50be600b40128137020e032c6db8485029a39ac186830f1c7607dc3f5882907f23a542128d7b20a50ab62fb85f303ed0a0e2c0843b09c22d3a13dc83d30f109de19781b5076907ee1c7823d06de228a01bc8bb0ad222e200bc60103f62c5434580370ae2) (ReplayFast.packedGroup 6 0xfdc9e28a0b26e22202012cfe3217a012485b80250a0242f400a8f9b0a0a42ac0ad852280470bb400a8f9b2c6a45e40114025802a3e6c7f1804b2c46009202fc2f92142293481940259f7a062c85d401580be00947f18015217a018c2d990b1217642dc0ab82ae80c742dcaa180251fc6012c03190ab015e42c420b80870fa502be85b815700be5aa2025c0df009642c202fd0b702ae017c0128fe3002a42f405785b32b7e42c2057ce4100bf00947f191a71efa052c00a80af0bd6146485590b10b62140420b8063004a3f8c00a90bd00be52ec3e584551062597cb1290a707765daa057d0b7013f173c85d4087804a3f8c0a7814b20ee36047be4063a16e469c043809f00c6121400a90bd0a32173c855848f1e8e51ec5c181ae813f018c2428025002a42f4057972b013e00b4858961b091242aa057c4870bce159c339870929ed027e8d3802500c657ec2e781aa810f00940318015217a42c42f584892a8642aa031c063234e12140128fe3002a42f472085b3216242ec85b842f2aca57ec0d34063a16e121400a90bd1d6214648558489091e42c47a3842f013d012e75880dd01ae03448278f191e8e018c03240498b6642c485d80b5216d009685b8025008b174c85d403983363c62012c29d007201247de8f190112009428c90ab0a02005485e8489008a429c1fb879b2c5501160a9985e80730214858402582a604ec6ae8fbd02a6005485e80250226041c7be829d00720c448f786a1164900e678c802d1e8e00e4b0e8485091e042a01ccf191e8e033caa2802b0f421e7c01c8f0720ee56bca368257267a1ec201cc0350642053401c878b082614da00ac0af008a41dc0758fbd216e171c28b83391efa053497c90ab009658048588039002a0a7478c4039a0ee087c111904f007242fa00ac01516e6429a022c0af02a63ac402280872065011608886cb061a08a45078045316a00acb1e4087810e0bb429090b6810f039c7a380af1d62044407680871e3103b6479921304ae1e843f38c432026549c99e860b038242fc10b81f481d7012405740e7815e039c2e090ba81cf4984057d0b7015e16c4b2140af815e42acaa190b6815f03ac83b90b72c063ef40768f7d1fc6052c0ab80af2a8206e495f87cb0f9e1e748ac9601217e42c421982312bfe013c1d88f4701ce413a075d0b72c063ef40768f7d1fc6052c01a80eb015e06e43e587d10f3a5804b1a90b1217e57fc05f94b504423d1c8198295209d03b659980eb8a2e42da066c18f217502be06f80d701a242c478c95751e8d0236080804701be120a043c19b21750196032868d28d10196a3482451d621b72031c46508e60a42030c22d205209cc235405b94363e6c7f19077029e0c8c0944057a68e170c858841f082e42fc85585132c6901560cb90ba8093061485d4039868642da009c5f30be21064031889b0c79002e74d800b00b636dc00980871bfe01846be80d700ca3a540248dd100aa16c42e181b91d461f2c282932c8017016c009808700ae00e46ce806100163a440d894aa810f015c01c8d9d00163a4400984291ace177404f4057802600e46ce80651d2a01246e8805b1b6e17d42f98485093a3a8c28283fd10521efc45540398bea17dc0248dd100b636dc07c8057008e01846be8087007101960058e910026522c74f40638bea17cc20c83f880c3016c6db80491ba2018441487bf1156004c0058e9108de3a540248dd10a0214149758ea280c3002c748801308de3a54b26802900c23a9c20c80491ba217d42f983fb07f214142428ea30b863702030c01300163a448b6825701de016c6db80491ba22f5c70f80610fbe1ebc50d82e31cd605841a0406180b636dc2fb85f12696528c71d8d851cd5016e74d815b00c2004e0098057806a00cc02b8db680273a5c0468dff01be3a6c0058e910092374402a85f500c63a8c2d980131b6e03e40dc87cb0f9a1f4441887b50fb620dc8b8957f1d2a140402d4013815e004a031ce9b00c616ec74f406380263a6c74f818b1b6e14d474d8e97009237442808513019a3a5202dc3c126d258c42428455297612e40318ea7291a58d402d40139bca004c0448d7d01d61eac3e1808d1bfe01246e88e9700163a4474d842b0cba1b0c74f8475034258c46db8e952912105c06684f700ca141442a8ea323f2459c2dd8543269205bc73583a70d8903ae0468dff009237440808e9701be3a6c02a87cd0f6e55fc28094a8802702346ff80491ba2040402385f70bea1ddc00987cd0f6e1f1c44e808d1bfe01246e881011d2e015432e86c30cbe017c0b5816d2476492c2a1408d80163a4474d842b1d2e01246e8804700aa17dc2fa815f01d6379408081931afa00cc06d80890eee1dcc3c9808d1b3a0394027820f0f0e105cb14969d1d2902360248dd102020232075c00b1d223a6c21580491ba203ac28094a10ba6171c75185051d2a1084b1893690d220604bb040eb809237440058e9102fe36dc07c80351d2e011c2fb85f511561edc3bb8185019a3a5421096310d2206046be9761010e59e46ce40cd8bea17cc9e8408d81aa002c74880491ba2011c02a85f70bea1ddc04687b7090a122c0958e950a024da2046c5f70bea4c8a005c00b1d3500e63bb95808017002c74b842f007237fc0af81f880b739ac0a18e1e8073002c74b80390b9e3a7a01cc00b1d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x64e0c58b40831f03b4579418b8ede332a0a3c49f0eda2c52073d4fb0b22039c0a341878fba00220bfc38f102d05be1bc8c2282c32cb45b18b4c82bb15e41c5836282b72c04afa8b1e82af311cafa8c5482a708f421d871d29a234ac92088dd0cc5045621c84df118e1cbc0b288d311a22104429845f301a13e2087c4eb0061039e37382cf022a0962034c4691131001e00380690b2213a42b397c304864a040e1984129f65bc41ce86690cea054c0ae85310a66177426b815901ce5d044a68981077a5812073c6ad24da08b447586db03a5001e03485e10bb6001c97185d522921644b78815b0d5e13a4a7d810f04b21db4be1839d03f901a62c8806901ce055c25395e90ba205c20abc59104ea17640b840e780d216440a9815680d301a42cc97c3073901a607397970ace05bca7d85912de247d419e867502c213a415182b700d214c461497c303064d4cae094132ba241b2034c0691e9d05be2c880e709d232bc072c0e52cf215820b0c76d0ec5039e0738591094e4b2c11b85332e7a0584bac91f482c3164425385d10d71039e2b397c314825704073415d8b225bc48a484e92dc2149cb4185e282b7164427496e10a4e5a0c25341578ace05c20a9c2752bd2121a0a8c1d52eda518a0a3c70f13e90516161927682870dec550413d8d6a59a48c89130827701b4594412fa9ba49fc359412d90b2477a095c583163d045e00b8d5a822760ec53340f78de215fc26f915f23624de45d1800d074e03da085c369031a0d82083c09f29ed001e00391f4809300c409e851d009103e6b3685e91c8103de5e185fa81eb570445840f387565c32077c6f109be2014bd94097a9e6164c04b40ed8d2a158c222981921521dbc0c68fe8812f112c39385630d22475494794cf262a130c23f8097022e0f8c35d824d04f103ae1288795054503a61678c6481cf574483f40d7a4620e72068c393169900ee01d8cde819f2b942c48ae6803b2cbc00e8b40819b5dac1f284290bc5030e2f6809f0bd502b6c4280ad04d9030638693730a1102fe2b19176815f1db490a40a58eda350204fc1ed19f2029404f85731699029605a809f0b7e170405780a50ace15c42bc80bf15c64c2c46591f9108d02fe9d58cc3257621cc46a873106f62f9a05ac5c10b7e165c02040af8b320102052c567013e17042df80410b322cba04fc5670ae217042df8579013e02940208597015e23743bf87310e5a0dec18440af9656495457c40a586b6027e04f85970b8216fc02085731642029404f85970b8216fc02085730b7a07b42bc84e1253221d4439924111c6504481b975d30ea2b72052c09f0b2e17042df80410ae615c4578409f8ae6180c2b88579013e2b84571866515dd027e9d5988a813b0e244f88014812b536cc1786b8811b1c84aa640878dfa335a036c09d12fd019639384a480c719a4060406186e261d202fc76d198100162ec800480b708aca8240578e42538a02ac71f1f21012e00b8b40809301b41e64047868602942f1404595aa05d42c28ad322922b3201cc001150100960a3808c804702549524015a16e003e00a8f9b004a3df407c81451d5e002c00785b100723f8c0258023233206e43e587cd0f6a1eac45595c91436140426e82c1064a3f9483b87fb2c6a0b9c10e90be8047003c01c8fe3009616c400a8f9b004a3df40a28035008e5924011809f2161008e00780391fc6012c2d880151f3600947be8145082e107c85590bf03721f2c3da88ab2b9214040114039808a003e02480151f3600947be800f00fe02042128433215642ec01c91b9115500e685f90b1002a3e6c0128f7d028a00d43dd80390a060d1483b403981be036c01c8fe2801f0a2c85d80551f7a01248588fe301be00547cd80251efa03e40c78f1900be154402b89ed21f6428414b8f47001e169c242961d0f421eb43dc805a801f00547cd80251efa03e40a285010a2604ac85587bb082e003a02bc049216200547cd80251efa03e40a28035008e05849a48d8d00ae054428090bf215604ac3dd91a5001e083c1108f471672413a02fc0492162030c85e4055804a05940d5802502ca069c7f180251efa012485880df002a3e6c07c8145006a0154280812b0606588c3dd85b3217a144c85580bf065a2e4a02ac0251efa00547cd8eb126920154bd490fb00c24afa02ac0151f363f8c83b83a700bd012600a8f9b004a3df40a2842f00923ef402a80630366069cab28471090a01947a380d1289a51ac35e87a10a021eb463a8323269241da031c42f05163f8a02ac049004a53240d540498a6a14040248055019a3c6202ac455002a3e6c0128f7d01f2051409587bb106a1edc78396631e8e03a485d846d214e4c64242849b07ee42aa024c5350a0200547cd80251efa03e40a2812b0f7620d43d18049085e12c475880cd1e32484c7a3969f084652ac90790ab090a125c1fb90bb214e436c2bb92bd0d0e05ec38795d114a64282024d3010a6a140400a8f9b004a3df407c8145085e14fc0af812b0f6a0c0c0b090771fc645bc2588035008e436c7f3818f1e32035c87d832d0d5a1dec20e90be804b015485b8025009216ec85d40499c8242ec29a8fe3002a3e6c0c58fbd020200940ad8151215615e40a38501270a1edc3dd81a11e0e1f0c41a8f190112256cad8948102d611543428541047a15dc8b7958b214e) (ReplayFast.packedGroup 6 0xe40008379152d015e04c8011070a015c9da8331027241c202bc33100ad02660008039008a552404c809b015600444f28ff50e7a3fc2055c039008a552404c809b2e660dfc7ee409b80225ccc09c819d00224ed4848409980225ccc02b8139276a41c202bc0111fa627947ef4039866200e42a091b1001200e40228331236208cc5674039808a08cc01c83790de2015c04d868f0131026e12b801106622b5c18a81dd299618c4a4c833d073a57448028fd5326207c204cc03906620114119837900ae2b4c2b686f10dd60264c118ad90d3654c4378892f0e9a2b342bc8b5902f902661988ab32ba2342c40f405786621f741c2807d2cf61a3c3758009191e33cc40f4039808a08cc01c83310002026a022c3310002015c02280991502026e3ee8a8b23622a1a04cd47700ad011602b8045066202ac1bc8099159e46c404d40ab871e4a4a04dc6f1066251dc38b8ad3117223142b6912710a21e0c49789c3159a2acc8a48ad10b0645a4919849881331bc43ee9795001246c438b8c8f2e75015e04c8b4700ae02ac56f409980022a5c1bc80990dd62f743c8870b0e1a07545918ac929e244ba02bc0990136075402b91be81371bcc04d978680af0cc437985f300022a5c11e82c30e421a3c1bc872b0c62191c38a80571176450c3fe835305ce05940ea9519162a137c8e88b2f0c862c8c872973703d50116000833107520ebc0228a97013202ac56f82c32e1e5344564881130461ffc42c8b4705ce1bcc0a840abaf2a13fa04cc001152e2d043c28adf0fba012c03e404587520cc4008809902ea160c2c2947729ce1a6c055807d0ada1f7402240ab802202ac3ee8b17165232944bf40ab95a22b6432096f4808b011456840998de20ea4a0c8c3d11bd01f603e80991952329c0558cab00220cc400086890ed22db409781dd201a279481040ab86621bc40008b6d02de2214a658ad90c6252646ee93e70137200c462912c8133000400880991516026c69f83310de21c5c45c9795224e0734c3b8c5a81370264595837906621bc438b888511761ff44a7836681335e5404c8399070a2cda04cc5c9013501f603e8b27101618c404c80ab29324b346a2817f1a9102ae1b982c32b1a31749f39585254d026603e8b27101618c43c281dd0cfe0d1cbc6863304660aa466c8d47231901f60008a8a809f570401d94d1058620443ff93e7167a2b040bc8b0c80772ab46718aa0802300442b9876f116603d200ecacd199a2ada008cba700fa15cc00e876f015617b40c5804f2b1617a41c2836b000200ec0088aad014602648ca87490b2e02e204cc01d0ede013c00087230d12056404c9752817331fc0a98cde80fb013c3b7801d0ae602ac2f48579070a00ec008818b00fa51dca138ace80fb00440c58aa9153a333c550404f8ede00742b980ab0bd217b41c280010076062c2b7804f15f6067c05c80cd2016145c2f485ed2016144c03e808101461b4c36580ed02320a641ce4119929a0c6419e40ed955a49fc7b482272b660e747b58adb15261e1459e40cd8ede00742b980ab0bda1a542f480110a82062c08c8288809f00ec3b7856f0d96062c2b9801d015617a42bc85ed070a0004008854114da0464bfb80b90b5e14cc289804f0c8a0c541c7947728322aa4555812d11bd02ae2b9818b0ede066453681b3070a00ec0558aef153a08cc56540ab833215cc00e818b0ede1a24a2f9194807700440c5804a803b1dbc00e83850ae659ec07a401d80021344008854103161cac01d801d015500ee26484d1096200440c5803b01da03346498c7d1b5e321a066c18b002212c406684d1099200ec07686f118ee15ccc1786cb0e3e1dbc2f8818f15c62a745b384df0662532c84488850c620a04616418f831e4c9c641418f8b161a7c13d925517962da447083312b462124442863109224dcc56c40ed98fe32d4644827b192900ee2b9981906d6132426884b10022062c1c7803b155a03b40c7815396f632fc33f869f02a5063e0c78b8504f62dfa0c7c24b03f633b2076ccdf151e07ec67e403b899213440c580ed151e51dc0c9803a81db062cc1785730ede03b4a3b9327153903b61c78ae301da5b940fd8be881db51dc5aa40cd8ae64d4a008c011070a2e9a008c76f00020334008818b164e1a2459780ed19522db45e786f12442532a076c18b002200043b78ba706d62c24593818f155a2e5c076880b032f18c4a8e418f80222cbca3b8aa482b31a2435b40ed82b2334a066c57330320dac0c584d100222c242648001070a03340ac80ed1a8630645cc824b195505665568b971a7e092c65440ed81da2d5c5e781fb17d503b63789477225a329c5b68bfb1181033666a8bdf18f251dc669401183161dbc2b2818f01da00040cb868926a6019400896f1019a505c09780470fba06842f381592e3e066ca3b833128b2421a0acc4510cea1b4c003853302b2080c9709271026e07fc01840478bd2178ca47954b02be011a008c5650ede063c00885c3221d066e56d8b01163e3c5c58840118b2203b43a485650ede1a24000818b0e460044061958b00ee28dc8ca40118aca6064344876f030606640cd801083431dbc89181830e89066eb9f9194832f000453e87dd15361dbc0768a9d2ea207ec54f419397a607ec5f7418f8aca60641b58193031e00043ee818b12aa2a5c56f824b1561)) (q (ReplayFast.packedGroup 6 0x4c4c437885310ea4904060850100221da429a868900ae1c7c000812f1a3a355ca19980905860b7405b8103870a403a060c50100221da429a868900ae00048c28119071604bc68e94d1286632d408d83851cfe3deca4f400980264c4c22a80570e3e000400480c10e1a2de46ad40c180261c7c22a9313001221bc02b84e11ac25e5465d82c32eed002602b80c110ea49044378057007231cc6b082c1254e602400481a68183000408c8d5a80330064556407d802e309200cc019153a02ac00186f500264c4c437885310ca216455097e10f4901c600b8355180500665568575003226fc375869508aa02ac00180130af61bd4038899d13422f64b878c03182e00dc437887f1a6644f2038c57500671bac26740199552000c00980170a021da42ba80110401004e01c8013003215d40e68c190ed250244ee839b17a90066009803900fa006401c87691831006600985010072004400c868928be30445ef8b090a6a01c200cc1cd0027030437585010072004402b8013259e4d648b795f30a6a068c0d2819d1f823e147928c0901123db2009c76900722cba001c0ab000600640198013018300e45954013802615d44df84e10df6160c0d7915f26f206ac42a804db09a474a009c6fb0b0614040008749262610e4438887323f24d7c3f98c6910f6196c326869b00262e8c08c85b507520e8c9298ba508b609aa019c01900061bac05586fb0b0614041c7875111ba476401984e125321d249c5836b009a30ec0f0404d80021bec2c1838f0ea223748a18aad31922e12019c03916121bec0558583071e1d4446e9143003214040d8401980061bac34780ab0b06140402b80190e9215d44df803311be219442c804d27da5f845fc404d80722c2405585830006140400c87490aea26fc01988dd23b2138437d858327c2072c5ca800d28ba486c0db84170976213c42587b90f82150cab9843f02022274303816a80671d2c0c594188033160c3a58019030e00cc270929910e6062c6344033803200e4584401988aa015c375868f0b06000401c80ef182e237c08c92331825004e000803900122c245c28c9509c20dbc00c4003809a2ab405585830df6078ca99803309c2004c001850925320fbc439812b18d100ce2c180010df654cc01c8bcf16ae30445dc838f047a05bc3a888df11ba219442c91432f02477c1a6863118261b1c0604003815601340f18aad03d600cc001801390a221a445c8c6902065e02001c4e10df6160c000945d0a1614341f7812b0ea231a447088df11ca1e0494887f310b21e0cbc087170c6a004c19a81290b720384001412b871e040c5d7853d2add04a64108750806700040198b5482070e3c095403386de2f2a001c41907ba000c09487bb234a25144a59791131d000e0018101298a4f22009c337066a106438e81b713160e9c1d8875111be00cc3dd8129113a040ca5c801324ed00ce8d28945006609944a541eb89c21bec2c19379039621543d241e3955a1bec3a5850100220e140c384dd03c61d242ba83f103662e5401c8aa483c700e455291b117860e9c5ca41e18df6160c3a888dd23b2237c4328853114a198432c91b30f49013605586fb0b061c740008039009a07841b682c3071e4bbc3a888dd22866324547891509c22c220f0c0ab009a00e400480571929074e07d98350245072e431886523b2237c452865900dd013637d85830e96140401c80110e4613740e587490d2a15d40e68ba3001a4de40d984b110aa4c941e7928b08ee48942d285350099073601c807c8397137437d8583000200e403e843900aa333c5d192531aa234ec89a800d26f22a3c1d4845908b60b6c32d852c837316a47fc41b1871e2ab41b689cb319200045c641af992a015c5e541ab9792015c64441a797b2015c65d41a19a6e015c60641518c221854323973682331bac347811882572ebc0668bd2809f015c68e8b85192a17bc11e8b7729a10116ada8bc8807300e402287dd15361da4459803a808b00e402b876902a200043ee856d15263e5456d940926b20e6c02740398022390401c8b4b008a2ac201cc12b00721f7400080111c8205442c2916111ba450c0cf8a7d153607ec9cf8a9d02ca16b20cfc0571526534456d4039802239045828b0100722a7a0cdcb0115262bbc0fd8ada82a3066c0a8818a83370e2c2b6940882a30e141c587dd02a22cdcae3415187162cdc0a841939562015c5a5412b8ada064c2258689025607aa0c9c7690395063e0c681ea82571f74095818bab8e054602b8150825702ac2b691490fba00040c58057031e2d2c02b81650ada45243ee8b1f02560de437d875111ba450c9998ada831f2e345d58b71183e2e120c5c165015615b48a487dd000229f45568ab10316160c551418ba83223748a1939f153505663b887070ecd054e580805b168505460518b4a81c70bcc39d817b0a9e038a09cc581223104b62f9935080e717cc34e807282332de4a5e93f481eb17cc34d8f1e81db1c2c5bc40cd8c6218cc14040b98e3a449c9d987d4806f15ec01b40ab8022390202bc0111c82011602280110662015c05585750ed242549da85352c1a3f7428095f5036e4e7484785b321361a24b4886b71f4a590c2898297262e3e648458f43221a3de2055c057008a0cc43b4909881371a541d64099a81e3c4a02bc045259a0cf2022c04500ae) (q (ReplayFast.packedGroup 6 0x26e3b682c306ea1c6c2ca807d0113193c629407d85860dd4a6083a11196197c8b3834d07161d9202ac0791c8200ec26e807d0eda01542ca93830e6a13742808c6d0be61bfc1d086811a4e30fa02ac2c306ea1c6c2788c5d0e622344465980923f231b4c028055188d01f601d82c306ea13742788c730df6098c364407989ba01e439a8ac480f300ec1ba873111a2214ca19811d264a137408f8ed50e360b0c42c88650a0216c429a86f527265e04b9884e30a1a197c327800b1dca107419981ef0bee06940ce8d891c1602248da403b80762a6a039c70930c501c605f880e80ab1db4a72404f80021db4038804f00aa1d7c3848bf080e302942cc807300f22c1c571809b00e201f204dc5790b2a4c14584407d959e1db43af870930b22ae203cc07300fa01c403c407d814a16643b685790b2a027c03e8ae527562c5a03ec6f5221e170c35c86790d6d01e603980a50b321db43af86cb0e12313402b804480e702942cc876d163e2c44577930b11a201cc9c1875f00e22d0c3848adb30160b2456240738af216549828b2a80e31db490c4057a616234442c8853197a4dac99297d50c620f3c64d8ac080ab1db490c804f800216645908b13014a2bc43b685790b2a027c596910f263a402ca3f85c3245e2cfa022cc1b15c500ce0eb91e5080e165c6ac401980020272009c68b06ba0e64085400f80021344a7a95910026003c0618199119e27c4859400f9a821a2c268801323a6626c00c82b725165bb4a8e959100660e640008389001d00e656c8cc9158500ce3b092492e421b2c31286152af5004e8e9989b0025003e4f8800e8033350415b82e1116616ba009cd41056e16bc17040118ace5ec2006c001165a2cbc56998451579000e5a6800180060004549800100ae29f2004c32f2ee1000e0018aa100ae2c42001c019002263d400980030aea0034556800900725024019838b1a66492ca684039aec62b6a019c76902b500260068aad003200440198b4b0c2e0de4c7a84df0afe00240bf9233058e0b1447088df11ba225c76a91d9022601e2019c01900260034556801131ea000c2ba83790066045c2bf8039228a013c00898f5022e000c000804503161d4a022c8e111ba4a448ec8d33008900e62bf8aad06f2355c0ee8039228a2b6201cc575000200e40088723070a42e480882a10b55013e1c290b9002200e404d85aa808b322464f8d311ee500ce5568001137e00cc0228b7901da1c340d0941518a901166b08ad905860152019c0010dde2de45a1400d802615d400c801131ea1a54001800100ae003402286ef0de600cc03e8b79184d00ce00985750066004c02787690a49013e0018013002263d400c86950aea015c00680450dde004400187692aae443c2bc85350a2e3ec4181945b153d011602788bb23b2215c6998c8b079e15d48e98044809f1c5c038804f03265ed4ae040718e2618c402b84df1a664ea443784b11f4a01c2027c455008a015c26f804f133a2684038887f2279013e02b8aa30ed257d2022c057153d003626f91b10cca1bc42bf8055172a4de4006814f10aa22e425880df19165edc27c8713079e106c07e8121044648943d789832349004e009801980722a9401c80571655004e00997950031004e00980450156013c0c58bc2809f01140c9404d8de61c5a022c0111c82000c0228b1f00ae2a8a022c019002610e426f97b50a8621d492080450e120004445838b033e2ab2022c0570ed257d49728a9e803302ac00984df000200642bf97b310e6238c022805704d250545609233023231b2022c0ab0032004c556857f1786029c66780ef1779006605580130006004400c8bc5067a2ab43b4804504ba48b2022d2e50e0e57d49078a71176615e45f7817924d2011401c8011249e34d49ac4019802602ac134805709be1c7c0018019167a0de43b480150022015c34284df0e3e000401c811926b234d40268157187231b411e8072809b2d0c9e38811254e02da00cc68906f2015c0008d5b18e61bac08c8d610be64f1c380881127724a9c0ea81a702a224f200bc38f1595004e0948a9c801315fc52f40038156000c00980190012005c02680570af600040278b85199e2dea027c501002202ac0018019002e1da429a868900020024300812f06f2077408180ab0006004c00c800903ba0de400b804f0a0200443b48535009a1a240008601025e015c2bd900f034606440d2819d03ba3ed47858f6f1f9202240da878530d2074a027c0570ed2013428080110a6a1a240008601025e15eca04874707160dac1c2804f199e40b480f404d8d1200043008769025e015c28080110aea14d480f81dd1525005e00480170025002602b8013000200240608ce5009a0de45d5404d8026002406080570aea356c4df8cbb058604acacc8d610be6138438f8d230fae04e442e804d1a1104ae02b84e10e3e1404000801116f21e4429a86ef0e1a075477293b918e5030602b800101821c145bc8b3c81831404008876900ae030429a84e10e3e04a42ba89dd26b2502465a8d5707160b0c77286ff103504a602b8aee8183000454786eb259e2dea004c0570026000422a8009151e2eac927838502322dc45d282c302590026009931310ea4904437885308aa015c38f837900121da40608129249e0e1405b82c329a24a9c1c597ab189e6024636412988aa) (ReplayFast.packedGroup 6 0xdec552814327620dec1b58a9d23560594ba540e787160e44a768a9881170dec04540d386f60df453e93b106d60bcc0bd82550a9e102a063c0a319750286985936b11a262ac5474099ac4e0002046c14b0f2e1eb463a948902021e5c3c987b90f82031c44e816b02da1c0c27082c1011a25249a7408f866607649614033899200ca040d14111a6234446587f30ffe459c04794d080ff4b1c9a691de80f3168cb138725016e2b2c262877505364b22024c9e311ba0dd4a29923d227501163b681de805b05e49f14001828239040168a410002042c089810301fa4d040774001805a290402280010072012419580788093012403ccadb16022cac5f98b1080931bdcc2c8ad3267e2b3a01ccab715662af421d8b4f09be2ae2000d5c100720cf40168a410282000403c80bf0092143c8484079867a1a2c03c835d280d01e6345845502821c942a58a27049e0bd400980991e81012619e8a410eae050439280bf2122152c2898a270d4a1aac5ae80a11f96412c7fe861300f100b60008045028239042d3802d024a0cf4ae098cb274614d473a8e790092045c57b92fd15c90126ae08e41009201fc58092fd15dd01fe37a80b114fe12b453e40498216040c07780c109ba5e72016c1570e4a00a400e80010282169c0228e41005a2b6c55980b30dea0cac56597e101624ae42b588c315024e043c084b10b6900b63928029000205040168ac50e6a1374588402d805200742d38e4130b202cc37a8ab51142061c53f4029822e2aec58f8ad1071a0dc4bad93f11512207445d8d132b3d0006022803902821d9c00086cb0db61b6402a8c4d028200a4085810301da0cac1c690cb0e7e4202014c01d29fa0504720872500522b6c07380b315a632b4565402982fe2b145a1838d07ea43142089369081e4474014802d005e01fc040911300920834069417fb0b202cc55a8283195a2af2022c039028239042bc8767000201546268581003900e63b287610e0e050402a81412492390401c8c4d003a14d41fa90f32d4e52948809215096601120a0c7250eda05fc45987650ec215e42ca81411a32062c168801d02ae530c6908cea83171db4459876503da43420c4c5d3008106060bc876d23c105e61cc814180aa05fc3b685b10e121c1c36d9749283605040c08179031a060c0c495c11eca3d0c7ee8c711e2905e6b3c931b12990156720805502f21c2453f87090dde042c56281878e66234442c95c10e2d05e60c3805502f21c2436d94050e761d743ac91110af62af20c3c7070a690156383853507321c2438386db0316061c3b281790e0a1b6c392824f2e92506ca0381832a2a1a8c970805483170504a0d4187830e1d7436d9406830f1d5c384885b11610606384833c82ff1db48c141798e0e045c38487070db65d241b587311576234442c97e1163d047637888d111be4dec3974115a6ee2b8a073c4e1095e21bc4328c6328ba258493540e581ce001a047c23d0d060dec133992280f70b04bf74059964a06e202acfaf22161414877402380b2008c597856700b2008c59794f315e616442748b05011e14c4a7d91f52e6e18ec2f480e5030201547934059811e2c54299859704562d1c02c863b1696452459784df0b2e17a4023807b054a10045798d77168101665a5859704562d1c379808f000614cc29885d101e62a5c60086310c660162011c023162a137c001857115e64c2c468885309ee0f6c5a085330a621a1c2064023960a2c54001808f169614042d880230af2171c28b85c528b644847fb8fb1220a22ec06f8303202e13ba011cb05011e14c408a863b0bd2441488a848d1ebe008c1884115960a2c5426f800315e64eac98588d110a613dc1e7863b220a4654246947b1ebd023e2e181150b86173c2ed8b151286251c00185330a6214042d88b2f02e254a48fa914902ca2e0c57997372ee62ac4340817b038644547af90e71f122b7c0e0858f07a204740f78877011e1de208ac5dd0b9e176c0018b152e0a2bcc34085dd0b9e12c408a930b23560dac4698165035a210405497ce82b3046400a408984320222000c00102b10586000816081a30004068416f80024b620adc0010615055e0008bf082a30004301414f8002504a09cc00124f904c600091ca825f00044f8412d8002328a095c00125a904a6000893e823f000449d411980021dc208bc0011641044e0008b0282170004563410380022d2207ec001165903be0008b1281db000456e40d980022d12061c001071103060008aae817f00042bb40ab80022bc2053c001152902760008b3e81370004376408981b24a1a033c06704a6073c1b4844f08a20b54018407980024f0437681d10cd901569028f5e807700ec161837509ba015437a807d013601e4044409b8ca6197c1d040898e3662fc1a9864f22d501f6161871b11be237493b877f19fd01e603e80550dea00ec16183750112530446888592e625c8c02a803b06ea0b0c03c8e410dea026c0b2808909ba0e8432a85f30a025b2c8e485790ace070cbd6855b0aba311436c813081131c6c26e80888137015437a803b05860dd438d84dd011201f402a86f500760b0c1ba84dd29820e8446888cb0cbe21648b3834d2e62157cbcd972280fb015437a80791c8200ec161837509ba1db404d809d00fa15e46a68636813b00ec26e80550dea0dd4161871b0111)))) (q (q (ReplayFast.packedGroup 6 0x1f4552402f805601845698b2b0d3e1bc4c13402b80c204fc2bc870f001a007c39394f309d2070c2b38243250231aca7d86690136054c09a802b02fe00bc30981e503ce0d14029819b21d61a0c378838b255e570c9b7402fa342412c23e402b8cea00ac01793f90c1609ba0bfc4e90e4e31ac30597ae82a719d4387852f0a5214c496f9523318d04fe0a984e9001a007c2b3928129f6059409f8adb1a022b320a9cad3056204960248aa480c30034be1806081ef19040e240e98d02031ec1e8ae680c32a94b3d838100a6450446888590416341c8968b2a801b1d2c720800d0e52018402d88d311964a4489380c705da1c3c16680f7024a2c240a9813b23d20e2ca02824f283a014c0b98aa50eea2b9c48f8b270d0e0a3cbd7820501d20794b8b4153a4660d9a092ce41001a016c46591f9018e15fcbd391cc81ef0bb4265923304120d9c9c4820b1a0d031e7208061001a016c4688859018e2af4bf08b2a818f016c46591270afe48ccc3b820911f223f407b8ac480db2ca47708abc80c300348fe8e4109d2016c465912700c2451c036839130ee3b84c0a8579153e12b40a9406d9196449c55b892f158901860bd800c80b7007c398400d801a052c46e400d9c82007c3a5805b024a003403691f70e62232c8b3806115a622fc566400d8e9657443a9800c80b739043a5872700b60e3c0638acd08961f640bac1190031031e3a5892f018d016e00f91e9302a1cc4465916700b605ae5668a9f28ee2c0202dc4e90b3a451c02d816515b2507c555414b803e3bfa092c125003e0ac45948143a3d61cc2092c01f0afe3bfc09988dd31dd04561058b1c81cf1cc446591f915ea2be4279827d086a287457040d385da60fc10440b785da1bc48f491c106ce082432686590391003e3b6951d0c62166400f9203079e003a022ca93008a2a2400f86f50e62234442c912d14f901160298a97008a007c05b865115261cc446888cb10b247e4bf08a7f150e5ed489540b780a62a5c022801f0b32390439788d110b22a4c54398472fc22a14a328a7e80a7007c05b80d315061a0407380531516476c21c8a850e5e04940a188cb1522449c37c91e9304e17fc54081c9150d014e0698a830d0202dc3a5801f00a639042b397c329f62a0453e8165071e219a073c0d3150602dc00f8a8f258e232c8b38115150a476c0738a8b1c82159cbe194fb150229f40b2838f2665045605b874b022a2a2c02984e92502390208ac115151e02dc0ba814b00662a420a5ca93286e29f2069c0b7003e034c54297db1516052c2bc817527ae4c5454883ef02d62a3c96388d3112e6244549416b816e034c54297db1516052c0ba93d715221a6c37c8691304e0eb4540414b816e034c54297db151604540a18a910df24e245434143994a02da092c69b194a2a4208ac0b7003e2ff454792c7022a232c34d9127152261dc8fb8a7e81a702dc00f80e71c8253cc0694115803e5b2c54940e78e96007c02980d3917e2a2a05bca8901a602dc54540d394fa1d2c0298e4101a62a0c2b58a8913c22a040bd98d700ce2a141c5869f09562a4a069ca89150e1bec3a5801f2f361cdc54593c31196014c54291671c82635c2c985671502601c1c7982702ca0d4205bd79b150d02861c7804880a72a5c0298a7f0bfe29f4543904915020b0437e801f0e62234c46888cb11ae134c42087ff224e1e0c26d807b30ee41f48ad93a309ea16cc326865908ba2a0a029c01f0b6205648fe80c2808b007c5458045016e2a2400486d109b62a1c39888d110a613dc1e78a9300a602845414053888a15ac2d8853521661a2c0c78fa0801302dc54480531502007c53e82c300124e5c0b28a93101e44bc11c8c0f1175002605b8a89008a002438480d30716334454280b31505034e0298a8114fa02dc54487a7152502de25b80088113451c0b28ce88013034c53f8053008a007c47488ed1502530c16480b709d232b454186810e6e234c46888cb11ae21043ff91670f065e8c25f81650482451c53e8a87150a0c8ca378009098e0f5c8ae80890765034e2cf80b794fe014c5408a8909e22a1a029c17b02f24f8ca0e83990b420002022ce41241a16543b680452ece05942aa8a7f251e014c5bd808bb0b22b2a029d76714fe007c34080b711b25e8a00fc08b00a64ec41b583c306f62ab400f812502964ec4c1e824906d60594073816b1539014e00f8125276260f41bd8aad00a61bc408a8bda80a70dec00f812523b62a7a00fc143024a4ec4c1e80d306f62ee46b1801f17d61a7c53a907c803f0494069837b02862ee41c8958d155a052c9d8836b003e30440bf9441180a00cc609401f9a0a1ca400f80532301007e349824905a654ec0f3801f1f5505fe069837b276260f46b18c1126d62c220b5c68123b63cd49fe91ed09b6257455581d7153d04969d8836b2cf60492096c12d16290496092837b1789052e1b5837d06f64ec4069816b024a05fc5a88119155a2f845ef8be70de215fc89c8165268644dc1e182cd0716336c0a5417f824a04640458e4106f6034c552837b2616232c89393b106d60614b6f838b02fd06169d8824906d60cf40c3838b07460e7c1b28fdd030a42620c3c37b2616232c893817f8ea62ac20b5d3b106f60df4c1e8a7c829732e45f18bb10cf635c20a1c36b2cf64ec2092c37b06fa29f49d8983d01a6) (q (ReplayFast.packedGroup 6 0xad481b8d1914764abc06b8b4280ab1a7c08197c3163e0984a90404d803e040a01bc103003e01cc562986302f22b6c0a0838b2e0e2c7c0819165162100bebf580d8801700bc720800b01fa015408b804d05da040c0778037225e0302026c04d02ad0156081804d02ae00bc02a8e410b46003400580fd01de137c699886f01821ffc02680ed001603f438f82c306da0cc49f980d9009a03b4161982312ae02749f380a680ab01ac026c0c1005e002c077805501fa3904392807d0da21b9c026952f072e040c2bc94050662029c0ad807700fe27940889595063e0184112809d078a154c0ee80ab203e403c34593d30cea625a03fc8b5072e54bc36887251ffe19dc371851b0796545c5ae8e2c809b002c07e80ef09be1c7c085832300fe0134081407f82160c8c03e86d1001603f407784df005e015438f8e410e4a15e42be857b0ece003408b8103067a058c3ba979d017e39ea03ec07d0af200b203ec00b01fa03bc26f871f02060cc403e810b009b0cf4026882480fb00bc00580fd01de040c1988055072e0b34367940500c2026a03bc4b124d24ea405584c50019018616682a70d0e137c112941b02ca1514437885310b2322cbee8718809b01343ad8103066200bc077800b01fa137c38f810b00020cf4bce85a30a6a39d2026c103066203bc00580fd09be1c7c45a810b067a3a14bce400b801600bc0818e41009a54bc76085a10b3e03040068117274644bc0558d0311850136005804d154e045a026c02f020603bc08597e11172140426e85350206042c37b832b01820cf41608a54801703bc026811700c2040c37a84dd01da1c84060814f058644bc45d88af1142030c005406180c2013408b406180c200342d0806baece055a030c02f1c82040c05584b30b0203bc0ab85b5037e1c2443f898d01b1013625b8156805f0504017839901d900be1a3806102ad007654e91db1549003657a8b01009a00bc089806b0af200740068b04803b0074089952f156e5f9402d406b805e2c047208113009a0074488890d00d62c1400f805b11a2232c46a885310b247e43c097e10b6a16dc55b80df036a0e5c166940514822a1457c8a9f0d06322c89593ab225a33ec20d866124ca1b04110808e80d700bc089800d009b044c57b805b11a22164580912f153d007654f8113003e1cc44688859160200741988719009a18c4a4c8afe80c31db4459402f960200bc2688ae100c22bdc37a806a80c3044c2cc802b160900be089801f15ea2c040308b05093e166457b86f500ee00bc57095510c6202ba03bcb050b322bdc57a849f1602044c038807330c62b84365805680c301840898b0100561bc457b910715f21c9c0358ae1101e111411c90a500db0aa400f80a904e20114341977d0e6501ae089930b11a221648968a9e80c32c040278b050de201ac31886b9009e2c140898b0100562bdc8838af90b6201842b386f10226441c57c806b0c6241bc488890d101e2b84985906121fa23441108bff01c2216494683372e6101ae089801f2aa101860278b0502262c040158af7220e2be437885d10b8a01843188cbd18022b849d38a8480c3044c0158b0115ee441c57c96f12c3601dc00f97590aba156498c86d10db218a457f807f15fa1a1c09e8610805f14040898af9260a15e4339875f02f21c2400e402b801a00ac003802f00c201ac0418af480d700340158007005e018400f88bf156e511c54f4061803e323c55e8af90dfa1a7c043984526de2a2c0748ad2805f00340158007003e0184017980100d900be030802b003e00bc0358ab930023b82035c6f90be6007c3a5871d09be1cc446888cb24ee449c15f91e91dc20e2cae8824f06d205948d582ab15690186019800c805f00ac5618b0f288e2aaa015c02f001a14ec035801f00561cc44659167224e12145a186f100c201f41c794ef1555018629d82ab01a500be015801f00c200bc45f8afe805f00ac0419823005d024668b810e80fb2b6429d8acc80d70034015801f0e3a17cc37c806b00fa2b3c26f873111a62344465889724ee449c15f91e9071602dc5658acf09be1be42f9871d003e1cc4468927723560414469868101ea02440e3885312022414bdd83d109ed02de2cb870f09865d3498a80c907de188c0f98317063e05541a28137045e5ebc0bb407d803e050c166869b0df217cc015801f0e3a0e2c03e873708721a0446888cb113e216411c836902ca46ac550912d162101f6166940500a61ccc46591f92f4e1214017802b0d0e0aac49e986d15c5018600f802b117e185c2a0807d283a0594073402f801a00bc030806b016d0186017838f003e374c066402f805e018456640cd801a04d429d802f019a2c3a09ac06102d50336015801f0e62232c893838f23d2003429d916730ea15e4468885309be61cca2b8aec816f2bf429d8b3a8107007c45f407d803e22fc5668aff00d71be432b4061803e00ac03092c71196449c1058d072ff204e2030c01f117e2bf2017c00d003e14ec0308ad7005e1cc2030c00d0a76007c963867b11a6232c9488897224e018456c84c915b6033430288a908825162030c00d0a76007c963802f9196449c017838b059a165c38784c901361b3c035808306d24f4c0c185e50a22155a017c02b0a8202dc8f48b42805700ac0308ad32d720ac4006802f15f214ec59486f923d2) (ReplayFast.packedGroup 6 0x61f4081402f8586030200dc02f0006040c378801a805f045c077885902060194001871d09ba5e049f9802e80fb1a2c1d6824680630f8401840658216055c03f809d01de01f408b84dd00ca030203ec0ef00fe02740ab810b00060e44060806509b6137c07e97c31c824e8c51f80ab001a19f45af91af3029019600186fd0e3a35bc03288dd008a1a3403e407f8d0e01fa042c861001901fe085810302ae5f8c03ec003072241f4444869f001a24f4225812b0016000c1c8888923d203440b0803301b101e62a085ab2229004e1278012804f09340134077803e0472038d5ab00f101ae39280ea80c719d403140698702038a033c3992379009e0138c1c80cb17c48444061a80621cc94c40578b6e503443f97a907cd015626f84af0019014e02981028007002c0014045808a029a002c00520e5011e0298035000e150498588cb224e01540068047009a31ea02ac0072616232c8fc80351fee16c426485e9220a15e42cb80df24564eac98292992c46139c7d8919916663e22026c57901f2179c26480230ce500d688780350bba1ae4318948f0b8e51fc0af804d003e00540cc959315de015460080f30089015637786f129ee2bca026c03508aa0134887815f0bba1ae40cc9195037a0ef404a40358366001c154801f002a065402b80550e6e10e47c488cb11ae47e43c180ff07720edc0a6838b0282014c198910f032a3e2401a8343010a066488b9105232a3ca420f842b01b604840a487ab253e410a02bc01f002a134407881bb0332564ca7a80bd2a950156577801f055206cc02d88d70f060ee41988a9c80830674020405380a62d2c00f8b1f0b9a2cac02a828711ba1dfc985932b15de2e445494055963e173459585670e4e635c22597ad15b6028c0b28cb326c62a4c8c08b3c80a700ac5a540478b16495201fc17923c100de3b68381002900462a080070eda04b437898d7001a1a7c2b381e902f6019c1c591c111ba1dfc00884ab018100463998044801f082c06c4009800e007c3b68b2f0012003434f800f2d9600ac339400f8d061a040638a8a801300243418681151625c45734009800e1db4597800900562c5a004c01f0e5e234442c92892e61001e0038037001e0044029800d007e2c1c5848047162a618c039804f0db205e455c82a9056a0024a698ace808f1a0434f858d008d00fe01f8053001a001c007803700224c2c465912700aa2c5c02b806116461a7c92a91c10af20e2c1b1982715a10186c31807302f2313202bc6ef0de2618c5914055a616234442c88530d0e1c6c37a84dd278642bc365805527262a94c318ab080ab3bdc0c48eec807f00fc029800d000e004401b800f01362c6c5938b0d27862d040398056807f003c029800d000e00dc02a930b26d6623c46986311082347c25886b10d1a2a2401f8aa280ab014c0068007001e00dc0088b0716124c2c46988cb112e449c8dd91c9161e2f9458a4053800e004401b800f2ea22c2458b8cbd26d618c494b8b26809b007c00a4047803e5b2a003c037008e001c02940478b320132003c591000e16642b3817d0486039402380f725c253340158022806f003c008800b000603f4ba8803701825f0ca3b80ec80a7026c2b380e4806f045c0058003001a05bc34f91c911c2237c46e886510b200dc029868d0d0e029c04e85f124ba03b4105810b01de1bc438e805480a700dc08b800b000600348e488e11092237434f843702de1c9c38e84d500a602742f8867d067e08e4337844f0812002c001871d0be2472446e88df10b2219437889a50c521c3408580ef00ab13749f6973105e222ba029c00b00061a7c39394e919de1904258849107de18a431686cb051a183c02e866e806f045c0058003001a472446f886502de00da00bc3f504b603ba007c011001e002c00180ab01fa1a2c268844529e63ee4c4c872700ca045c1e7800d02de472446f8865002e0274a74803781de55b406c40178016000c8e488e1252254746a082710c625e94053400f8022005c573800f006e01360158b2e806f2cbc268868b002200dc026800d0ce616bc9b48f031aea0bd46a0404d962e0044378978f0c6210b402680532e0a15e43898b091172137489388510172142c3a8923304b60bec59483ef223e2af2029d2092f1e08d41bb404d816a01042e98ef1132d00de01b857123a500de58b8b2f001a472446f8859032e5e02007cae709a216c4b838141014a485414b863126ae007c01b804d00a61c14a748107001e2c9a029c00d162e1bd4318891d12422ca4a5283f50d3a187c7a890ed066a0cdc06a841b24cd013605284d102821a2c14b9357001a007c90a86312e0e437c7a59203091a122c59390e921ba53a404f88c8806f003458b83cf26d2480c6ba8b270af253a45948a5b16120fd40344017802e1a2c2688563088a3ee400f818f0029005e00b8af330c601cc0bc808b1569005eba88037001a005c4659127239200ac5724017806e007c00a86f126562a0c1c0801715962eec54e4037801a1a7c37884d10d163ee4a3d94f331324da46ba85790e9a23743bf87330176014a008c10316560044577868b00e21344a7980651696013458f800d050e163446f88dd10ca1dfc9638b3d29d22d0c50f8b1080232cac01b804d002a2d2c081868108aa1c9c008800d086e1a7c02a8adb0146066c3a7868d0472))) (q (ReplayFast.packedGroup 6 0x3c02295c1076a06dc1d98ac504ee0ad4122868d0e4a0b0c47c88fd0e5e234c46888410ffe00bcbc3800d03aa08640448893050a510c55e8ab5015212d4be6402f805e1214001801f0e5e23443ff8029157602641c58a9905864d9c0b2800f008a0d1c15a87250fb22b14bc381d500c64c8401c402f8006007c39788d10ffe00a455d809907162a64161936702ca003c02282b50e4a1f642cc8e410af215f455e8ac502e25e1c0ea806280532a640018ac5225e052c45d4023b04e1a7c12280848033000c00f98452e1e2d2a007c019001e095c1a381748033000c0078e41003e006455087312eb6232c54c91f900460e6c25b962700aa2a92011c00f00322a8412b8347000639040618aad003e1cc446888592eb62a6455185352e622ab437a839b2ece42742bc83a700ad006612b8003001e39048a0808103ba5d6c46888cb23f2459ca68838b0032006c88d85790046589c2cf800d005234ccc118b0c8053608c5934023b0462c3459e8e8b163500661c58725068e000c55c80012c4e00ec014400f801e1db4001868304ae007c2cc8007009e005402082a9006a017c006802f270615e45468b1129a622cc55c400f8006095c1a3800f001a1b7c0a38018801f003c019800300a61ccc468970f003e008c564803d16462c540a3870d04060ffc2a0898d002a0ddc020804c8047003c019800300a61ccc4659167224e234442c88d325220d1c00f838f30ea229c0b298d500460d24bf68b16804700ccc4385790006014cbcd853930465264c398b1b0c6247cc067400f8006014c39988cb22ce003c12b8b47005e0e3c00688a702ca00ac58e910731aa2ca2007c2570c2e00bc00680032a7a08f400f84c9007a00fc00a8b1500862bcc9d580470af206740208023001d010e2208d410ae2564c77d806c807f000ca9e8146805f000c022975b047a1ccc46988cb0d061b7c0178b472dd600f60a38006805f1db4003937111662b0a012caad0037006c5a1802500862b6c01f876d004a010c56d803f02f200bc2bc85f3000601148a088cb23f22344432885311a61fcc341801f1c8204c4032800d2c4e334458f803d16561bfc9828b110d8e22941a588cd277e13e43308093011a0b74056406595b615e449b89331092000c00b8b2b06b2167c9d18b1f116e2bba00bc68329aa005c9b84043804a00bc00180452282232c341823d058600f42d1859f001a5bac595403d800601148a088d1163e602c588402f800601148a088cb22ce00b456d94d12eb60e2c88d8ac4804b000c02291411196459c89386831696014cc6491ed2466390456d838b0af20d8cc67401b80360cc400180452282234442c87ff10a6007c38d8b0f0e2e5a1c35f86c10e320f3c0ed82e70c622cec0ea803c80370cc400180450de602c2005c00b0005005e21d823f0476139c27284bc801f000c2f5800b8056051a001c0030e3a019408186f1001e0094017941d0416059406c85f300165f0c07e80c101de137c15580ab02125d12005c02f0036000c08186f1004a005c3a6800b00220582017c00302061bc400b801b005e4702012c00302061bc400b801b23820094017c38f01d90096001801702061bc400d874d025605748e0401b80ca006c076941d02ca23748ec91fd00fa03f4055974501dd006e00d801700fd006e0078165005e02ac00d800302a203bc26f802511ba47642a1816702d203bc26f8541005e02ac012810311be2164470889711ba003c03282ed00061c74094811f0af204ac8fb93150ae203641f791d327e6188c1f583cf059607d41df877c805f040c077816511be003c00186f100ca1c74017914701fa137c8fb80d90be60514060402f8206000c0068a2d1c820544007973501f900960b288df0cba00bc01280aa805f003c21b8439001a451c07e402581de003c00181030de203041618d39003752dc07e4017801e0194001869f0d3600348fb80d8801f03bc0328003002e1a6c06c94990c62003c0b2941d01da195408b81030e3a00bc8e84017822e000c0818065003600340b791c911be005c06c870d131a03ba00bc003022e006c00691c911be21940b780170205006e00781170006040c378806505da047c00d80ab01de021c0458e410b0601bc02194bf11be12d44328859277e5cc4bc082230049022e007816531a9021e077801b0156000c08186f1001603f406891348037006c04e811702060194005800301de021c07e80d12566237c42c8e8b23be0362043c0ef003602740078165022e000c08186f10e4e021c46f93090e99021e081806510b25e048ef863101b2508c74585790dd1006e08b80030206002c00d80971c8201bc46f88592f0218c408c978e8037045c08180ef09ba180422a800f00061bc403282ed0e3a002c07e80d1256617e446f83ef10a6219442c850b2e625e040808d690c6210643db914f0f561fb406c977707e60f7c27d82d71435003e00d800f11be216408b810300ca5fb406c80030d3603b403fc00302061bc47f580c08037040c005801b002205ec08c85351f81006e08b800f003623748ec806501fa54d421c807d0155006e08b81030016000c068858300223902007c00300ca006c076807f2466003a03fc003022e4724006800b01a2160cc6b8e40803700bc00d807f0006045c8e4800d001603442258727068e1f64097407f8006) (q (ReplayFast.packedGroup 6 0xdc5584009800a2ab400580110006001c004801d001a03142649405000a2ab437880070d1a002c001801f07165be41ca8a99186a604a004c00b307a001a002c0070d1a002c12487290006007c00282cd00260e04682983d280a05641c5805306620024264828f002a5be41d982a904fe1ad40f3863100524d348124015800a004c001801f000e002c1c08159028e0052004c0050026001c00580210006007c1c0815900a6002400a800d010618ea009c00b059a5f1400340058002538419e80070016000c00f8381002a00140ac400f87020562000c00b000e102c15a802d0732019c2518000800f002c001801f008a1ccc46888cb0ffe449c0038aad004a003ca708ac5058251bc9f381d5167a1a1c320966b0c2624f436586d31b76017431586292ed2118c4ed963100a22d2c149801308ce05cc1f4400f800e0094105800a800f002c007801b0416003c003804500061ccc46888592b7a44b2007c003008a1ccc4688859001e5f8454c400f8006011439988cb000e2ac400591fd283a2a940b297c100562a8a003c003008a1ccc46888590d06002c00f800f1c8200640068007016644bcb98890f153a57045528ec12745001e00c80450016008c551839911e223d40068003001e390400581790e66232c8fc88d3000e007c3b38001148215e4552801704162aaa011c0190016006c013820b00010066001804500161ccc46880190046006c30b80272c4e045400184ad1575009e1cc800a8047001c0388aa28033002c0bc885910ca1bd48979731064257047ff83972a5e049c668857924362a92007c1810017001c0018a9b15b60cc40058ad10dea003c0588044801f001c007400b800e003c001800715b6002c56f805b11a22a6c00d801915a6290425b838b06022aca00cc003000e002c56f85991c82016c46591f900e200346998ace801f2b3c0038a9b15b60cc4001801f0e62234442987ff10b244b4b4387190d820f3c31882e72aba0754be38ad68017000c003800f000e2b6c3788a9b0662000c0118e41003216342c4800d0016112c39380b10fb2011200cc003000e2a6c56d80231c8200645674023a25e160c42c807680431a34034893c8033001c001910715a601dca9988651566096c74583ef15b201d41fa800c801f00ac568400b800600245694007801e009c00c80070046000c0058147040e0084029400f804e00640038023001e00bc0a38003071e5ae402480611549003e013800f008a519c0068027000e008c0018147071e020c092402f80062bcc0508a9c804f006408c80068033000c01380231656003c02287250032007c552839b12ae344c594981b0de618c4a318eff1175009e0188007005e00643ad8027001e011412280030eda3904006843b003e15e477f88bb0e4a2d3c35f82b51a26495cc0d947b0c620a7ca49868d004e0034384872500d6032c18895971f1a261c2598a9d28c62bba018c02f0b4600c426f84e1160d00c6017800f008a15e40018725169e10d43ec402faece0062003c019116600c40078045005e000c00f8007117e3ba4006403180462cbc01780190006007c38d8ab1162a012c161873109be014c46893f3304900be00c802300662ac41618003003e3904597873111a200c4017800f008a1c6c01a8a57162a137c9f998ce806b091488a80790d1a0ad424a40339c82000c00f838f02662a94161804928ea1be409d40319df600be001801f002a39040118019001e01140c881a50346067401786cd0dc237146f98e171b2a03ec0db81b52b6251f43cb81330f5a048c39888cb017e012c8fc8d33001a338446d8033177e00c40484033a14616a4781402f8006007c00a819d0346069401181911c82003c01790a30b5201647e28f2b1f1606dc07d947d02663bfc5918ab1117644bc5a5402f9c82008c0078045000602fc02d802b162a232c59784df23f212bc449800c804700640078045021a003c02288a10046000c2a0802f1c82014c003814700430b0c00f838f004100be011800f008a1a34001824510c200340178af30d024c2c46988d110821ffc8ae80a9053e0754bc38b4a805f0e3c2c280488047006400780450d1a00bc0198023155900ce7208003003e1cc446a87812ece15e42d085b5001a12c425994a7153900be00780450d1a006403980530047000c55886f1004500a6001801f258e1cdc5754019801e000c00f8029071a0b243988ce911a2232c3ff80190a8200d400f9167247609049f8881d071a0c8c8ad807b28de0ecc06e80fb043205b43fc87c88033000c00f801900524fc440e838d005e000c0148033006b616455640338052000c007838d27e220741648ce9003e1cc44659167247608e43298661048200cc2d888d10ffe234c4208807008a0c8c8ad827700f651bc76e83b30366075410c82a90d3212b401c8aef006a5f3201cc11b02ca02a405f81a8806b03742d984b526060c14a2140338006007c39888d10ffe234c4208045154a2474490832322b609dc03d946f0766037407d81d504320aa4a3e816d0d321f14573878b096a117a017d5c107660aa40278e4080330064014c003153200a456489e100562aea014ca990586003c0228003003e00a455d80990716091415a8ac5005e194c340834d156a204434c87ff0a8d00be0148abb0b3239040018a9901320e2c4f1881d003e) (ReplayFast.packedGroup 0 0x1801f0016001c002800f00260002002c005000e002c001801f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38277 : (runProg 6 (evenMask 217) (s38277,get4 s38277 0) p38277).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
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
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h44 h46 h58 h64 h78 h79 h87 h90 h96 h106 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u87 Z2836 87) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38277 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3568,(R Z7511 u64 64),(R u1 Z4 1)⟩,⟨(R u87 Z948 87),Z4520,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1802,(R (R Z5380 u90 90) u106 106),Z1802,Z1802⟩,⟨Z2560,Z6310,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z173 68),Z3761,Z7702,(R u68 Z173 68)⟩,⟨Z1123,(R (R Z4907 u15 15) u79 79),Z1123,Z1123⟩,⟨Z1975,Z5531,Z1975,Z1975⟩,⟨(R u53 Z2761 53),Z6521,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4065 u15 15) u79 79),(R (R Z7836 u44 44) u64 64),(R u1 Z398 1)⟩,⟨Z1363,(R (R (R Z5009 u15 15) u79 79) u124 124),Z1363,Z1363⟩,⟨Z2189,(R Z5744 u124 124),Z2189,Z2189⟩,⟨(R u57 Z3014 57),(R Z6706 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4270 u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u78 Z1534 78),Z5146,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2406,Z5994,Z2406,Z2406⟩,⟨Z3337,(R Z7144 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,(R (R Z7560 u44 44) u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R Z4572 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),(R Z5402 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2635,Z6362,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z214 65),Z3803,(R Z7740 u64 64),(R u65 Z214 65)⟩,⟨(R (R u87 Z1178 87) u119 119),(R (R (R (R Z4942 u15 15) u79 79) u90 90) u106 106),(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨Z2016,Z5557,Z2016,Z2016⟩,⟨(R u120 Z2897 120),(R Z6554 u46 46),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4091 u15 15) u79 79),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1394,(R (R Z5027 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2234,(R Z5782 u106 106),Z2234,Z2234⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6868 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4311 u90 90),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1608 32),Z5177,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2441,Z6070,Z2441,Z2441⟩,⟨Z3385,Z7262,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3675,(R (R Z7626 u44 44) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1043 53),Z4624,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1900 117),Z5453,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2693 120),Z6418,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3862,(R Z7775 u64 64),(R (R Z302 u15 15) u23 23)⟩,⟨(R u57 Z1239 57),(R (R Z4960 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2056 u56 56),Z5661,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2922 57),(R Z6610 u44 44),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4116 u15 15) u79 79),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1444 u90 90) u124 124),(R (R Z5046 u15 15) u79 79),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨Z2295,Z5826,Z2295,Z2295⟩,⟨Z3205,(R Z6988 u46 46),Z3205,Z3205⟩⟩,⟨⟨Z811,Z4352,Z811,Z811⟩,⟨(R u65 Z1689 65),(R (R Z5324 u90 90) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2484,Z6162,Z2484,Z2484⟩,⟨Z3441,(R (R Z7391 u44 44) u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3716,(R (R Z7678 u44 44) u46 46),(R u4 Z156 4)⟩,⟨Z1090,Z4690,Z1090,Z1090⟩,⟨(R Z1949 u46 46),Z5488,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2735 53),Z6486,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3884,(R (R Z7808 u44 44) u46 46),(R u4 Z353 4)⟩,⟨Z1300,(R (R Z4991 u15 15) u79 79),Z1300,Z1300⟩,⟨(R u57 Z2095 57),Z5697,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2941 121),(R Z6670 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4158,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1495,(R Z5087 u90 90),Z1495,Z1495⟩,⟨Z2347,(R Z5867 u124 124),Z2347,Z2347⟩,⟨(R Z3259 u119 119),(R Z7035 u64 64),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z887,(R Z4410 u124 124),Z887,Z887⟩,⟨Z1744,(R Z5356 u90 90),Z1744,Z1744⟩,⟨Z2500,Z6234,Z2500,Z2500⟩,⟨Z3495,(R Z7449 u46 46),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3575,(R Z7518 u46 46),(R u1 Z10 1)⟩,⟨Z958,Z4530,Z958,Z958⟩,⟨Z1813,(R (R Z5387 u90 90) u124 124),Z1813,Z1813⟩,⟨(R Z2585 u58 58),Z6326,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u1 Z180 1),Z3776,(R Z7714 u46 46),(R u1 Z180 1)⟩,⟨Z1127,(R (R Z4912 u15 15) u79 79),Z1127,Z1127⟩,⟨Z1982,(R Z5539 u124 124),Z1982,Z1982⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6531 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4074 u15 15) u79 79),(R Z7842 u64 64),(R u65 Z418 65)⟩,⟨Z1372,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1372,Z1372⟩,⟨(R Z2210 u44 44),(R Z5751 u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3038 121),(R Z6730 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4276 u90 90) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5157,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2413,(R Z6009 u44 44),Z2413,Z2413⟩,⟨Z3352,(R (R Z7169 u46 46) u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,Z7576,(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R Z4584 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1857 68),(R (R Z5416 u90 90) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2660 u119 119),Z6378,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨Z228,Z3823,(R Z7750 u46 46),Z228⟩,⟨Z1182,(R (R (R Z4946 u15 15) u79 79) u90 90),Z1182,Z1182⟩,⟨(R Z2026 u119 119),(R Z5563 u124 124),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u120 Z2902 120),Z6562,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4098 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1399 32),(R (R Z5031 u15 15) u79 79),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2238,Z5794,Z2238,Z2238⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6880 u46 46) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4322,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1614 32),Z5186,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2450 u79 79),(R Z6086 u46 46),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3412,(R Z7277 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3684,(R Z7639 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4638 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1909 117),Z5463,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2705 120),Z6438,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u87 Z323 87),Z3868,(R Z7786 u64 64),(R u87 Z323 87)⟩,⟨(R u57 Z1248 57),(R (R Z4965 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2064 120),(R (R Z5669 u106 106) u124 124),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z6626 u64 64),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4120 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1450,(R (R (R Z5054 u15 15) u79 79) u124 124),Z1450,Z1450⟩,⟨(R Z2320 u46 46),(R Z5836 u124 124),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3209,(R Z7005 u46 46),Z3209,Z3209⟩⟩,⟨⟨Z833,Z4364,Z833,Z833⟩,⟨(R u65 Z1700 65),(R Z5329 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2488,Z6174,Z2488,Z2488⟩,⟨Z3447,(R Z7406 u44 44),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3722,(R Z7686 u64 64),(R u68 Z161 68)⟩,⟨Z1099,(R Z4700 u124 124),Z1099,Z1099⟩,⟨Z1957,(R Z5496 u124 124),Z1957,Z1957⟩,⟨(R u117 Z2740 117),(R Z6492 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4049 u15 15) u79 79),(R Z7816 u64 64),(R u68 Z367 68)⟩,⟨(R Z1311 u58 58),(R (R Z4995 u15 15) u79 79),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u121 Z2121 121),(R Z5709 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2945 121),(R Z6678 u44 44),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z619,(R Z4178 u124 124),Z619,Z619⟩,⟨Z1499,(R Z5105 u106 106),Z1499,Z1499⟩,⟨Z2382,Z5954,Z2382,Z2382⟩,⟨(R u120 Z3292 120),Z7071,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R Z911 u90 90),Z4472,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1762 u106 106),(R (R Z5363 u90 90) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2504,Z6258,Z2504,Z2504⟩,⟨Z3505,(R Z7457 u46 46),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R Z7527 u46 46),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),(R Z4544 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1817,(R Z5391 u90 90),Z1817,Z1817⟩,⟨Z2608,Z6338,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z192 1),Z3783,(R (R Z7723 u44 44) u46 46),(R u1 Z192 1)⟩,⟨(R u87 Z1158 87),(R (R Z4916 u15 15) u79 79),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1998,(R Z5544 u106 106),Z1998,Z1998⟩,⟨(R u117 Z2785 117),Z6537,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4079 u15 15) u79 79),(R (R Z7847 u44 44) u64 64),(R u65 Z427 65)⟩,⟨Z1378,(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),Z1378,Z1378⟩,⟨Z2219,(R (R Z5758 u106 106) u124 124),Z2219,Z2219⟩,⟨Z3061,Z6831,Z3061,Z3061⟩⟩,⟨⟨(R u78 Z688 78),(R Z4290 u90 90),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1560 32),Z5164,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2428,Z6022,Z2428,Z2428⟩,⟨Z3359,(R Z7226 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R Z7587 u64 64),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R Z4588 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1863 68),Z5422,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2666,Z6390,Z2666,Z2666⟩⟩,⟨⟨(R Z254 u14 14),Z3837,(R Z7758 u64 64),(R Z254 u14 14)⟩,⟨(R u87 Z1209 87),(R (R (R Z4951 u15 15) u79 79) u90 90),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2030,Z5570,Z2030,Z2030⟩,⟨(R u120 (R Z2906 u119 119) 120),(R Z6568 u64 64),(R u120 (R Z2906 u119 119) 120),(R u120 (R Z2906 u119 119) 120)⟩⟩,⟨⟨Z522,(R (R Z4104 u15 15) u79 79),Z522,Z522⟩,⟨(R u32 Z1407 32),(R (R Z5036 u15 15) u79 79),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2273,Z5806,Z2273,Z2273⟩,⟨(R (R (R Z3181 u46 46) u58 58) u64 64),(R Z6916 u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4330 u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1623 32),(R Z5315 u90 90),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2454,Z6110,Z2454,Z2454⟩,⟨Z3418,(R (R Z7289 u46 46) u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3692,Z7654,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4668,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u117 Z1917 117),(R Z5472 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2724 53),Z6450,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3876,(R (R Z7793 u46 46) u64 64),(R u4 Z339 4)⟩,⟨(R u121 Z1277 121),(R (R Z4970 u15 15) u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2070 120),Z5680,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2933 121),Z6642,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4132,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1471,(R Z5076 u90 90),Z1471,Z1471⟩,⟨Z2325,Z5842,Z2325,Z2325⟩,⟨(R Z3234 u64 64),(R Z7021 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4380,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1717,(R Z5333 u90 90),Z1717,Z1717⟩,⟨Z2492,Z6193,Z2492,Z2492⟩,⟨Z3472,(R Z7433 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3738,(R Z7692 u44 44),(R u68 Z165 68)⟩,⟨Z1105,(R Z4722 u124 124),Z1105,Z1105⟩,⟨Z1965,(R Z5506 u124 124),Z1965,Z1965⟩,⟨(R u117 Z2749 117),Z6502,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4057 u15 15) u79 79) u90 90),(R Z7824 u44 44),(R u68 Z377 68)⟩,⟨Z1344,(R (R Z5000 u15 15) u79 79),Z1344,Z1344⟩,⟨(R u121 Z2128 121),Z5723,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3000 57),(R (R Z6688 u44 44) u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4186,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1504 32),(R Z5112 u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u78 Z2389 78),Z5970,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7117 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R Z916 u90 90),(R Z4502 u124 124),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1771,(R Z5368 u90 90),Z1771,Z1771⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6286,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3530,(R (R Z7479 u44 44) u46 46),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R Z7547 u44 44),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R Z4560 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),(R Z5396 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2621,Z6350,Z2621,Z2621⟩⟩,⟨⟨(R u65 Z207 65),Z3791,(R (R Z7729 u46 46) u64 64),(R u65 Z207 65)⟩,⟨(R u87 Z1167 87),(R (R (R Z4937 u15 15) u79 79) u90 90),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2008,Z5551,Z2008,Z2008⟩,⟨(R u117 Z2789 117),Z6546,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z436,(R (R Z4086 u15 15) u79 79),Z436,Z436⟩,⟨Z1390,(R (R Z5022 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2224,(R Z5769 u106 106),Z2224,Z2224⟩,⟨(R (R (R Z3078 u44 44) u58 58) u64 64),(R Z6847 u64 64),(R (R (R Z3078 u44 44) u58 58) u64 64),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4306 u90 90),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u87 Z1594 87),Z5171,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2433,Z6050,Z2433,Z2433⟩,⟨Z3376,(R Z7247 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3649,(R Z7604 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,Z4604,Z1023,Z1023⟩,⟨(R u53 Z1879 53),(R Z5428 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2680,Z6406,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z269 78),Z3858,(R Z7763 u46 46),(R u78 Z269 78)⟩,⟨(R u120 (R u87 Z1218 87) 120),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u120 (R u87 Z1218 87) 120),(R u120 (R u87 Z1218 87) 120)⟩,⟨Z2052,Z5580,Z2052,Z2052⟩,⟨(R u120 (R Z2910 u119 119) 120),(R Z6582 u44 44),(R u120 (R Z2910 u119 119) 120),(R u120 (R Z2910 u119 119) 120)⟩⟩,⟨⟨(R Z540 u79 79),(R (R (R Z4112 u15 15) u79 79) u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1418,(R (R Z5041 u15 15) u79 79),Z1418,Z1418⟩,⟨(R (R Z2291 u106 106) u124 124),Z5817,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3196,(R Z6958 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4340,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5319 u90 90),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6130,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3425,(R Z7349 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3710,(R Z7666 u64 64),(R u4 Z152 4)⟩,⟨Z1081,Z4676,Z1081,Z1081⟩,⟨Z1936,Z5481,Z1936,Z1936⟩,⟨(R u53 Z2728 53),Z6462,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3880,(R Z7798 u44 44),(R u4 Z346 4)⟩,⟨Z1293,(R (R Z4974 u15 15) u79 79),Z1293,Z1293⟩,⟨Z2078,Z5688,Z2078,Z2078⟩,⟨(R u121 Z2937 121),(R Z6654 u44 44),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4148,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1476,(R Z5081 u90 90),Z1476,Z1476⟩,⟨Z2342,Z5856,Z2342,Z2342⟩,⟨Z3244,(R Z7028 u44 44),Z3244,Z3244⟩⟩,⟨⟨Z875,Z4392,Z875,Z875⟩,⟨Z1726,(R Z5339 u90 90),Z1726,Z1726⟩,⟨Z2496,(R Z6214 u44 44),Z2496,Z2496⟩,⟨Z3488,(R Z7439 u44 44),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3756,Z7698,(R u68 Z169 68)⟩,⟨Z1116,Z4730,Z1116,Z1116⟩,⟨Z1971,Z5524,Z1971,Z1971⟩,⟨Z2753,(R Z6515 u44 44),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4061 u15 15) u79 79),(R Z7831 u64 64),(R u1 Z389 1)⟩,⟨Z1349,(R (R Z5004 u15 15) u79 79),Z1349,Z1349⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5736,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3010 57),(R (R Z6698 u46 46) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4256 u90 90),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1511 32),Z5131,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2401,Z5985,Z2401,Z2401⟩,⟨Z3321,(R Z7127 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z941,Z4510,Z941,Z941⟩,⟨Z1788,(R (R Z5373 u90 90) u106 106),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6302,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3550,(R Z7487 u64 64),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,Z7512,(R u1 Z5 1)⟩,⟨Z952,Z4524,Z952,Z952⟩,⟨Z1803,(R (R Z5381 u90 90) u106 106),Z1803,Z1803⟩,⟨Z2576,Z6314,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z174 68),Z3762,(R Z7704 u64 64),(R u68 Z174 68)⟩,⟨Z1124,(R (R Z4909 u15 15) u79 79),Z1124,Z1124⟩,⟨Z1976,(R Z5532 u106 106),Z1976,Z1976⟩,⟨(R u53 Z2762 53),Z6526,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4066 u15 15) u79 79),(R Z7837 u46 46),(R u1 Z401 1)⟩,⟨Z1364,(R (R Z5010 u15 15) u79 79),Z1364,Z1364⟩,⟨Z2202,Z5745,Z2202,Z2202⟩,⟨(R u57 Z3015 57),(R Z6708 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4271 u90 90),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1535,(R Z5150 u106 106),Z1535,Z1535⟩,⟨Z2407,Z5998,Z2407,Z2407⟩,⟨Z3339,(R Z7153 u44 44),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R Z7561 u46 46),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R (R Z4578 u106 106) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1851 68),(R Z5406 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2639,Z6366,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z218 65),Z3805,(R Z7743 u44 44),(R u65 Z218 65)⟩,⟨(R (R u87 Z1179 87) u119 119),(R (R (R Z4943 u15 15) u79 79) u90 90),(R (R u87 Z1179 87) u119 119),(R (R u87 Z1179 87) u119 119)⟩,⟨Z2018,Z5558,Z2018,Z2018⟩,⟨(R u120 Z2899 120),Z6557,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4092 u15 15) u79 79),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u32 Z1395 32),(R (R Z5028 u15 15) u79 79),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2235,(R (R Z5787 u106 106) u124 124),Z2235,Z2235⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6874 u44 44) u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4312 u90 90),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1609 32),Z5182,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2444,Z6074,Z2444,Z2444⟩,⟨Z3386,(R Z7264 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z88,Z3677,(R (R Z7629 u46 46) u64 64),Z88⟩,⟨(R Z1044 u23 23),Z4626,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u117 Z1903 117),Z5457,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2698 120),Z6422,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R Z303 u15 15),Z3863,(R Z7778 u46 46),(R Z303 u15 15)⟩,⟨(R u57 Z1242 57),(R (R Z4961 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2058,Z5662,Z2058,Z2058⟩,⟨(R u57 Z2926 57),(R Z6614 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z546,(R (R Z4117 u15 15) u79 79),Z546,Z546⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R (R Z5048 u15 15) u79 79) u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2316 u46 46),Z5827,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3206,(R Z6991 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u1 Z814 1),(R Z4358 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z5325 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2485,(R Z6166 u64 64),Z2485,Z2485⟩,⟨Z3443,(R (R Z7394 u46 46) u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3718,(R Z7679 u44 44),(R u4 Z157 4)⟩,⟨Z1093,Z4691,Z1093,Z1093⟩,⟨Z1951,Z5489,Z1951,Z1951⟩,⟨(R u53 Z2736 53),(R Z6489 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3885,(R (R Z7811 u44 44) u64 64),(R u68 Z361 68)⟩,⟨Z1302,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1302,Z1302⟩,⟨(R u57 Z2097 57),Z5701,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2942 121),(R Z6672 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z595,Z4166,Z595,Z595⟩,⟨Z1496,Z5095,Z1496,Z1496⟩,⟨Z2376,Z5868,Z2376,Z2376⟩,⟨Z3260,(R Z7036 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z888,Z4414,Z888,Z888⟩,⟨Z1750,(R Z5357 u90 90),Z1750,Z1750⟩,⟨Z2501,Z6246,Z2501,Z2501⟩,⟨Z3498,(R Z7452 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3581,Z7520,(R u1 Z12 1)⟩,⟨(R u87 Z961 87),Z4534,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1814,(R Z5388 u90 90),Z1814,Z1814⟩,⟨Z2601,(R Z6329 u44 44),Z2601,Z2601⟩⟩,⟨⟨(R u1 Z181 1),Z3778,(R Z7717 u64 64),(R u1 Z181 1)⟩,⟨Z1128,(R (R Z4913 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1984,Z5541,Z1984,Z1984⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6532 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4076 u15 15) u79 79),(R (R Z7843 u44 44) u46 46),(R u65 Z421 65)⟩,⟨Z1373,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1373,Z1373⟩,⟨(R Z2212 u44 44),Z5752,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3039 121),(R Z6801 u44 44),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4282 u90 90),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1553,Z5158,Z1553,Z1553⟩,⟨Z2415,(R Z6010 u44 44),Z2415,Z2415⟩,⟨Z3353,(R Z7171 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R Z7577 u64 64),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R Z4585 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),(R Z5417 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2661 u119 119),(R Z6382 u44 44),(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R Z249 u14 14),Z3830,(R Z7753 u64 64),(R Z249 u14 14)⟩,⟨(R u32 Z1193 32),(R (R (R Z4947 u15 15) u79 79) u90 90),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2027 u119 119),Z5565,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u120 Z2903 120),(R Z6565 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4100 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1401 32),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2239,Z5796,Z2239,Z2239⟩,⟨Z3158,(R Z6882 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z701 78),Z4324,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u32 Z1617 32),(R Z5191 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2451 u79 79),Z6090,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3413,Z7280,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3689,Z7641,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4640 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1911 117),(R Z5465 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2716 u124 124),Z6442,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z329 u79 79),Z3873,(R Z7788 u44 44),(R Z329 u79 79)⟩,⟨(R u57 Z1253 57),(R (R Z4967 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2065,Z5672,Z2065,Z2065⟩,⟨(R u121 Z2930 121),Z6630,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4125 u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1453,(R (R (R Z5055 u15 15) u79 79) u124 124),Z1453,Z1453⟩,⟨Z2321,Z5837,Z2321,Z2321⟩,⟨Z3211,(R Z7015 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z840 65),Z4366,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R (R Z5330 u90 90) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2489,Z6182,Z2489,Z2489⟩,⟨Z3469,Z7428,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3733,(R Z7687 u64 64),(R u68 Z162 68)⟩,⟨Z1100,Z4704,Z1100,Z1100⟩,⟨Z1959,Z5498,Z1959,Z1959⟩,⟨(R u117 Z2741 117),Z6493,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4050 u15 15) u79 79),(R Z7819 u46 46),(R u68 Z371 68)⟩,⟨(R Z1313 u58 58),(R (R Z4996 u15 15) u79 79),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u121 Z2123 121),(R Z5710 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2977 121),(R Z6682 u44 44),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4180 u124 124),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1500,Z5106,Z1500,Z1500⟩,⟨(R u78 Z2383 78),Z5958,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3293,Z7073,Z3293,Z3293⟩⟩,⟨⟨Z913,Z4480,Z913,Z913⟩,⟨(R Z1763 u106 106),(R Z5365 u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2505,Z6262,Z2505,Z2505⟩,⟨Z3506,(R Z7460 u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R Z7530 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z4548,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,(R Z5392 u90 90),Z1818,Z1818⟩,⟨Z2609,Z6342,Z2609,Z2609⟩⟩,⟨⟨(R u1 Z193 1),Z3784,(R Z7724 u44 44),(R u1 Z193 1)⟩,⟨(R u87 Z1160 87),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2004,(R Z5545 u106 106),Z2004,Z2004⟩,⟨(R u117 Z2786 117),Z6538,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4080 u15 15) u79 79),(R (R Z7848 u44 44) u64 64),(R u65 Z428 65)⟩,⟨Z1384,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1384,Z1384⟩,⟨Z2220,(R Z5761 u106 106),Z2220,Z2220⟩,⟨(R (R (R Z3073 u44 44) u58 58) u64 64),(R Z6835 u46 46),(R (R (R Z3073 u44 44) u58 58) u64 64),(R (R (R Z3073 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4294 u90 90),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1566,Z5165,Z1566,Z1566⟩,⟨Z2429,(R Z6026 u64 64),Z2429,Z2429⟩,⟨Z3372,(R Z7237 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3644,(R Z7596 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),Z4592,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),Z5423,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2668,Z6394,Z2668,Z2668⟩⟩,⟨⟨(R u78 Z262 78),Z3840,(R (R Z7759 u44 44) u46 46),(R u78 Z262 78)⟩,⟨(R u87 Z1211 87),(R (R Z4952 u15 15) u79 79),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2032,Z5571,Z2032,Z2032⟩,⟨(R u120 (R Z2907 u119 119) 120),Z6570,(R u120 (R Z2907 u119 119) 120),(R u120 (R Z2907 u119 119) 120)⟩⟩,⟨⟨Z523,(R (R (R Z4109 u15 15) u79 79) u124 124),Z523,Z523⟩,⟨Z1409,(R (R Z5037 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2275,Z5810,Z2275,Z2275⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6931 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z758,(R Z4332 u106 106),Z758,Z758⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5316 u90 90),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2463,Z6114,Z2463,Z2463⟩,⟨Z3420,(R Z7292 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3696,(R Z7655 u44 44),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),Z4670,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1919,Z5474,Z1919,Z1919⟩,⟨(R u53 Z2725 53),Z6453,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3877,(R Z7795 u64 64),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),(R (R Z4971 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2072 120),(R Z5684 u124 124),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2934 121),Z6646,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4134,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1472,(R Z5077 u90 90),Z1472,Z1472⟩,⟨Z2330,Z5846,Z2330,Z2330⟩,⟨(R Z3235 u64 64),(R Z7023 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z859,(R Z4382 u106 106),Z859,Z859⟩,⟨Z1718,(R Z5334 u90 90),Z1718,Z1718⟩,⟨Z2493,Z6194,Z2493,Z2493⟩,⟨Z3475,Z7434,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3739,(R Z7693 u46 46),(R u68 Z166 68)⟩,⟨Z1108,(R Z4724 u124 124),Z1108,Z1108⟩,⟨Z1966,(R Z5507 u124 124),Z1966,Z1966⟩,⟨(R u117 Z2750 117),Z6509,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4058 u15 15) u79 79) u90 90),(R (R Z7826 u44 44) u64 64),(R u68 Z378 68)⟩,⟨Z1346,(R (R Z5001 u15 15) u79 79),Z1346,Z1346⟩,⟨(R Z2131 u106 106),Z5724,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3001 57),(R Z6690 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4187,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1505,Z5113,Z1505,Z1505⟩,⟨(R u78 Z2390 78),Z5974,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3317,Z7118,Z3317,Z3317⟩⟩,⟨⟨Z917,(R Z4504 u124 124),Z917,Z917⟩,⟨Z1779,(R (R Z5370 u90 90) u124 124),Z1779,Z1779⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6292 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3531,(R Z7480 u44 44),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R Z7551 u64 64),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R Z4562 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),(R Z5397 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2622,Z6354,Z2622,Z2622⟩⟩,⟨⟨(R u65 Z208 65),Z3793,(R Z7731 u64 64),(R u65 Z208 65)⟩,⟨(R u87 Z1169 87),(R (R (R Z4938 u15 15) u79 79) u90 90),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2010,Z5552,Z2010,Z2010⟩,⟨(R u53 Z2817 53),(R Z6549 u44 44),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z440,(R (R Z4088 u15 15) u79 79),Z440,Z440⟩,⟨Z1391,(R (R Z5023 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2228,(R Z5773 u106 106),Z2228,Z2228⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6852 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4308 u90 90),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u87 Z1597 87),Z5172,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2435,Z6054,Z2435,Z2435⟩,⟨Z3380,(R Z7256 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3651,(R Z7617 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1030 53),(R Z4612 u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1885 53),Z5430,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2681,Z6409,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z274 78),Z3859,(R (R Z7765 u46 46) u64 64),(R u78 Z274 78)⟩,⟨(R u120 Z1221 120),(R (R Z4957 u15 15) u79 79),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2053 u56 56),(R Z5585 u124 124),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2919 57),Z6594,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4113 u15 15) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1441 u90 90) u96 96),(R (R Z5042 u15 15) u79 79),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R (R Z2292 u106 106) u124 124),Z5821,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3197,(R Z6970 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u78 Z797 78),Z4344,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1659,(R Z5320 u90 90),Z1659,Z1659⟩,⟨Z2481,Z6138,Z2481,Z2481⟩,⟨Z3427,(R Z7352 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3712,(R Z7672 u64 64),(R u4 Z153 4)⟩,⟨Z1082,(R Z4682 u124 124),Z1082,Z1082⟩,⟨Z1937,Z5482,Z1937,Z1937⟩,⟨(R u53 Z2729 53),Z6470,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3881,Z7801,(R u4 Z347 4)⟩,⟨Z1294,(R (R (R Z4976 u15 15) u79 79) u124 124),Z1294,Z1294⟩,⟨Z2083,Z5691,Z2083,Z2083⟩,⟨(R u121 Z2938 121),(R Z6658 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4150 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1478,(R Z5083 u90 90),Z1478,Z1478⟩,⟨Z2344,(R Z5861 u124 124),Z2344,Z2344⟩,⟨Z3247,(R (R Z7030 u44 44) u64 64),Z3247,Z3247⟩⟩,⟨⟨Z879,Z4394,Z879,Z879⟩,⟨Z1729,(R Z5352 u90 90),Z1729,Z1729⟩,⟨Z2497,(R Z6218 u46 46),Z2497,Z2497⟩,⟨Z3489,(R Z7440 u46 46),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3758,Z7699,(R u68 Z170 68)⟩,⟨Z1118,Z4732,Z1118,Z1118⟩,⟨Z1972,Z5525,Z1972,Z1972⟩,⟨(R u53 Z2758 53),(R Z6517 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4062 u15 15) u79 79),(R Z7832 u64 64),(R u1 Z392 1)⟩,⟨Z1353,(R (R Z5005 u15 15) u79 79),Z1353,Z1353⟩,⟨(R (R Z2160 u44 44) u58 58),Z5737,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u57 Z3011 57),(R (R Z6700 u46 46) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4258 u90 90),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1513 32),(R Z5135 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2402,Z5986,Z2402,Z2402⟩,⟨Z3323,(R Z7132 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R Z942 u23 23),Z4511,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1789,(R (R Z5374 u90 90) u106 106),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6305,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3563,(R Z7500 u64 64),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,Z7513,(R u1 Z8 1)⟩,⟨(R u87 Z954 87),Z4526,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1805,(R Z5382 u90 90),Z1805,Z1805⟩,⟨(R Z2581 u58 58),Z6318,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨Z175,Z3763,(R Z7707 u44 44),Z175⟩,⟨Z1125,(R (R Z4910 u15 15) u79 79),Z1125,Z1125⟩,⟨Z1977,Z5535,Z1977,Z1977⟩,⟨(R u53 Z2763 53),(R Z6529 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4067 u15 15) u79 79),(R (R Z7839 u46 46) u64 64),(R u1 Z404 1)⟩,⟨Z1367,(R (R Z5011 u15 15) u79 79),Z1367,Z1367⟩,⟨Z2207,Z5746,Z2207,Z2207⟩,⟨(R u121 Z3036 121),(R Z6710 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4272 u90 90),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u78 Z1536 78),(R (R Z5154 u106 106) u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2409,Z6002,Z2409,Z2409⟩,⟨Z3341,(R (R Z7166 u44 44) u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3623,(R Z7566 u64 64),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R (R Z4580 u106 106) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),(R Z5407 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2648,Z6370,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z219 65),Z3806,(R Z7744 u46 46),(R u65 Z219 65)⟩,⟨(R (R u87 Z1180 87) u119 119),(R (R (R Z4944 u15 15) u79 79) u90 90),(R (R u87 Z1180 87) u119 119),(R (R u87 Z1180 87) u119 119)⟩,⟨Z2021,Z5559,Z2021,Z2021⟩,⟨(R u120 Z2900 120),Z6558,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4094 u15 15) u79 79),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1396,(R (R Z5029 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2236,(R Z5788 u106 106),Z2236,Z2236⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6877 u44 44) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4314,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1611 32),(R Z5184 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2448,Z6078,Z2448,Z2448⟩,⟨Z3388,(R Z7273 u44 44),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3680,Z7637,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4630,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u117 Z1905 117),Z5459,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2699 120),(R Z6430 u44 44),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3864,Z7779,(R (R Z306 u15 15) u23 23)⟩,⟨(R u57 Z1244 57),(R (R (R Z4963 u15 15) u79 79) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u120 Z2059 120),(R Z5664 u106 106),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2927 57),Z6618,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4118 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R Z5049 u15 15) u79 79),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨(R Z2318 u46 46),(R Z5829 u124 124),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3207,(R Z6997 u46 46),Z3207,Z3207⟩⟩,⟨⟨(R u1 Z817 1),(R Z4360 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),(R Z5326 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2486,(R Z6168 u64 64),Z2486,Z2486⟩,⟨Z3445,(R Z7396 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3719,(R (R Z7681 u44 44) u64 64),(R u4 Z158 4)⟩,⟨Z1097,Z4692,Z1097,Z1097⟩,⟨Z1954,Z5492,Z1954,Z1954⟩,⟨(R u117 Z2738 117),(R Z6490 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3886,(R Z7812 u46 46),(R u68 Z365 68)⟩,⟨Z1305,(R (R Z4993 u15 15) u79 79),Z1305,Z1305⟩,⟨(R u57 Z2100 57),(R Z5706 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2943 121),(R (R Z6673 u44 44) u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z599,Z4170,Z599,Z599⟩,⟨Z1497,Z5101,Z1497,Z1497⟩,⟨Z2377,(R Z5872 u124 124),Z2377,Z2377⟩,⟨(R Z3261 u119 119),Z7038,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z894,Z4418,Z894,Z894⟩,⟨(R Z1760 u106 106),(R Z5361 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2502,Z6253,Z2502,Z2502⟩,⟨Z3500,Z7455,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,(R Z7521 u64 64),(R u1 Z13 1)⟩,⟨Z967,Z4536,Z967,Z967⟩,⟨Z1815,(R Z5389 u90 90),Z1815,Z1815⟩,⟨Z2602,(R Z6330 u44 44),Z2602,Z2602⟩⟩,⟨⟨(R u1 Z186 1),Z3780,(R Z7718 u44 44),(R u1 Z186 1)⟩,⟨(R u87 Z1156 87),(R (R Z4914 u15 15) u79 79),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1986,(R Z5542 u106 106),Z1986,Z1986⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6533,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4077 u15 15) u79 79),(R (R Z7844 u44 44) u46 46),(R u65 Z422 65)⟩,⟨Z1375,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1375,Z1375⟩,⟨(R Z2213 u44 44),(R Z5753 u106 106),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z3040 121),(R Z6805 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4288 u90 90),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1554 32),(R Z5162 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2418,(R Z6014 u46 46),Z2418,Z2418⟩,⟨Z3355,Z7191,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,Z7582,(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R Z4586 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),Z5419,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2662 u119 119),(R Z6383 u44 44),(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R Z250 u14 14),Z3833,(R Z7754 u44 44),(R Z250 u14 14)⟩,⟨(R u32 Z1196 32),(R (R (R (R Z4949 u15 15) u79 79) u90 90) u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2028 u119 119),Z5566,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u120 Z2904 120),(R Z6566 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z517,(R (R Z4101 u15 15) u79 79),Z517,Z517⟩,⟨(R u32 Z1405 32),(R (R Z5034 u15 15) u79 79),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2240,Z5800,Z2240,Z2240⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z6900 u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z702 78),Z4326,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1618 32),Z5192,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2452 u79 79),Z6094,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3415,(R Z7282 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3690,(R Z7642 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4648,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u117 Z1913 117),(R Z5466 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2721 53),(R Z6446 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z334,Z3874,(R (R Z7790 u44 44) u64 64),Z334⟩,⟨(R u121 Z1274 121),(R (R Z4968 u15 15) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u120 Z2066 120),Z5675,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2931 121),(R Z6634 u44 44),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4126 u90 90),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1469,(R (R Z5056 u15 15) u79 79),Z1469,Z1469⟩,⟨Z2322,Z5838,Z2322,Z2322⟩,⟨(R Z3232 u64 64),(R Z7017 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4368,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,(R Z5331 u90 90),Z1706,Z1706⟩,⟨Z2490,Z6186,Z2490,Z2490⟩,⟨Z3470,(R Z7429 u44 44),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3735,Z7688,(R u68 Z163 68)⟩,⟨Z1101,Z4706,Z1101,Z1101⟩,⟨Z1961,(R Z5500 u124 124),Z1961,Z1961⟩,⟨(R u117 Z2747 117),Z6494,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4051 u15 15) u79 79),(R Z7822 u64 64),(R u68 Z372 68)⟩,⟨Z1341,(R (R Z4997 u15 15) u79 79),Z1341,Z1341⟩,⟨(R u121 Z2125 121),(R (R Z5714 u106 106) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R Z6685 u44 44) u64 64),(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4182,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1501 32),Z5107,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u78 Z2384 78),Z5962,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u120 Z3298 120),Z7087,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R Z914 u90 90),Z4494,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1764 u106 106),(R Z5366 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2506,Z6266,Z2506,Z2506⟩,⟨Z3521,Z7471,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R Z7538 u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),Z4552,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),(R (R Z5394 u90 90) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2611,(R Z6346 u64 64),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z202 65),Z3787,(R (R Z7726 u44 44) u64 64),(R u65 Z202 65)⟩,⟨(R u87 Z1161 87),(R (R Z4919 u15 15) u79 79),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2005,(R (R Z5548 u106 106) u124 124),Z2005,Z2005⟩,⟨(R u117 Z2787 117),Z6541,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4082 u15 15) u79 79) u106 106),(R (R Z7850 u46 46) u64 64),(R u65 Z430 65)⟩,⟨Z1388,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1388,Z1388⟩,⟨Z2221,(R Z5763 u106 106),Z2221,Z2221⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z6838 u64 64),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4296 u90 90),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u87 Z1590 87),Z5167,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2430,(R Z6028 u64 64),Z2430,Z2430⟩,⟨Z3373,Z7242,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3645,Z7599,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),Z4596,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,Z5424,Z1871,Z1871⟩,⟨Z2674,(R Z6398 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R u78 Z263 78),Z3841,(R Z7760 u44 44),(R u78 Z263 78)⟩,⟨(R u120 (R u87 Z1212 87) 120),(R (R Z4954 u15 15) u79 79),(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨Z2041,(R Z5574 u124 124),Z2041,Z2041⟩,⟨(R u120 (R Z2908 u119 119) 120),Z6574,(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨Z529,(R (R (R Z4110 u15 15) u79 79) u124 124),Z529,Z529⟩,⟨(R u32 Z1412 32),(R (R (R Z5039 u15 15) u79 79) u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5814 u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z3183 u46 46) u58 58),Z6943,(R (R Z3183 u46 46) u58 58),(R (R Z3183 u46 46) u58 58)⟩⟩,⟨⟨(R u32 Z777 32),Z4334,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5317 u90 90) u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6126,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3422,(R Z7315 u44 44),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3707,(R Z7656 u46 46),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),Z4672,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1924,(R Z5478 u124 124),Z1924,Z1924⟩,⟨(R u53 Z2726 53),Z6454,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3878,(R Z7796 u64 64),(R u4 Z341 4)⟩,⟨(R u121 Z1280 121),(R (R Z4972 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 Z2073 120),Z5686,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2935 121),(R Z6650 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4142,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1473,(R (R Z5078 u90 90) u106 106),Z1473,Z1473⟩,⟨Z2334,Z5852,Z2334,Z2334⟩,⟨Z3237,Z7024,Z3237,Z3237⟩⟩,⟨⟨Z864,(R Z4384 u106 106),Z864,Z864⟩,⟨Z1720,(R (R Z5337 u90 90) u124 124),Z1720,Z1720⟩,⟨Z2494,Z6202,Z2494,Z2494⟩,⟨Z3477,Z7435,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3741,Z7694,(R u68 Z167 68)⟩,⟨Z1113,(R Z4726 u124 124),Z1113,Z1113⟩,⟨Z1968,Z5508,Z1968,Z1968⟩,⟨(R u117 Z2751 117),(R Z6513 u44 44),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4059 u15 15) u79 79) u90 90),(R Z7827 u46 46),(R u68 Z379 68)⟩,⟨Z1347,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1347,Z1347⟩,⟨Z2145,Z5730,Z2145,Z2145⟩,⟨(R u57 Z3002 57),(R Z6694 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4188,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1507,Z5114,Z1507,Z1507⟩,⟨(R u78 Z2394 78),Z5978,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3318,(R Z7123 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R Z938 u23 23),Z4506,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1782,(R Z5371 u90 90),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6294,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3534,(R (R Z7482 u44 44) u64 64),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R Z7556 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R Z4566 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),(R Z5398 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2623,Z6358,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z212 65),Z3799,(R Z7736 u44 44),(R u65 Z212 65)⟩,⟨(R u87 Z1172 87),(R (R (R Z4940 u15 15) u79 79) u90 90),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2012,Z5553,Z2012,Z2012⟩,⟨(R u53 Z2818 53),(R Z6550 u44 44),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z450,(R (R Z4089 u15 15) u79 79),Z450,Z450⟩,⟨Z1392,(R (R Z5024 u15 15) u79 79),Z1392,Z1392⟩,⟨Z2230,(R (R Z5776 u106 106) u124 124),Z2230,Z2230⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6855 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4309 u90 90),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5173,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2438,Z6061,Z2438,Z2438⟩,⟨Z3382,Z7259,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3671,(R Z7622 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),Z4620,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1888 53),Z5447,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2689 u56 56),Z6410,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z277,Z3860,(R Z7767 u64 64),Z277⟩,⟨(R u120 Z1224 120),(R (R Z4958 u15 15) u79 79),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2054 u56 56),Z5586,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2920 57),Z6602,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z543,(R (R Z4114 u15 15) u79 79),Z543,Z543⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z5044 u15 15) u79 79) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R Z2293 u124 124),Z5822,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3200,(R Z6981 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z799 78),Z4346,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u1 Z1663 1),(R Z5321 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,(R Z6150 u44 44),Z2482,Z2482⟩,⟨Z3428,(R Z7361 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3713,(R Z7673 u44 44),(R u4 Z154 4)⟩,⟨Z1087,Z4688,Z1087,Z1087⟩,⟨(R Z1945 u46 46),(R Z5485 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2731 53),(R Z6474 u44 44),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3882,(R Z7802 u64 64),(R u4 Z351 4)⟩,⟨Z1296,(R (R Z4977 u15 15) u79 79),Z1296,Z1296⟩,⟨(R u57 Z2086 57),Z5692,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2939 121),Z6662,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4154,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1479,(R (R Z5085 u90 90) u124 124),Z1479,Z1479⟩,⟨Z2345,Z5862,Z2345,Z2345⟩,⟨Z3256,(R Z7031 u46 46),Z3256,Z3256⟩⟩,⟨⟨Z882,Z4396,Z882,Z882⟩,⟨Z1734,(R (R Z5353 u90 90) u106 106),Z1734,Z1734⟩,⟨Z2498,Z6226,Z2498,Z2498⟩,⟨Z3491,(R Z7443 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3759,(R Z7700 u44 44),(R u68 Z171 68)⟩,⟨Z1119,(R (R (R Z4905 u15 15) u79 79) u90 90),Z1119,Z1119⟩,⟨Z1973,Z5526,Z1973,Z1973⟩,⟨(R u53 Z2759 53),(R Z6518 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4063 u15 15) u79 79),(R (R Z7833 u44 44) u46 46),(R u1 Z395 1)⟩,⟨Z1358,(R (R Z5006 u15 15) u79 79),Z1358,Z1358⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5740 u124 124),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3012 57),Z6702,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4260 u90 90),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1515 32),Z5137,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2403,Z5989,Z2403,Z2403⟩,⟨Z3325,(R Z7136 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u87 Z944 87),Z4512,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1791,(R (R Z5375 u90 90) u106 106),Z1791,Z1791⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6306,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3564,Z7501,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,Z7514,(R u1 Z9 1)⟩,⟨(R u87 Z956 87),Z4528,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1808,(R Z5383 u90 90),Z1808,Z1808⟩,⟨(R Z2582 u58 58),Z6322,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u1 Z176 1),Z3775,(R Z7711 u64 64),(R u1 Z176 1)⟩,⟨Z1126,(R (R (R Z4911 u15 15) u79 79) u106 106),Z1126,Z1126⟩,⟨Z1981,Z5536,Z1981,Z1981⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6530 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4068 u15 15) u79 79),(R Z7841 u64 64),(R u65 Z415 65)⟩,⟨Z1370,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1370,Z1370⟩,⟨Z2208,(R Z5750 u124 124),Z2208,Z2208⟩,⟨(R u121 Z3037 121),(R Z6712 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4274 u90 90) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1546 78),(R Z5156 u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2412,Z6006,Z2412,Z2412⟩,⟨Z3351,(R Z7167 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,Z7567,(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R Z4582 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),(R Z5411 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2649,Z6374,Z2649,Z2649⟩⟩,⟨⟨Z225,Z3809,(R Z7747 u64 64),Z225⟩,⟨(R (R u87 Z1181 87) u119 119),(R (R (R Z4945 u15 15) u79 79) u90 90),(R (R u87 Z1181 87) u119 119),(R (R u87 Z1181 87) u119 119)⟩,⟨(R Z2024 u119 119),Z5560,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u120 Z2901 120),Z6561,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z493,(R (R Z4096 u15 15) u79 79),Z493,Z493⟩,⟨Z1398,(R (R Z5030 u15 15) u79 79),Z1398,Z1398⟩,⟨Z2237,Z5790,Z2237,Z2237⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6878 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4316,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1612 32),Z5185,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2449 u79 79),(R Z6082 u44 44),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3390,Z7275,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3683,(R Z7638 u44 44),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),Z4632,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),(R Z5461 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2704 120),(R Z6434 u46 46),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u87 Z317 87),Z3866,(R Z7781 u64 64),(R u87 Z317 87)⟩,⟨(R u57 Z1245 57),(R (R Z4964 u15 15) u79 79),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2061,(R Z5665 u106 106),Z2061,Z2061⟩,⟨(R u57 Z2928 57),Z6622,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4119 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,(R (R Z5050 u15 15) u79 79),Z1447,Z1447⟩,⟨(R Z2319 u46 46),Z5831,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3208,(R Z7000 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u1 Z828 1),Z4362,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1698 65),(R Z5328 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2487,Z6170,Z2487,Z2487⟩,⟨Z3446,Z7402,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3721,(R (R Z7684 u46 46) u64 64),(R u68 Z160 68)⟩,⟨Z1098,(R Z4699 u124 124),Z1098,Z1098⟩,⟨Z1955,Z5493,Z1955,Z1955⟩,⟨(R u117 Z2739 117),(R Z6491 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3950,(R (R Z7814 u46 46) u64 64),(R u68 Z366 68)⟩,⟨(R Z1310 u58 58),(R (R Z4994 u15 15) u79 79),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u57 Z2102 57),Z5707,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2944 121),(R (R Z6674 u44 44) u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z618,Z4172,Z618,Z618⟩,⟨Z1498,Z5103,Z1498,Z1498⟩,⟨(R u78 Z2378 78),Z5914,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3263 u119 119),Z7042,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z897,Z4420,Z897,Z897⟩,⟨Z1761,(R Z5362 u90 90),Z1761,Z1761⟩,⟨Z2503,Z6254,Z2503,Z2503⟩,⟨Z3501,(R Z7456 u44 44),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,(R Z7526 u44 44),(R u1 Z14 1)⟩,⟨Z970,(R Z4542 u124 124),Z970,Z970⟩,⟨Z1816,(R Z5390 u90 90),Z1816,Z1816⟩,⟨Z2607,(R Z6334 u46 46),Z2607,Z2607⟩⟩,⟨⟨(R u1 Z187 1),Z3782,(R Z7722 u64 64),(R u1 Z187 1)⟩,⟨(R u87 Z1157 87),(R (R Z4915 u15 15) u79 79),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1995,(R Z5543 u106 106),Z1995,Z1995⟩,⟨(R u117 Z2784 117),Z6534,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4078 u15 15) u79 79),(R (R (R Z7845 u44 44) u46 46) u64 64),(R u65 Z424 65)⟩,⟨Z1377,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1377,Z1377⟩,⟨Z2216,(R Z5754 u106 106),Z2216,Z2216⟩,⟨(R u121 Z3041 121),(R Z6828 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4289 u90 90),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1557 32),Z5163,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2424 u15 15),Z6018,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3357,Z7221,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,Z7586,(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R Z4587 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1862 68),(R Z5421 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2665 u119 119),(R Z6386 u46 46),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨Z251,Z3835,(R Z7755 u46 46),Z251⟩,⟨(R (R Z1205 u23 23) u56 56),(R (R (R Z4950 u15 15) u79 79) u90 90),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R Z2029 u119 119),Z5567,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u120 Z2905 120),(R Z6567 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4102 u15 15) u79 79),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 Z1406 32),(R (R Z5035 u15 15) u79 79),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2241,Z5801,Z2241,Z2241⟩,⟨(R (R Z3180 u58 58) u64 64),Z6914,(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z703 78),Z4328,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1620 32),(R Z5313 u90 90),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2453 u79 79),(R Z6098 u64 64),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3417,(R (R Z7283 u44 44) u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3691,(R Z7651 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4666,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u117 Z1914 117),(R (R Z5470 u106 106) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2722 53),(R Z6448 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3875,(R Z7791 u46 46),(R u4 Z335 4)⟩,⟨(R u121 Z1276 121),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2068 120),Z5679,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2932 121),(R Z6638 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4130,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1470,(R Z5074 u90 90),Z1470,Z1470⟩,⟨Z2323,Z5841,Z2323,Z2323⟩,⟨(R Z3233 u64 64),(R Z7018 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4376,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5332 u90 90),Z1712,Z1712⟩,⟨Z2491,Z6190,Z2491,Z2491⟩,⟨Z3471,(R Z7430 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3737,Z7689,(R u68 Z164 68)⟩,⟨Z1102,Z4708,Z1102,Z1102⟩,⟨Z1963,Z5502,Z1963,Z1963⟩,⟨(R u117 Z2748 117),Z6498,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4052 u15 15) u79 79),(R (R Z7823 u44 44) u46 46),(R u68 Z373 68)⟩,⟨Z1342,(R (R (R Z4999 u15 15) u79 79) u124 124),Z1342,Z1342⟩,⟨(R u121 Z2126 121),Z5718,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2999,(R (R Z6686 u44 44) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4185,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1502 32),Z5108,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2388,Z5966,Z2388,Z2388⟩,⟨(R u120 Z3304 120),(R Z7090 u44 44),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R Z915 u90 90),Z4496,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1765,(R Z5367 u90 90),Z1765,Z1765⟩,⟨Z2507,(R Z6274 u44 44),Z2507,Z2507⟩,⟨Z3527,Z7476,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R Z7542 u46 46),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R Z4556 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),(R Z5395 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2613,(R Z6348 u64 64),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z206 65),Z3789,(R Z7727 u46 46),(R u65 Z206 65)⟩,⟨(R u87 Z1163 87),(R (R Z4920 u15 15) u79 79),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2007,(R Z5550 u106 106),Z2007,Z2007⟩,⟨(R u117 Z2788 117),Z6545,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4084 u15 15) u79 79) u106 106),(R (R Z7851 u46 46) u64 64),(R u65 Z431 65)⟩,⟨Z1389,(R (R Z5021 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2222,(R Z5768 u106 106),Z2222,Z2222⟩,⟨(R (R (R Z3075 u44 44) u58 58) u64 64),(R Z6844 u46 46),(R (R (R Z3075 u44 44) u58 58) u64 64),(R (R (R Z3075 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4302 u90 90) u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1592,(R Z5169 u124 124),Z1592,Z1592⟩,⟨Z2432,Z6042,Z2432,Z2432⟩,⟨Z3375,(R Z7244 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3647,Z7602,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),Z4600,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),Z5425,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2675,Z6402,Z2675,Z2675⟩⟩,⟨⟨(R u78 Z268 78),Z3854,(R (R Z7762 u44 44) u64 64),(R u78 Z268 78)⟩,⟨(R u120 (R u87 Z1215 87) 120),(R (R Z4955 u15 15) u79 79),(R u120 (R u87 Z1215 87) 120),(R u120 (R u87 Z1215 87) 120)⟩,⟨(R Z2051 u56 56),Z5576,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 (R Z2909 u119 119) 120),Z6578,(R u120 (R Z2909 u119 119) 120),(R u120 (R Z2909 u119 119) 120)⟩⟩,⟨⟨Z535,(R (R (R Z4111 u15 15) u79 79) u124 124),Z535,Z535⟩,⟨(R u32 Z1413 32),(R (R Z5040 u15 15) u79 79),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2290 u106 106),(R Z5815 u124 124),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R (R Z3184 u46 46) u58 58) u64 64),(R Z6945 u64 64),(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u32 Z778 32),Z4338,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5318 u90 90),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6129,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3424,(R Z7342 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3708,(R Z7659 u64 64),(R u4 Z149 4)⟩,⟨Z1076,Z4674,Z1076,Z1076⟩,⟨Z1925,Z5480,Z1925,Z1925⟩,⟨(R u53 Z2727 53),Z6458,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3879,Z7797,(R u4 Z345 4)⟩,⟨Z1291,(R (R Z4973 u15 15) u79 79),Z1291,Z1291⟩,⟨(R u120 Z2076 120),Z5687,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2936 121),(R Z6652 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4146,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1475,(R Z5080 u90 90),Z1475,Z1475⟩,⟨Z2336,(R Z5854 u124 124),Z2336,Z2336⟩,⟨Z3243,(R Z7026 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z873,Z4390,Z873,Z873⟩,⟨Z1723,(R Z5338 u90 90),Z1723,Z1723⟩,⟨Z2495,Z6206,Z2495,Z2495⟩,⟨Z3481,Z7438,Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3753,(R Z7696 u64 64),(R u68 Z168 68)⟩,⟨Z1114,(R Z4728 u124 124),Z1114,Z1114⟩,⟨Z1970,Z5521,Z1970,Z1970⟩,⟨(R (R u117 Z2752 117) u119 119),(R Z6514 u44 44),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨Z387,(R (R (R Z4060 u15 15) u79 79) u90 90),(R (R Z7829 u46 46) u64 64),Z387⟩,⟨Z1348,(R (R Z5003 u15 15) u79 79),Z1348,Z1348⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5732,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3003 57),(R (R Z6697 u46 46) u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4254 u90 90),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1509,Z5130,Z1509,Z1509⟩,⟨(R Z2395 u106 106),Z5982,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3319,(R Z7124 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R Z940 u23 23),Z4509,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1787,(R Z5372 u90 90),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6298,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3546,(R (R Z7485 u46 46) u64 64),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R (R Z7557 u44 44) u46 46),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R Z4570 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),(R Z5401 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2634,Z6361,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z213 65),Z3801,(R Z7737 u46 46),(R u65 Z213 65)⟩,⟨(R (R u87 Z1177 87) u119 119),(R (R (R Z4941 u15 15) u79 79) u90 90),(R (R u87 Z1177 87) u119 119),(R (R u87 Z1177 87) u119 119)⟩,⟨Z2014,(R Z5556 u124 124),Z2014,Z2014⟩,⟨(R u53 Z2820 53),(R Z6553 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z456,(R (R Z4090 u15 15) u79 79),Z456,Z456⟩,⟨Z1393,(R (R (R Z5026 u15 15) u79 79) u124 124),Z1393,Z1393⟩,⟨Z2233,(R Z5778 u106 106),Z2233,Z2233⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6864 u44 44),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4310 u90 90),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1607 32),Z5176,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2439,Z6062,Z2439,Z2439⟩,⟨Z3384,(R Z7261 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3674,(R Z7624 u44 44),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1033 53),Z4622,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1891 53),(R Z5451 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2690,Z6414,Z2690,Z2690⟩⟩,⟨⟨Z281,Z3861,(R Z7768 u64 64),Z281⟩,⟨Z1235,(R (R Z4959 u15 15) u79 79),Z1235,Z1235⟩,⟨(R Z2055 u56 56),(R Z5660 u124 124),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2921 57),Z6606,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4115 u15 15) u79 79),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R Z5045 u15 15) u79 79),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5825 u124 124),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3204,Z6983,Z3204,Z3204⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4350,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1680,(R Z5322 u90 90),Z1680,Z1680⟩,⟨Z2483,(R Z6154 u46 46),Z2483,Z2483⟩,⟨Z3430,(R Z7369 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3715,(R Z7677 u64 64),(R u4 Z155 4)⟩,⟨Z1088,Z4689,Z1088,Z1088⟩,⟨(R Z1948 u46 46),Z5487,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2732 53),(R Z6478 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3883,(R Z7807 u64 64),(R u4 Z352 4)⟩,⟨Z1299,(R (R Z4978 u15 15) u79 79),Z1299,Z1299⟩,⟨(R u57 Z2089 57),(R Z5695 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2940 121),Z6666,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4156,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1484,(R Z5086 u90 90),Z1484,Z1484⟩,⟨Z2346,(R Z5866 u124 124),Z2346,Z2346⟩,⟨(R Z3258 u119 119),(R (R Z7033 u46 46) u64 64),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z885,Z4398,Z885,Z885⟩,⟨Z1735,(R Z5355 u90 90),Z1735,Z1735⟩,⟨Z2499,(R Z6230 u64 64),Z2499,Z2499⟩,⟨Z3493,(R Z7448 u44 44),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3760,(R Z7701 u46 46),(R u68 Z172 68)⟩,⟨Z1121,(R (R Z4906 u15 15) u79 79),Z1121,Z1121⟩,⟨Z1974,(R Z5529 u124 124),Z1974,Z1974⟩,⟨(R u53 Z2760 53),(R Z6519 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4064 u15 15) u79 79),(R Z7834 u44 44),(R u1 Z396 1)⟩,⟨Z1359,(R (R Z5007 u15 15) u79 79),Z1359,Z1359⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5741,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3013 57),(R Z6705 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4266 u90 90),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1518,(R Z5145 u124 124),Z1518,Z1518⟩,⟨Z2404,Z5990,Z2404,Z2404⟩,⟨Z3331,(R Z7141 u46 46),Z3331,Z3331⟩⟩,⟨⟨Z945,(R Z4516 u106 106),Z945,Z945⟩,⟨Z1797,(R (R (R Z5379 u90 90) u106 106) u124 124),Z1797,Z1797⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6309,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3566,Z7510,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38277 ok38277)
