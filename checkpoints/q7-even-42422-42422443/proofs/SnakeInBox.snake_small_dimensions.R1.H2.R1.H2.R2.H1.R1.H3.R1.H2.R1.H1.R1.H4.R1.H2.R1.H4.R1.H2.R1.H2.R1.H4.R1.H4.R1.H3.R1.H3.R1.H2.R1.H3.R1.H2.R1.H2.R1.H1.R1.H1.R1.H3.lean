import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s39355 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260743) (lf 999913476821073946) (lf 155653)) (node (lf 8486285992611741450374) (lf 1144052852273938437) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 1144040757645852750) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 5903597691702104670220) (lf 1958115) (lf 1958115))) (node (node (lf 1384593) (lf 3506553) (lf 936845490522554404) (lf 1384593)) (node (lf 8707655931444491223180) (lf 16912449614) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586579) (lf 1022413881966198798) (lf 6107586579) (lf 6107586579)) (node (lf 9445818464106941382832) (lf 1153003977508569102) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1812111379) (lf 783720902088310828) (lf 936856486444302384) (lf 1812111379)) (node (lf 11363716799950966112276) (lf 9298122878036193493036) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 14564384969) (lf 124805307678752) (lf 14564384969) (lf 14564384969)) (node (lf 2056411) (lf 6789122476433113088020) (lf 2056411) (lf 2056411))) (node (node (lf 10805797005) (lf 1035940073541779532) (lf 140752253059134) (lf 10805797005)) (node (lf 1432213954964701238) (lf 981884781036519478) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1859779) (lf 140752723574840) (lf 1859779) (lf 1859779)) (node (lf 3326229) (lf 6789140491931134230550) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335431) (lf 3277145) (lf 6789149504627947126816) (lf 1335431)) (node (lf 11879653543) (lf 100067235512366) (lf 11879653543) (lf 11879653543)) (node (lf 42336231399437) (lf 1080983764853358682) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 8559982881516640485388) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403045515) (lf 3539327) (lf 936856485638996004) (lf 10403045515)) (node (lf 97318524510351) (lf 16107044964) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832836757) (lf 1022401787740766228) (lf 14832836757) (lf 14832836757)) (node (lf 2007251) (lf 8191102044336818536462) (lf 2007251) (lf 2007251))) (node (node (lf 1220755) (lf 94566926450732) (lf 1153043562209460272) (lf 1220755)) (node (lf 135801968320663) (lf 1135001672419835948) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675162) (lf 1022424878559035428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089087) (lf 792714902438805524) (lf 2089087) (lf 2089087))) (node (node (lf 14832279693) (lf 126452763508814) (lf 8191327255104513048646) (lf 14832279693)) (node (lf 140749837828256) (lf 9298077849736501100602) (lf 140749837828256) (lf 140749837828256)) (node (lf 131407143297191) (lf 1044959920737026108) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195173) (lf 1153018271696814102) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1351813) (lf 3424613) (lf 936852087323983904) (lf 1351813)) (node (lf 11745468587) (lf 119858981978166) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 9298240003512342544486) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 7969786150348663422988) (lf 8523735143) (lf 8523735143))) (node (node (lf 13758505101) (lf 13691297868) (lf 936849888703348774) (lf 13758505101)) (node (lf 11215841098488869093392) (lf 7527055302971760164908) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775721031) (lf 1022408384944848918) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566565) (lf 140747018321934) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410071) (lf 1135002772535476270) (lf 1153043562746331192) (lf 3825410071)) (node (lf 34638710399003) (lf 9298077843139431333934) (lf 34638710399003) (lf 34638710399003)) (node (lf 2072797) (lf 1022425978204897318) (lf 2072797) (lf 2072797)) (node (lf 141304291885296) (lf 140747420975124) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 11476967587) (lf 1144031962157006934) (lf 1153042465382170712) (lf 11476967587)) (node (lf 11953940561512800755716) (lf 102262635266106) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 62129454227529) (lf 1130525565414785092) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178801) (lf 1044917583901868054) (lf 3178801) (lf 3178801)))) (node (node (node (lf 204817) (lf 3408241) (lf 936857584882204704) (lf 204817)) (node (lf 33538124849165) (lf 139650460008506) (lf 33538124849165) (lf 33538124849165)) (node (lf 12322848423038629232654) (lf 1022420478901846028) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657386792662171696) (lf 8117540246923703418892) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 2214731789) (lf 16107044869) (lf 1153042462026727462) (lf 2214731789)) (node (lf 483379) (lf 8043618180232095678508) (lf 483379) (lf 483379)) (node (lf 122609976533143) (lf 1022413882771505178) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783959) (lf 5903633724897170210836) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563942553) (lf 963872583899070522) (lf 1153040264479834172) (lf 14563942553)) (node (lf 8389107757) (lf 1135002771931463726) (lf 8389107757) (lf 8389107757)) (node (lf 139652943790294) (lf 1022438073504071728) (lf 139652943790294) (lf 139652943790294)) (node (lf 3178765) (lf 936833394954944534) (lf 3178765) (lf 3178765))) (node (node (lf 56628003266595) (lf 8926462052) (lf 56628003266595) (lf 56628003266595)) (node (lf 8486466154191170060422) (lf 112158239916108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131957033337000) (lf 17181728976) (lf 131957033337000) (lf 131957033337000)) (node (lf 3506491) (lf 1153049058022850582) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 8191345245313766752282) (lf 155659)) (node (lf 1384489) (lf 100067101294636) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769540) (lf 1144052852273938510) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1859787) (lf 5903624713299868942348) (lf 1859787) (lf 1859787))) (node (node (lf 1646761) (lf 3391869) (lf 936849888569131044) (lf 1646761)) (node (lf 1433647) (lf 126458199326806) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 124804099719182) (lf 1728707) (lf 1728707)) (node (lf 958547) (lf 6125039686479826386958) (lf 958547) (lf 958547))) (node (node (lf 5570256915) (lf 94566926106668) (lf 8560181059691454447664) (lf 5570256915)) (node (lf 34638441930791) (lf 981879284820557868) (lf 34638441930791) (lf 34638441930791)) (node (lf 52233044189211) (lf 1022435873407041568) (lf 52233044189211) (lf 52233044189211)) (node (lf 14020088513050675347548) (lf 8560009907512451268628) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12684845205) (lf 112159112495180) (lf 936857587298123844) (lf 12684845205)) (node (lf 17248526521) (lf 100063612010550) (lf 17248526521) (lf 17248526521)) (node (lf 107598678076773038304280612) (lf 1022424880169648188) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277079) (lf 8560027923010472411158) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3440987) (lf 6789194540624220913696) (lf 1597579)) (node (lf 12416524453) (lf 117659421818926) (lf 12416524453) (lf 12416524453)) (node (lf 12249124504285601153092) (lf 1135026961187274842) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16980517101) (lf 8117288045344570212364) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624369291) (lf 11543085061) (lf 1044949473765949476) (lf 13624369291)) (node (lf 131403384938639) (lf 131956831289446) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443482309) (lf 1022413882368851988) (lf 16443482309) (lf 16443482309)) (node (lf 2023635) (lf 8117360104038119899150) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546404981246148614) (lf 1144008871808172039) (lf 1153024871048380472) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 819750794927980590) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 114360216150052) (lf 1810525) (lf 1810525)) (node (lf 14093884496544365527102) (lf 828743699457835028) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 990879889287708812) (lf 8926462030) (lf 1153049061244076102) (lf 990879889287708812)) (node (lf 13356277955) (lf 102262635085882) (lf 13356277955) (lf 13356277955)) (node (lf 8781695141208057757862) (lf 124807723647038) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326245) (lf 1153022669743390742) (lf 3326245) (lf 3326245)))) (node (node (node (lf 188423) (lf 3408231) (lf 8560136014899087638560) (lf 188423)) (node (lf 11745452195) (lf 12214796342) (lf 11745452195) (lf 11745452195)) (node (lf 121509793800333) (lf 1144052852273938552) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 1153022669072302092) (lf 8523735087) (lf 8523735087))) (node (node (lf 9961448974183116652550) (lf 1089614) (lf 1153024869840420902) (lf 9961448974183116652550)) (node (lf 11879702701) (lf 8486285994806401679404) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 1130506870629826582) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 1153030365788028942) (lf 2023543) (lf 2023543))) (node (node (lf 5972893717) (lf 918834388467810358) (lf 140750105329724) (lf 5972893717)) (node (lf 94905178115550791936065562) (lf 1080959575597367342) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6376087631) (lf 1022439172344627238) (lf 6376087631) (lf 6376087631)) (node (lf 3260675) (lf 936857584076898324) (lf 3260675) (lf 3260675))) (node (node (lf 12013887651) (lf 1035947770123173978) (lf 1153049062854688862) (lf 12013887651)) (node (lf 1630279) (lf 1144016568390189114) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 1022435875957178438) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309873) (lf 936857584211116054) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598041) (lf 3506545) (lf 999913477223727136) (lf 598041)) (node (lf 97318390292645) (lf 13691027532) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644899552838074382) (lf 124808529543180) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057856721) (lf 1153042460281896972) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805715087) (lf 983045) (lf 8560118009296671146032) (lf 10805715087)) (node (lf 12282388627) (lf 8043699245025388494892) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 124808529657882) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 6936651393026784149524) (lf 16577650871) (lf 16577650871))) (node (node (lf 50031738707979) (lf 1080966174076698682) (lf 1153049060572987452) (lf 50031738707979)) (node (lf 12685107373) (lf 9297996782744185028662) (lf 12685107373) (lf 12685107373)) (node (lf 6376103969) (lf 140752723509296) (lf 6376103969) (lf 6376103969)) (node (lf 3293453) (lf 6125039690877872898070) (lf 3293453) (lf 3293453))) (node (node (lf 88859811120682653817520134) (lf 126452897874022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528773) (lf 1035940072535146572) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 1044959922616074328) (lf 909411) (lf 909411)) (node (lf 3277119) (lf 936839992293244954) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548883) (lf 3408207) (lf 6789140497428692369440) (lf 548883)) (node (lf 7046766631) (lf 117659287601196) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 9298140915524447191126) (lf 6107553867) (lf 6107553867)) (node (lf 9224444023323630321834) (lf 936830095748923404) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812045835) (lf 3506557) (lf 7231970443788607258660) (lf 1812045835)) (node (lf 34637904994343) (lf 139652339056726) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698569923) (lf 1022435872199081998) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 8560009904213916385294) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 94564711235589) (lf 999913478297468976) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 94566053871660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 140752723378208) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852565098911132447113276) (lf 8117306064141126238228) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14832607387) (lf 1135019265344110668) (lf 140751448604740) (lf 14832607387)) (node (lf 12416589985) (lf 9371981917422762115126) (lf 12416589985) (lf 12416589985)) (node (lf 65427854647335) (lf 972880880249536572) (lf 65427854647335) (lf 65427854647335)) (node (lf 3195163) (lf 8191102048734865047574) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 8191147090228696973344) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 131953073193006) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939107644646129676) (lf 1135033558256894052) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484269) (lf 6493992581253686394892) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887797105876965343236) (lf 11677319175) (lf 1153042461892509732) (lf 9887797105876965343236)) (node (lf 1071953480082866318) (lf 16107110512) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1098999269854691524) (lf 1022424877485293588) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1859795) (lf 936849887092736014) (lf 1859795) (lf 1859795))) (node (node (lf 819738705199775878) (lf 981880385204600878) (lf 972891881070067768) (lf 819738705199775878)) (node (lf 8120639543) (lf 9297978763947629002798) (lf 8120639543) (lf 8120639543)) (node (lf 8389369933) (lf 1130525563267301412) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106334) (lf 1153022669609173012) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 990895282853150860) (lf 139647037456462) (lf 140751985573976) (lf 990895282853150860)) (node (lf 8338874188302428700867) (lf 963872582892437562) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243941) (lf 124809065988158) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260711) (lf 936852086652895254) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1237127) (lf 3211625) (lf 972865486348337184) (lf 1237127)) (node (lf 12550758539) (lf 12482887738) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 1022399588180606988) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194287) (lf 1153024868095590412) (lf 16175194287) (lf 16175194287))) (node (node (lf 783705509597364358) (lf 14630821978) (lf 140748628934694) (lf 783705509597364358)) (node (lf 16174686383) (lf 9371729710346070769708) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748119) (lf 1022435872735952918) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 1044949472289554446) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893333) (lf 1135007169977434117) (lf 1153030368875036732) (lf 10268893333)) (node (lf 1126003273486450842) (lf 9298140893534214635566) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8523604047) (lf 846773493613166640) (lf 8523604047) (lf 8523604047)) (node (lf 3514795) (lf 999913476418420756) (lf 3514795) (lf 3514795))) (node (node (lf 6778363941) (lf 119855828107354) (lf 6778363941) (lf 6778363941)) (node (lf 98530627489893313900199942) (lf 963882478497087564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205487591464) (lf 140752723689542) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408183) (lf 999913476552638486) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1253511) (lf 3473779) (lf 8191345248612301635616) (lf 1253511)) (node (lf 97318390243469) (lf 138552156323916) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912656949392) (lf 1130525561656688652) (lf 114912656949392) (lf 114912656949392)) (node (lf 141303419314385) (lf 936830095883141134) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11879456909) (lf 16912449541) (lf 8117414165925346115632) (lf 11879456909)) (node (lf 3825623077) (lf 9298077842039919706156) (lf 3825623077) (lf 3825623077)) (node (lf 9076798001593970114710) (lf 140752723329050) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 7969669061156398088212) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1270064576834265098) (lf 112159112151116) (lf 120960238452798) (lf 1270064576834265098)) (node (lf 16980091053) (lf 918834387595395126) (lf 16980091053) (lf 16980091053)) (node (lf 193520355475488) (lf 1022420481854636088) (lf 193520355475488) (lf 193520355475488)) (node (lf 3244303) (lf 720658407912374294) (lf 3244303) (lf 3244303))) (node (node (lf 100616656707747) (lf 1144040758250029158) (lf 100616656707747) (lf 100616656707747)) (node (lf 7047028805) (lf 981902372551442510) (lf 7047028805) (lf 7047028805)) (node (lf 811083) (lf 1044959922884509788) (lf 811083) (lf 811083)) (node (lf 3178821) (lf 936849887898042394) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 8191093047033168429088) (lf 1335429)) (node (lf 3825606697) (lf 131952938975276) (lf 3825606697) (lf 3825606697)) (node (lf 14698504387) (lf 1135024762164019286) (lf 14698504387) (lf 14698504387)) (node (lf 7584194637) (lf 936831195260567564) (lf 7584194637) (lf 7584194637))) (node (node (lf 9597722763) (lf 3408255) (lf 1153024869706203172) (lf 9597722763)) (node (lf 34637770711055) (lf 14630715482) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564352149) (lf 140752723230734) (lf 14564352149) (lf 14564352149)) (node (lf 111830139851395718072385586) (lf 1153011674090078222) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7748434236364146507923) (lf 1035922479140667399) (lf 8191327243009885143088) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 1035922480349102124) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610379350171) (lf 1022418281489170468) (lf 122610379350171) (lf 122610379350171)) (node (lf 9445872513900345131196) (lf 747678906165018644) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12684894349) (lf 119855693643854) (lf 990906280519106630) (lf 12684894349)) (node (lf 103366442483872) (lf 9372080996614564446262) (lf 103366442483872) (lf 103366442483872)) (node (lf 108203214782563297027211302) (lf 999902478013808700) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211553) (lf 6936768487716607623190) (lf 3211553) (lf 3211553)))) (node (node (node (lf 303109) (lf 3490145) (lf 828750296527601696) (lf 303109)) (node (lf 3020251171) (lf 102266795671606) (lf 3020251171) (lf 3020251171)) (node (lf 114912724082829) (lf 138546787582052) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211047) (lf 7969732107153134878732) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731940491) (lf 12482723845) (lf 8117360117232259432486) (lf 9731940491)) (node (lf 62125695688749) (lf 17046683768) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098999269451923604) (lf 1044959918052671508) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2007157) (lf 1153024868229808142) (lf 2007157) (lf 2007157))) (node (node (lf 963870385950048390) (lf 1035923580867362862) (lf 140751448506424) (lf 963870385950048390)) (node (lf 12416639145) (lf 9371783754641110941742) (lf 12416639145) (lf 12416639145)) (node (lf 14832853197) (lf 1022418281623388198) (lf 14832853197) (lf 14832853197)) (node (lf 1148555360443678942) (lf 8191201126827155750932) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1319057) (lf 1035945571099918422) (lf 1044957173300133982) (lf 1319057)) (node (lf 11953832472922519257092) (lf 981886981401952314) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642343) (lf 124808530001988) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440941) (lf 8560136009401529499670) (lf 3440941) (lf 3440941)))) (node (node (node (lf 204807) (lf 3391851) (lf 140748226281504) (lf 204807)) (node (lf 24741897609229) (lf 126456320278586) (lf 24741897609229) (lf 24741897609229)) (node (lf 43435743043599) (lf 1022408384273760268) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144046262788341934) (lf 936857583540027404) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1187857) (lf 1106020) (lf 999913477626380326) (lf 1187857)) (node (lf 16174686377) (lf 9297978762848117375020) (lf 16174686377) (lf 16174686377)) (node (lf 119311441649815) (lf 1044959918186889238) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 1153042460416114702) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780629) (lf 1144014369970962486) (lf 1044949475376562236) (lf 10805780629)) (node (lf 1548349) (lf 1135002771931299886) (lf 1548349) (lf 1548349)) (node (lf 69825364418639) (lf 114361021259824) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227913) (lf 1153042460818767892) (lf 3227913) (lf 3227913))) (node (node (lf 94569074278532) (lf 126452763508836) (lf 94569074278532) (lf 94569074278532)) (node (lf 127008023060679) (lf 8855419052257054507084) (lf 127008023060679) (lf 127008023060679)) (node (lf 131957033582760) (lf 124809469624414) (lf 131957033582760) (lf 131957033582760)) (node (lf 3359035) (lf 8191345243114743496726) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253509) (lf 3408249) (lf 1153049058693939232) (lf 1253509)) (node (lf 130303739076749) (lf 819278) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080978823225868432) (lf 1022399588314824718) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9445818464107210014928) (lf 6936651389728249266190) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14027202705) (lf 17046683653) (lf 990888681219276848) (lf 14027202705)) (node (lf 7852204069) (lf 8043744281021662281772) (lf 7852204069) (lf 7852204069)) (node (lf 5973401625) (lf 1130500274231050272) (lf 5973401625) (lf 5973401625)) (node (lf 1007707) (lf 936833394820726804) (lf 1007707) (lf 1007707))) (node (node (lf 14698111115) (lf 981896878013235276) (lf 990910671452045374) (lf 14698111115)) (node (lf 69823216705591) (lf 8486466144289054965814) (lf 69823216705591) (lf 69823216705591)) (node (lf 843875) (lf 1022435875017654328) (lf 843875) (lf 843875)) (node (lf 3195157) (lf 8560009908611962896406) (lf 3195157) (lf 3195157))) (node (node (lf 127005338427555) (lf 138547525812344) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270279) (lf 1080983764853276750) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 1130531064717836382) (lf 1941731) (lf 1941731)) (node (lf 3293509) (lf 891797393312825370) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 1044949473094860826) (lf 90119)) (node (lf 8486322021408760414342) (lf 1144052852273938439) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564335817) (lf 1135039055815114830) (lf 14564335817) (lf 14564335817)) (node (lf 2056431) (lf 6493893502061884063756) (lf 2056431) (lf 2056431))) (node (node (lf 1646737) (lf 3187075) (lf 7969786163542802956324) (lf 1646737)) (node (lf 8707709976289488486540) (lf 17046683726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12470404365078690807826) (lf 1022418280012775438) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9445818463007429755056) (lf 936833394418073614) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1812127763) (lf 819749699241558060) (lf 8560172052492199690288) (lf 1812127763)) (node (lf 11363716799950563344404) (lf 9371909854331165917228) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 14564384921) (lf 1022424878290599968) (lf 14564384921) (lf 14564384921)) (node (lf 2056379) (lf 6936696429023057936404) (lf 2056379) (lf 2056379))) (node (node (lf 12684894363) (lf 1080976069681348684) (lf 1044957166320730174) (lf 12684894363)) (node (lf 1432213954964668462) (lf 981884782378696758) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1859747) (lf 103360737296444) (lf 1859747) (lf 1859747)) (node (lf 3162391) (lf 6936714444521079078934) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597575) (lf 3342681) (lf 747685503234785312) (lf 1597575)) (node (lf 12416524455) (lf 102266258800686) (lf 12416524455) (lf 12416524455)) (node (lf 51132458688525) (lf 1144034160576069722) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389501005) (lf 6493974566855176880140) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476787339) (lf 95666437472263) (lf 936857585150640164) (lf 11476787339)) (node (lf 97318524477583) (lf 983140) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443449541) (lf 1022405086275698708) (lf 16443449541) (lf 16443449541)) (node (lf 2007219) (lf 1153012773601722382) (lf 2007219) (lf 2007219))) (node (node (lf 1253525) (lf 94566053412871) (lf 1153049059767681072) (lf 1253525)) (node (lf 828762948696850582) (lf 1144008871808794668) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956933029609626) (lf 1022425978070679588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093884496544902529118) (lf 936845489448812564) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14832607381) (lf 126452897726542) (lf 1153040265150922822) (lf 14832607381)) (node (lf 1153024871049330848) (lf 963872580610670650) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 135805189808295) (lf 140750105632828) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227941) (lf 6936804516513626652694) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1613957) (lf 3457381) (lf 7969840204539308245024) (lf 1613957)) (node (lf 11611234467) (lf 12214632502) (lf 11611234467) (lf 11611234467)) (node (lf 130306960662733) (lf 1135033558257041510) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449927759) (lf 8560081960708442816524) (lf 7449927759) (lf 7449927759))) (node (node (lf 13758734477) (lf 13690830855) (lf 8560118003799113007142) (lf 13758734477)) (node (lf 91882494582086001678942224) (lf 783720898397323308) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775720983) (lf 1022418280549646358) (lf 52232775720983) (lf 52232775720983)) (node (lf 1024117) (lf 936856484162600974) (lf 1024117) (lf 1024117))) (node (node (lf 5972893719) (lf 1144009971790233646) (lf 1153049060304551992) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 981880382318821422) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980353229) (lf 124808529756198) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 936856484565254164) (lf 3162371) (lf 3162371))) (node (node (lf 12013838499) (lf 119855693725786) (lf 1153043564893814872) (lf 12013838499)) (node (lf 13490495683) (lf 1135009369001066554) (lf 13490495683) (lf 13490495683)) (node (lf 62129454227497) (lf 1044959921273897028) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211569) (lf 140747555192854) (lf 3211569) (lf 3211569)))) (node (node (node (lf 335889) (lf 3441009) (lf 8560181050895361425440) (lf 335889)) (node (lf 59927477723149) (lf 13690847308) (lf 59927477723149) (lf 59927477723149)) (node (lf 12322920480632667160590) (lf 124803965501452) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 141303419363537) (lf 8191327223218675843084) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3288473613) (lf 16107217008) (lf 1153043561538371622) (lf 3288473613)) (node (lf 3959873587) (lf 8855274919476792344620) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068439) (lf 1022418280818081818) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783927) (lf 6124994653782087483412) (lf 17114783927) (lf 17114783927))) (node (node (lf 14564139161) (lf 981886982274367546) (lf 8191345264005464424508) (lf 14564139161)) (node (lf 12685107373) (lf 1144009971320422446) (lf 12685107373) (lf 12685107373)) (node (lf 17047478490) (lf 1022439173015715888) (lf 17047478490) (lf 17047478490)) (node (lf 3195149) (lf 8191048005539336503318) (lf 3195149) (lf 3195149))) (node (node (lf 56628540203047) (lf 8053882887) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575462789254) (lf 1135019264605716556) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 909421) (lf 17181573243) (lf 909421) (lf 909421)) (node (lf 3522875) (lf 936836693758312474) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3457357) (lf 1153043560733065242) (lf 286731)) (node (lf 2751782949) (lf 102266124582956) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 981902373222563926) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 6051198665889813790732) (lf 1859755) (lf 1859755))) (node (node (lf 7379454317793767374980) (lf 3416479) (lf 8117396144929766834212) (lf 7379454317793767374980)) (node (lf 26941189349415) (lf 131955757547606) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728659) (lf 1022425976594284558) (lf 1728659) (lf 1728659)) (node (lf 958515) (lf 6493974567954688507918) (lf 958515) (lf 958515))) (node (node (lf 10134659219) (lf 94567060324396) (lf 1153030368069730352) (lf 10134659219)) (node (lf 34638441930775) (lf 9298140892434703007788) (lf 34638441930775) (lf 34638441930775)) (node (lf 51133398278171) (lf 1022438072430329888) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020088513050675347516) (lf 6789140490831622602772) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14832328853) (lf 112158239719431) (lf 990906280384888900) (lf 14832328853)) (node (lf 12685025441) (lf 1135007169977810998) (lf 12685025441) (lf 12685025441)) (node (lf 107598678076771388835266596) (lf 891816086956720188) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293463) (lf 6936723451720333836310) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3473755) (lf 7231916398394055458848) (lf 1335443)) (node (lf 15637749925) (lf 119858445107246) (lf 15637749925) (lf 15637749925)) (node (lf 12249052438445024641036) (lf 1144034160576233562) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175177933) (lf 8191075021639542636556) (lf 16175177933) (lf 16175177933))) (node (node (lf 7453250302387237781643) (lf 11543814188) (lf 140751448342564) (lf 7453250302387237781643)) (node (lf 792729753094504590) (lf 15436021862) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14832672917) (lf 1022418280415428628) (lf 14832672917) (lf 14832672917)) (node (lf 2023603) (lf 8191147080333092323342) (lf 2023603) (lf 2023603))) (node (node (lf 10256777044238889312262) (lf 837765197128482862) (lf 114361557827640) (lf 10256777044238889312262)) (node (lf 1107986675685179542) (lf 7896026214343152943150) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6241869901) (lf 1022435873675477028) (lf 6241869901) (lf 6241869901)) (node (lf 115457101795695841518534718) (lf 936849887495389204) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 990895282853200020) (lf 9060679758) (lf 990910679236706392) (lf 990895282853200020)) (node (lf 13624713411) (lf 1135009369000886330) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 124807857881150) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162407) (lf 846759197478977558) (lf 3162407) (lf 3162407)))) (node (node (node (lf 319495) (lf 3424615) (lf 1153024869437767712) (lf 319495)) (node (lf 12550791339) (lf 138550679928886) (lf 12550791339) (lf 12550791339)) (node (lf 130305886822541) (lf 138001326563388) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 936852085981806604) (lf 7449731119) (lf 7449731119))) (node (node (lf 9961593089371192508422) (lf 638983) (lf 114360349868070) (lf 9961593089371192508422)) (node (lf 132503030849709) (lf 8855220876281263800364) (lf 132503030849709) (lf 132503030849709)) (node (lf 65426780905495) (lf 1022424877619511318) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523817079) (lf 972891878251495438) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825475609) (lf 100064484245558) (lf 936856487249608764) (lf 3825475609)) (node (lf 94905178124557991190806554) (lf 1135002771931119662) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523604059) (lf 1044959919260631078) (lf 8523604059) (lf 8523604059)) (node (lf 3293443) (lf 8560181044298291658772) (lf 3293443) (lf 3293443))) (node (node (lf 8338730055520019054755) (lf 1080983766262743130) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834058006599) (lf 9372080998813587701818) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 1022438074980466758) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375413) (lf 8191246163922941165590) (lf 3375413) (lf 3375413)))) (node (node (node (lf 598057) (lf 3359091) (lf 1044949473497514016) (lf 598057)) (node (lf 97318390292621) (lf 126457528238156) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178579145) (lf 1022435872064864268) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347153) (lf 1153043559793541132) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11879456911) (lf 1089656) (lf 1153022671488221232) (lf 11879456911)) (node (lf 12550824099) (lf 918828888695078956) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571222) (lf 1022435873004388378) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440295481) (lf 675621312126959636) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1270046982567772170) (lf 1080966174210916410) (lf 114362363183166) (lf 1270046982567772170)) (node (lf 139100906021037) (lf 9371783759039157452854) (lf 139100906021037) (lf 139100906021037)) (node (lf 6376071201) (lf 140749300523056) (lf 6376071201) (lf 6376071201)) (node (lf 3326221) (lf 6493974572352735019030) (lf 3326221) (lf 3326221))) (node (node (lf 88859811120685952419553286) (lf 1135033558861054054) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286983) (lf 9298239989218691383372) (lf 5973286983) (lf 5973286983)) (node (lf 1007727) (lf 140751984681048) (lf 1007727) (lf 1007727)) (node (lf 3309887) (lf 7231916395095520575514) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 6936714450018637217824) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 119858310889516) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 9371927891819419615318) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 1153002877862707212) (lf 1941613) (lf 1941613))) (node (node (lf 2885787659) (lf 3539325) (lf 936852087592419364) (lf 2885787659)) (node (lf 26941189316623) (lf 14630551642) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569875) (lf 1022438071222370318) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 1153009475066789902) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 94566926286892) (lf 1044949474571255856) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1135001672419672108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 140754333990944) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719085) (lf 8560027921910960783380) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10805747853) (lf 1144026464598868044) (lf 8191345268403510935620) (lf 10805747853)) (node (lf 17248493745) (lf 9372026953419035902006) (lf 17248493745) (lf 17248493745)) (node (lf 108203214782563847118798918) (lf 1022435875286089788) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244315) (lf 8560036930209727168534) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1089541) (lf 3408225) (lf 8560081971703559094304) (lf 1089541)) (node (lf 8560118009301034123428) (lf 11677925422) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12249124504285601103884) (lf 1144040757645852772) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15906480301) (lf 6936714439023520940044) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017446539126980612) (lf 11678048302) (lf 1153043561404153892) (lf 81000834017446539126980612)) (node (lf 1071953480082833550) (lf 138554572243056) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 990910679371776148) (lf 1022425976996937748) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1859763) (lf 1153022669206519822) (lf 1859763) (lf 1859763))) (node (node (lf 963853893275631750) (lf 981880385338818606) (lf 990906279579582520) (lf 963853893275631750)) (node (lf 8120639529) (lf 9371765740242601426990) (lf 8120639529) (lf 8120639529)) (node (lf 14832853197) (lf 1044959919126413348) (lf 14832853197) (lf 14832853197)) (node (lf 1153061709118619886) (lf 936852086518677524) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1318945) (lf 981902375437156438) (lf 999920077514719324) (lf 1318945)) (node (lf 1613893) (lf 9371909862027747311674) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 127558583386174) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309863) (lf 7969840199041750106134) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3309929) (lf 990879885126254624) (lf 1368199)) (node (lf 6862972516324592599178) (lf 117660227125306) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132620) (lf 1022401787203895308) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718439) (lf 114358605037580) (lf 17114718439) (lf 17114718439))) (node (node (lf 79174434898054) (lf 14630469639) (lf 936856485773213734) (lf 79174434898054)) (node (lf 11879686313) (lf 6863008545114027376684) (lf 11879686313) (lf 11879686313)) (node (lf 122610110881991) (lf 1022438071759241238) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800679) (lf 140751448162318) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780631) (lf 1135007170581987382) (lf 972891881338503228) (lf 10805780631)) (node (lf 1126003273486385306) (lf 9371927869829187059758) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 52232909938767) (lf 1022420481317765168) (lf 52232909938767) (lf 52232909938767)) (node (lf 3383707) (lf 1044949472692207636) (lf 3383707) (lf 3383707))) (node (node (lf 88255274378863047984037892) (lf 1135026961791287386) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 9298122895628379537484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404873) (lf 124809066971224) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424567) (lf 1044949472826425366) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384583) (lf 3506547) (lf 8560280130087163756576) (lf 1384583)) (node (lf 103915728511117) (lf 139651667968076) (lf 103915728511117) (lf 103915728511117)) (node (lf 1080978823225868432) (lf 1044959917515800588) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419314353) (lf 1153002877996924942) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14026940557) (lf 16912523388) (lf 8560136023695180660784) (lf 14026940557)) (node (lf 4094107685) (lf 981879282807193644) (lf 4094107685) (lf 4094107685)) (node (lf 1777753) (lf 1022407286104293408) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466033208) (lf 8191029990041315360788) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12550627475) (lf 112159246368844) (lf 122059750096958) (lf 12550627475)) (node (lf 2072765) (lf 9371864823832450269238) (lf 2072765) (lf 2072765)) (node (lf 193520355442720) (lf 124806918291512) (lf 193520355442720) (lf 193520355442720)) (node (lf 3260687) (lf 936836693489877014) (lf 3260687) (lf 3260687))) (node (node (lf 100617059377319) (lf 1135039056419192944) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047159881) (lf 1135024762163740750) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 140752723869788) (lf 614443) (lf 614443)) (node (lf 3195205) (lf 1153022670011826202) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 8560027928508030550048) (lf 1597573)) (node (lf 7046832169) (lf 11543707692) (lf 7046832169) (lf 7046832169)) (node (lf 14698504331) (lf 1144031961552978006) (lf 14698504331) (lf 14698504331)) (node (lf 7584194605) (lf 8191029985643268849676) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403029131) (lf 3441023) (lf 114360215650340) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 138553095848026) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14161584277) (lf 140747018821646) (lf 14161584277) (lf 14161584277)) (node (lf 2023669) (lf 7305658328797149446158) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 1035922481355735084) (lf 1153040263674527792) (lf 1220629)) (node (lf 101717107859607) (lf 9298194935630231552044) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 846766896543399972) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513900345000124) (lf 936839991890591764) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832377997) (lf 119855827861582) (lf 999913479773864006) (lf 14832377997)) (node (lf 140750106329264) (lf 918836585276473402) (lf 140750106329264) (lf 140750106329264)) (node (lf 131407277777095) (lf 1022439173821022268) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244321) (lf 936845489583030294) (lf 3244321) (lf 3244321)))) (node (node (node (lf 565253) (lf 3514795) (lf 936849888300695584) (lf 565253)) (node (lf 3959791659) (lf 112162400469046) (lf 3959791659) (lf 3959791659)) (node (lf 112713566560397) (lf 139646433427556) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523751535) (lf 1153011673955860492) (lf 8523751535) (lf 8523751535))) (node (node (lf 11610988683) (lf 12482723847) (lf 8191147093527231856678) (lf 11610988683)) (node (lf 62125695688745) (lf 139654889193596) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098999269854576788) (lf 140752723279892) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8389599349) (lf 114358739255310) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 1080959577006932014) (lf 1153040264211398712) (lf 1253401)) (node (lf 12416639129) (lf 8043699246124900122670) (lf 12416639129) (lf 12416639129)) (node (lf 16980353243) (lf 846767996055027750) (lf 16980353243) (lf 16980353243)) (node (lf 17249067261) (lf 1153024868632461332) (lf 17249067261) (lf 17249067261))) (node (node (lf 1335331) (lf 1080981567373705302) (lf 140752388227166) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 9298140900131284402234) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243913) (lf 1022435875822960708) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457325) (lf 1153024868766679062) (lf 3457325) (lf 3457325)))) (node (node (node (lf 335879) (lf 3457387) (lf 7305793446681575456800) (lf 335879)) (node (lf 33538393350181) (lf 131953878499386) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232104501263) (lf 1022413881831981068) (lf 52232104501263) (lf 52232104501263)) (node (lf 1974385) (lf 999913475881549836) (lf 1974385) (lf 1974385))) (node (node (lf 1140973581) (lf 15435874309) (lf 1044949473900167206) (lf 1140973581)) (node (lf 16174686353) (lf 9371765739143089799212) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415255) (lf 140752723296278) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798647) (lf 1153043559927758862) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393365) (lf 918836587491065914) (lf 140751448539196) (lf 12416393365)) (node (lf 4094124077) (lf 1144009971320258606) (lf 4094124077) (lf 4094124077)) (node (lf 140202699612375) (lf 124808529838128) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260681) (lf 1153043560330412052) (lf 3260681) (lf 3260681))) (node (node (lf 94569275629700) (lf 126452897726564) (lf 94569275629700) (lf 94569275629700)) (node (lf 127008023044291) (lf 981896877006602316) (lf 127008023044291) (lf 127008023044291)) (node (lf 1080992019110232232) (lf 138003609157726) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3391803) (lf 1153042460952985622) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384581) (lf 3424633) (lf 936839992964333604) (lf 1384581)) (node (lf 130304812884109) (lf 15435874382) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728595) (lf 1022405085873045518) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014896) (lf 7305586271203111387150) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7674638256168252850316) (lf 17046741118) (lf 999895880608235568) (lf 7674638256168252850316)) (node (lf 4093943829) (lf 8486466138791496826924) (lf 4093943829) (lf 4093943829)) (node (lf 8120901705) (lf 1022418281220735008) (lf 8120901705) (lf 8120901705)) (node (lf 1007675) (lf 8559982885914686996500) (lf 1007675) (lf 1007675))) (node (node (lf 14698373275) (lf 112159112331340) (lf 999917870841004094) (lf 14698373275)) (node (lf 69823216705583) (lf 8855401025763917086774) (lf 69823216705583) (lf 69823216705583)) (node (lf 811075) (lf 1022438074040942648) (lf 811075) (lf 811075)) (node (lf 3227925) (lf 1153009475603660822) (lf 3227925) (lf 3227925))) (node (node (lf 127005875298467) (lf 139646433427461) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012103) (lf 1135026961187029070) (lf 15638012103) (lf 15638012103)) (node (lf 2056429) (lf 140752723886174) (lf 2056429) (lf 2056429)) (node (lf 3342661) (lf 114359544561690) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 140751448260634) (lf 155655)) (node (lf 8486322024707362447494) (lf 1144052852877934716) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 15638077641) (lf 138546787582030) (lf 15638077641) (lf 15638077641)) (node (lf 1958091) (lf 936826797213990924) (lf 1958091) (lf 1958091))) (node (node (lf 1384601) (lf 3219847) (lf 8560081973902582349860) (lf 1384601)) (node (lf 8707709974640019669132) (lf 119861129461846) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761491) (lf 846754801915494414) (lf 1761491) (lf 1761491)) (node (lf 974965) (lf 1153006176531857422) (lf 974965) (lf 974965))) (node (node (lf 3422740499) (lf 837764097616855084) (lf 1153029268558086192) (lf 3422740499)) (node (lf 1499191) (lf 981879283478380588) (lf 1499191) (lf 1499191)) (node (lf 119311374549144) (lf 1022425977802244128) (lf 119311374549144) (lf 119311374549144)) (node (lf 2072701) (lf 936836693355659284) (lf 2072701) (lf 2072701))) (node (node (lf 14832378011) (lf 1080976069815566412) (lf 140752387293246) (lf 14832378011)) (node (lf 12685090993) (lf 9371927874227233570870) (lf 12685090993) (lf 12685090993)) (node (lf 57731139018789) (lf 124807186726972) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211543) (lf 936838892513165334) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3359067) (lf 936839992695898144) (lf 1204363)) (node (lf 15637749927) (lf 112161863598126) (lf 15637749927) (lf 15637749927)) (node (lf 51132458639373) (lf 9371981937213971415130) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389500973) (lf 7231844329804901122060) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624270987) (lf 117656804573189) (lf 990906278237405220) (lf 13624270987)) (node (lf 131403519221903) (lf 16912449636) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564237461) (lf 1022407285298987028) (lf 14564237461) (lf 14564237461)) (node (lf 2056439) (lf 7231916388498450808846) (lf 2056439) (lf 2056439))) (node (node (lf 10256632912558071889926) (lf 1135001673023848492) (lf 936852088934596664) (lf 10256632912558071889926)) (node (lf 1107986675685277862) (lf 9372080991117006307372) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224362949183415074970) (lf 114360215953444) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093884496544902529086) (lf 8560081965106489327636) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14832607373) (lf 131950321729614) (lf 8191345269503022563398) (lf 14832607373)) (node (lf 1597507) (lf 981886979388588090) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394310) (lf 140752723607612) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260709) (lf 936849887629606934) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3539301) (lf 8117414157129253093408) (lf 1105927)) (node (lf 12550774955) (lf 126456051843126) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301325) (lf 1144040757646000230) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927727) (lf 1153018271025725452) (lf 7449927727) (lf 7449927727))) (node (node (lf 7527046280383705464964) (lf 13691314252) (lf 1153022670817132582) (lf 7527046280383705464964)) (node (lf 11216124826914795094032) (lf 7895990184446622285868) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48934106488855) (lf 846759199962005526) (lf 48934106488855) (lf 48934106488855)) (node (lf 958565) (lf 1153029266276384782) (lf 958565) (lf 958565))) (node (node (lf 2214797333) (lf 1144009971924451374) (lf 114361826263100) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 95664223141934) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 1022435873809694758) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 8560172037099036901396) (lf 3195139) (lf 3195139))) (node (node (lf 11476983971) (lf 119855827943514) (lf 8560289170271767347292) (lf 11476983971)) (node (lf 13758931139) (lf 1144016568390025274) (lf 13758931139) (lf 13758931139)) (node (lf 66527500738633) (lf 140752723673156) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244337) (lf 936856484699471894) (lf 3244337) (lf 3244337)))) (node (node (node (lf 598033) (lf 3457393) (lf 972891879459455008) (lf 598033)) (node (lf 90673421238059478307651620) (lf 117661435084876) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322920488879339945998) (lf 1022424876948422668) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 141303419363505) (lf 1153040261258608652) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288604689) (lf 16107044871) (lf 1153049059096592422) (lf 3288604689)) (node (lf 12550856883) (lf 837764096744439852) (lf 12550856883) (lf 12550856883)) (node (lf 135804116066455) (lf 846761398985261082) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 6493929535256949604372) (lf 16577781975) (lf 16577781975))) (node (node (lf 7969822190145161576596) (lf 102263507681338) (lf 1153042463503122492) (lf 7969822190145161576596)) (node (lf 1548475) (lf 9372080992216517935150) (lf 1548475) (lf 1548475)) (node (lf 17047478486) (lf 1044959919931719728) (lf 17047478486) (lf 17047478486)) (node (lf 3244301) (lf 8559982887014198624278) (lf 3244301) (lf 3244301))) (node (node (lf 88858040197222780681601030) (lf 138547391594596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 1144026463994675276) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893003) (lf 1022438076188426328) (lf 893003) (lf 893003)) (node (lf 3162431) (lf 8560009910810986151962) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548875) (lf 3490125) (lf 6125057710773940551712) (lf 548875)) (node (lf 3288670247) (lf 112161729380396) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 8855419057754612645974) (lf 5302231115) (lf 5302231115)) (node (lf 2056395) (lf 6936642381429482881036) (lf 2056395) (lf 2056395))) (node (node (lf 1138699) (lf 3441021) (lf 8560118002699601379364) (lf 1138699)) (node (lf 34637904994347) (lf 14362280022) (lf 34637904994347) (lf 34637904994347)) (node (lf 14698602707) (lf 114358739558414) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 7231844330904412749838) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 963864887317676076) (lf 972891880533196848) (lf 10403094675)) (node (lf 31339772698647) (lf 9371927868729675431980) (lf 31339772698647) (lf 31339772698647)) (node (lf 50033349713947) (lf 1022439171941974048) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020088513050675216444) (lf 7231862348601457147924) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12684845197) (lf 112159246712908) (lf 999913479639646276) (lf 12684845197)) (node (lf 17248526513) (lf 1144014369366769718) (lf 17248526513) (lf 17248526513)) (node (lf 1892455) (lf 114361826566204) (lf 1892455) (lf 1892455)) (node (lf 3326231) (lf 7305658333195195957270) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3490139) (lf 936845490254118944) (lf 1597587)) (node (lf 12416589993) (lf 11677761582) (lf 12416589993) (lf 12416589993)) (node (lf 12249124496039062568972) (lf 9372081016405773746266) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177901) (lf 8560009903114404757516) (lf 16175177901) (lf 16175177901))) (node (node (lf 1155085) (lf 11543830572) (lf 8191327236412815376420) (lf 1155085)) (node (lf 1071953480082866342) (lf 138553901154406) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16443482261) (lf 846758100450377748) (lf 16443482261) (lf 16443482261)) (node (lf 2056419) (lf 8560081961807954444302) (lf 2056419) (lf 2056419))) (node (node (lf 118209782161559) (lf 918829990421299246) (lf 140749836894264) (lf 118209782161559)) (node (lf 1107986125593821334) (lf 8486322024702932336686) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8389369947) (lf 1022438072698765348) (lf 8389369947) (lf 8389369947)) (node (lf 141304358953183) (lf 8117396136133673811988) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 990895282853200012) (lf 138547391594574) (lf 999917878491463768) (lf 990895282853200012)) (node (lf 13624729795) (lf 1144016568389845050) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 13959454782) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211559) (lf 7231970436092025864214) (lf 3211559) (lf 3211559)))) (node (node (node (lf 581639) (lf 3457383) (lf 882793492458749984) (lf 581639)) (node (lf 11745452171) (lf 139650191573046) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 1022395190134030348) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194343) (lf 7969840193544191967244) (lf 16175194343) (lf 16175194343))) (node (node (lf 81605370723237347941498886) (lf 1105998) (lf 990883183661137958) (lf 81605370723237347941498886)) (node (lf 11879702697) (lf 783720901215895596) (lf 11879702697) (lf 11879702697)) (node (lf 103367511432038939215151174) (lf 1022425977131155478) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147495) (lf 990906276761010190) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972959257) (lf 1035927978913873974) (lf 1153029269363392572) (lf 5972959257)) (node (lf 102816351084699) (lf 8855419035764380090414) (lf 102816351084699) (lf 102816351084699)) (node (lf 6376054863) (lf 140752723427366) (lf 6376054863) (lf 6376054863)) (node (lf 3326211) (lf 1153030366190682132) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 1080983766396960858) (lf 1351717) (lf 1351717)) (node (lf 56630151012419) (lf 1080976068271784012) (lf 56630151012419) (lf 56630151012419)) (node (lf 108807456308923179341512744) (lf 1022439174492110918) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424565) (lf 1153030366324899862) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760605869320014184452) (lf 3391859) (lf 140751448309792) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 131955086458956) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178579089) (lf 1022438071088152588) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419347121) (lf 1153049057351761932) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14026940559) (lf 983047) (lf 936852088397725744) (lf 14026940559)) (node (lf 12550824083) (lf 8855355984270085161004) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 1022438072027676698) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66527500640313) (lf 7305586274501646270484) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1270064574753816586) (lf 102263642062906) (lf 999906875724562494) (lf 1270064574753816586)) (node (lf 16980091067) (lf 918834386253217846) (lf 16980091067) (lf 16980091067)) (node (lf 6241853473) (lf 140754334122032) (lf 6241853473) (lf 6241853473)) (node (lf 3162383) (lf 6789122477532624715798) (lf 3162383) (lf 3162383))) (node (node (lf 88859811120685952352403462) (lf 1135033558995271782) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047028807) (lf 1135019264605880396) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 140752723837016) (lf 909387) (lf 909387)) (node (lf 3350935) (lf 936845489851465754) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 738678303980027936) (lf 1138821)) (node (lf 3825541157) (lf 11543543852) (lf 3825541157) (lf 3825541157)) (node (lf 14698520779) (lf 1035945568885309526) (lf 14698520779) (lf 14698520779)) (node (lf 7584194661) (lf 5903633720499123699724) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812062219) (lf 3359103) (lf 7969840206738331500580) (lf 1812062219)) (node (lf 34637904994319) (lf 126458467762266) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832836819) (lf 1044959917650018318) (lf 14832836819) (lf 14832836819)) (node (lf 811059) (lf 6493992582353198022670) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 94564711235591) (lf 140751448440880) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 1144008871808630828) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584816600607743361050) (lf 1022408385884373028) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304224522429) (lf 1153011674492731412) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12684894357) (lf 117656670355534) (lf 1153043563551637572) (lf 12684894357)) (node (lf 17248493729) (lf 1135007169977974838) (lf 17248493729) (lf 17248493729)) (node (lf 108203214782563847118798886) (lf 990895278759051324) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277083) (lf 1153012774138593302) (lf 3277083) (lf 3277083)))) (node (node (node (lf 106501) (lf 3440993) (lf 1153018272367902752) (lf 106501)) (node (lf 1400875) (lf 138550143057966) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1135039055815114852) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135039063399170220) (lf 7231862344203410636812) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 9887797121270128132100) (lf 12214255623) (lf 1153049058962374692) (lf 9887797121270128132100)) (node (lf 1071952929991475342) (lf 139654083887216) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269854691476) (lf 124808529608724) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1728691) (lf 936852086116024334) (lf 1728691) (lf 1728691))) (node (node (lf 7896026202252887867526) (lf 95666437914670) (lf 999913478834339896) (lf 7896026202252887867526)) (node (lf 8120639513) (lf 837765194913890350) (lf 8120639513) (lf 8120639513)) (node (lf 16980353243) (lf 140752723410980) (lf 16980353243) (lf 16980353243)) (node (lf 1153061709118619870) (lf 7969840197942238478356) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 158331889188880) (lf 981902375571374166) (lf 1044956073788506204) (lf 158331889188880)) (node (lf 55530505150531) (lf 981886980059775034) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273498697) (lf 17181728830) (lf 57731273498697) (lf 57731273498697)) (node (lf 3326247) (lf 8117414151631694954518) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1630343) (lf 3342697) (lf 999887084515213344) (lf 1630343)) (node (lf 1417261) (lf 119859250413626) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 1022405085738827788) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 999876089398935564) (lf 16040911023) (lf 16040911023))) (node (node (lf 95667176464518) (lf 14630838362) (lf 972891879862108198) (lf 95667176464518)) (node (lf 11879686289) (lf 8043600165833586163756) (lf 11879686289) (lf 11879686289)) (node (lf 135804653084887) (lf 1022439171270885398) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800663) (lf 1153040261392826382) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393367) (lf 1144014369366392837) (lf 990906279848017980) (lf 12416393367)) (node (lf 9224218816401005428890) (lf 1035923578652753966) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451415) (lf 124806381420592) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178761) (lf 140751448211476) (lf 3178761) (lf 3178761))) (node (node (lf 774711505958748292) (lf 1135026961925505114) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98531217821732469624815622) (lf 9371909871923351961676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404841) (lf 124809335406684) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277113) (lf 140751448227862) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646727) (lf 3252619) (lf 1153042461624074272) (lf 1646727)) (node (lf 130304007577741) (lf 14362001486) (lf 130304007577741) (lf 130304007577741)) (node (lf 131955422757008) (lf 140752723214348) (lf 131955422757008) (lf 131955422757008)) (node (lf 132506789224625) (lf 5903633721598635327502) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879587985) (lf 16912449543) (lf 1153024870511509552) (lf 11879587985)) (node (lf 4094107669) (lf 1135001672419491884) (lf 4094107669) (lf 4094107669)) (node (lf 5973401673) (lf 1022408385615937568) (lf 5973401673) (lf 5973401673)) (node (lf 1024123) (lf 8559964871516177481748) (lf 1024123) (lf 1024123))) (node (node (lf 14698111123) (lf 963882479369502796) (lf 127557308317758) (lf 14698111123)) (node (lf 16980091053) (lf 1144014369366589494) (lf 16980091053) (lf 16980091053)) (node (lf 193520221224992) (lf 1022424879901212728) (lf 193520221224992) (lf 193520221224992)) (node (lf 3293455) (lf 7969714098252183502870) (lf 3293455) (lf 3293455))) (node (node (lf 127005338443943) (lf 1135039056553410672) (lf 127005338443943) (lf 127005338443943)) (node (lf 13490512069) (lf 1144031961552699470) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 140754334482524) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227973) (lf 8191201130125690634266) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 1153011675298037792) (lf 1138823)) (node (lf 7046897705) (lf 138550008840236) (lf 7046897705) (lf 7046897705)) (node (lf 981896882577490058) (lf 9372081014206750490710) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8389501029) (lf 8559964867118130970636) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476770955) (lf 3473791) (lf 999889283538468900) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 139652607492186) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832836805) (lf 140754333843470) (lf 14832836805) (lf 14832836805)) (node (lf 2056437) (lf 936839991487938574) (lf 2056437) (lf 2056437))) (node (node (lf 1243006692703223812) (lf 1080958477495304236) (lf 8191345257408394657840) (lf 1243006692703223812)) (node (lf 135802102669463) (lf 9371981911925203976236) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245001371) (lf 1022420480512458788) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445872513899808129212) (lf 1153012774004375572) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14832607393) (lf 8926298190) (lf 1044949476047650886) (lf 14832607393)) (node (lf 140750106329248) (lf 8855355991966666555450) (lf 140750106329248) (lf 140750106329248)) (node (lf 135805324288199) (lf 1130525564877914172) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277089) (lf 8191147084731138834454) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1155205) (lf 3375461) (lf 8560118000500578123808) (lf 1155205)) (node (lf 3154468899) (lf 12214452278) (lf 3154468899) (lf 3154468899)) (node (lf 121510062301381) (lf 1144052852273938532) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211023) (lf 7231916387398939181068) (lf 7584211023) (lf 7584211023))) (node (node (lf 13758472331) (lf 12483354682) (lf 8560081975002093977638) (lf 13758472331)) (node (lf 62125695688721) (lf 6715398563727063498796) (lf 62125695688721) (lf 62125695688721)) (node (lf 1761367) (lf 1022405086409916438) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 990869989521604622) (lf 8121131109) (lf 8121131109))) (node (node (lf 1677910037) (lf 1080959577141149742) (lf 8191345261806441168952) (lf 1677910037)) (node (lf 101717040758936) (lf 918829988206706734) (lf 101717040758936) (lf 101717040758936)) (node (lf 16980353229) (lf 124805710331942) (lf 16980353229) (lf 16980353229)) (node (lf 17249067249) (lf 114359141908500) (lf 17249067249) (lf 17249067249))) (node (node (lf 2617548835) (lf 117656804851798) (lf 140753059315816) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 9371927876426256826426) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243881) (lf 1022438074846249028) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522861) (lf 114359276126230) (lf 3522861) (lf 3522861)))) (node (node (node (lf 204805) (lf 3285391) (lf 936856485370560544) (lf 204805)) (node (lf 26941055082509) (lf 12483231802) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028197523471) (lf 1022418279878557708) (lf 61028197523471) (lf 61028197523471)) (node (lf 1657386792662171752) (lf 1044949472155336716) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2214731791) (lf 15435874311) (lf 140751448358950) (lf 2214731791)) (node (lf 8855234388183685070992) (lf 7527109346167288709164) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609976631447) (lf 1022405086678351898) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 1153049057485979662) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563877013) (lf 102263507501114) (lf 8117540273311982485564) (lf 14563877013)) (node (lf 8389107771) (lf 9298194936729743179822) (lf 8389107771) (lf 8389107771)) (node (lf 139652943790294) (lf 114361021456432) (lf 139652943790294) (lf 139652943790294)) (node (lf 3293449) (lf 1153049057888632852) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 131950321729636) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 1035940071327170636) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108541313192) (lf 127558584238184) (lf 128108541313192) (lf 128108541313192)) (node (lf 3440955) (lf 8560289131788860375062) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646725) (lf 3449251) (lf 6789194542823244169252) (lf 1646725)) (node (lf 6936768500368374268044) (lf 16107044942) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107619411) (lf 1022407284896333838) (lf 6107619411) (lf 6107619411)) (node (lf 8892402629997261095088) (lf 936831195394785294) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1204243) (lf 17046683655) (lf 140749300023344) (lf 1204243)) (node (lf 7852040213) (lf 8855401020266358947884) (lf 7852040213) (lf 7852040213)) (node (lf 8120901657) (lf 846764697520144416) (lf 8120901657) (lf 8120901657)) (node (lf 2072827) (lf 6051252713483388846100) (lf 2072827) (lf 2072827))) (node (node (lf 981886983751221386) (lf 112159246549068) (lf 140751984590910) (lf 981886983751221386)) (node (lf 69823216672815) (lf 963870383869182006) (lf 69823216672815) (lf 69823216672815)) (node (lf 811043) (lf 1022439173552586808) (lf 811043) (lf 811043)) (node (lf 3277077) (lf 6125057705276382412822) (lf 3277077) (lf 3277077))) (node (node (lf 127005875364007) (lf 139646903238776) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399365) (lf 1144034160575987790) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 140754334498910) (lf 1941707) (lf 1941707)) (node (lf 3162439) (lf 1044919782925123610) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548871) (lf 3375437) (lf 1153040262198132762) (lf 548871)) (node (lf 8486322024707295297670) (lf 95669054717996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638143177) (lf 139646433427534) (lf 15638143177) (lf 15638143177)) (node (lf 1958059) (lf 1152999579327774732) (lf 1958059) (lf 1958059))) (node (node (lf 1646745) (lf 3375485) (lf 1153018272636338212) (lf 1646745)) (node (lf 8707709976289488437388) (lf 14362116182) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1794259) (lf 1022420479036063758) (lf 1794259) (lf 1794259)) (node (lf 958563) (lf 6051252710184853962766) (lf 958563) (lf 958563))) (node (node (lf 5570224147) (lf 918828890909671468) (lf 936857585955946544) (lf 5570224147)) (node (lf 31339772796967) (lf 8855419034664868462636) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 124808529707040) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 7969714097152671875092) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10403094669) (lf 112158239719429) (lf 140753058463806) (lf 10403094669)) (node (lf 12685090977) (lf 1035927976699265078) (lf 12685090977) (lf 12685090977)) (node (lf 107598678076773038304280644) (lf 882808887701962812) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227927) (lf 8191093041535610290198) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3391835) (lf 8560036935707285307424) (lf 1335435)) (node (lf 11879653541) (lf 11677581358) (lf 11879653541) (lf 11879653541)) (node (lf 59929625468941) (lf 9372026973210245202010) (lf 59929625468941) (lf 59929625468941)) (node (lf 7315497005) (lf 936836692818788364) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476885643) (lf 138547391594503) (lf 999913477492162596) (lf 11476885643)) (node (lf 96218744414351) (lf 17046683748) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443449493) (lf 1022408384810631188) (lf 16443449493) (lf 16443449493)) (node (lf 2023651) (lf 936845489046159374) (lf 2023651) (lf 2023651))) (node (node (lf 10256777027746147745798) (lf 1135001672419213319) (lf 8117414170323392626744) (lf 10256777027746147745798)) (node (lf 1107986675685277846) (lf 6863008546213539004462) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956382669815962) (lf 124808529739812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884496544902398014) (lf 1153018271562596372) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 846764701211852940) (lf 131950455947342) (lf 1153042464174211142) (lf 846764701211852940)) (node (lf 4765294659) (lf 1080966172667134010) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 140754334220348) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309861) (lf 8560117995003019984918) (lf 3309861) (lf 3309861)))) (node (node (node (lf 122887) (lf 3359079) (lf 8191201133424225517600) (lf 122887)) (node (lf 11611234443) (lf 131953610063926) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 9372081023002843512934) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735119) (lf 936849886958518284) (lf 8523735119) (lf 8523735119))) (node (node (lf 1171471) (lf 638981) (lf 936852087726637094) (lf 1171471)) (node (lf 11216124826914660876304) (lf 8043564137036567134252) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 47834326425623) (lf 1022420479572934678) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072821) (lf 936857583674245134) (lf 2072821) (lf 2072821))) (node (node (lf 3825410069) (lf 837769590141796357) (lf 999902477678002236) (lf 3825410069)) (node (lf 94905178124558541550600218) (lf 1035923578652573742) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376087639) (lf 1022438072832983078) (lf 6376087639) (lf 6376087639)) (node (lf 3227907) (lf 1153029266679037972) (lf 3227907) (lf 3227907))) (node (node (lf 12013854883) (lf 1035947769988956250) (lf 1153043565162250332) (lf 12013854883)) (node (lf 918844288368394372) (lf 1135009369001230394) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500738601) (lf 124808530018374) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260721) (lf 8191237156723686408214) (lf 3260721) (lf 3260721)))) (node (node (node (lf 335897) (lf 3482023) (lf 990906277968969760) (lf 335897)) (node (lf 90673421238057828838834188) (lf 119860458373196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920488879339913230) (lf 1022425976460066828) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507191877809) (lf 8191345237617185357836) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9731956877) (lf 16107233392) (lf 936849889374437424) (lf 9731956877)) (node (lf 12282388643) (lf 9371783753541599313964) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571270) (lf 1022424877887946778) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 6789077440436839301140) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 1035930177937129530) (lf 1153043563014766652) (lf 1269787)) (node (lf 16980091067) (lf 837769592960401462) (lf 16980091067) (lf 16980091067)) (node (lf 6376104025) (lf 140749300326448) (lf 6376104025) (lf 6376104025)) (node (lf 3260685) (lf 6051252714582900473878) (lf 3260685) (lf 3260685))) (node (node (lf 88859811084653856798556166) (lf 1080990363466727526) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 8855473095452583051340) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 1022439175700070488) (lf 892971) (lf 892971)) (node (lf 3244351) (lf 936838892781600794) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 286739) (lf 3359055) (lf 6493992592248802672672) (lf 286739)) (node (lf 3825541159) (lf 11543363628) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 981902374564741206) (lf 6107537483) (lf 6107537483)) (node (lf 1663147) (lf 7231790286609372577804) (lf 1663147) (lf 1663147))) (node (node (lf 1006739467) (lf 3473789) (lf 1153022670682914852) (lf 1006739467)) (node (lf 26941189349391) (lf 138552827412566) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430134419) (lf 124808529559566) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 936836692953006094) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 981879285692973100) (lf 990906279042711600) (lf 10403111059)) (node (lf 34638307581975) (lf 1080958476085919788) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961290) (lf 1044959918857977888) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14020088513050138345532) (lf 936838892378947604) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14832328845) (lf 1135019265209892940) (lf 1044949475913433156) (lf 14832328845)) (node (lf 17248526497) (lf 1035927977907241014) (lf 17248526497) (lf 17248526497)) (node (lf 57731273252903) (lf 124808529936444) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162395) (lf 936839992024809494) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3318163) (lf 8117360113933724549152) (lf 1597603)) (node (lf 15637815465) (lf 126455514972206) (lf 15637815465) (lf 15637815465)) (node (lf 12249124504285601153036) (lf 126451891093604) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16980484301) (lf 1153009474932572172) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887652990688889487364) (lf 11677319173) (lf 8191345250811324891172) (lf 9887652990688889487364)) (node (lf 8781442908838841073806) (lf 139653412798566) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443285653) (lf 1022420479438716948) (lf 16443285653) (lf 16443285653)) (node (lf 2056403) (lf 1153018271159943182) (lf 2056403) (lf 2056403))) (node (node (lf 118209782145171) (lf 95666437734446) (lf 936856486981173304) (lf 118209782145171)) (node (lf 1515577) (lf 819750797746552878) (lf 1515577) (lf 1515577)) (node (lf 68725718605901) (lf 1022439172210409508) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304358887647) (lf 8560117993903508357140) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 990895282450497676) (lf 138547525812302) (lf 1044953874765250648) (lf 990895282450497676)) (node (lf 14161600707) (lf 8043744288718243676218) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 15235416126) (lf 1908841) (lf 1908841)) (node (lf 3227943) (lf 7305757412386998288406) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1171591) (lf 3178857) (lf 114359947214880) (lf 1171591)) (node (lf 12550758563) (lf 112162668904506) (lf 12550758563) (lf 12550758563)) (node (lf 8117504253868195217548) (lf 1022398488668962828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114734831) (lf 8191201122429109239820) (lf 17114734831) (lf 17114734831))) (node (node (lf 96216999387275) (lf 14362402902) (lf 999890383050096678) (lf 96216999387275)) (node (lf 11879702673) (lf 9297942734051098345516) (lf 11879702673) (lf 11879702673)) (node (lf 122610110882003) (lf 124808529625110) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147479) (lf 999913476015767566) (lf 8121147479) (lf 8121147479))) (node (node (lf 5973155865) (lf 1080963975053443126) (lf 936857586761252924) (lf 5973155865)) (node (lf 1126003273486450858) (lf 981880384332185646) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 8523604055) (lf 1022418282294476848) (lf 8523604055) (lf 8523604055)) (node (lf 3416479) (lf 990906277163663380) (lf 3416479) (lf 3416479))) (node (node (lf 6778331173) (lf 119855693889626) (lf 6778331173) (lf 6778331173)) (node (lf 56630687948871) (lf 112158239735884) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751456828358694338600) (lf 1044959921408114758) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473717) (lf 990906277297881110) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1187975) (lf 3424627) (lf 1153040262600785952) (lf 1187975)) (node (lf 103915728511141) (lf 13691191372) (lf 103915728511141) (lf 103915728511141)) (node (lf 131955422757064) (lf 1022439170599796748) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057660081) (lf 7231790287708884205582) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805715085) (lf 1106040) (lf 7969840213335401267248) (lf 10805715085)) (node (lf 837769598262853778) (lf 918828890037256236) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798002144061472918) (lf 1044959918455324698) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466164312) (lf 936831195797438484) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1270064576834265106) (lf 1135009369605242938) (lf 118761215164478) (lf 1270064576834265106)) (node (lf 1548461) (lf 8855355989767643299894) (lf 1548461) (lf 1548461)) (node (lf 193520355475544) (lf 846777891659677752) (lf 193520355475544) (lf 193520355475544)) (node (lf 3211535) (lf 6936696430122569564182) (lf 3211535) (lf 3211535))) (node (node (lf 96218610196643) (lf 1144040758115811430) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973286981) (lf 1144026463994839116) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 1022439175968505948) (lf 909355) (lf 909355)) (node (lf 3547567) (lf 1153018271965249562) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3342675) (lf 936838893184253984) (lf 1204357)) (node (lf 7046766629) (lf 126455380754476) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 1144031961552814166) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 6936651388628737638412) (lf 8389533805) (lf 8389533805))) (node (node (lf 2885902347) (lf 3383707) (lf 8117414159328276348964) (lf 2885902347)) (node (lf 34637770743823) (lf 131956025983066) (lf 34637770743823) (lf 34637770743823)) (node (lf 14564352197) (lf 140747018625038) (lf 14564352197) (lf 14564352197)) (node (lf 679987) (lf 936838891976294414) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 1035922481221517356) (lf 8117540266714912718896) (lf 14161240211)) (node (lf 101717107957927) (lf 8855473077860397006892) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825607806998102042) (lf 1022413883442593828) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445872513900345131228) (lf 6789149498030877360148) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14832378005) (lf 117656804573262) (lf 972891882009591878) (lf 14832378005)) (node (lf 17248428193) (lf 1144014369366933558) (lf 17248428193) (lf 17248428193)) (node (lf 108203214755541699262988326) (lf 1022438074309378108) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178785) (lf 6789194535126662774806) (lf 3178785) (lf 3178785)))) (node (node (node (lf 172037) (lf 3473761) (lf 6936804522011184791584) (lf 172037)) (node (lf 3154485291) (lf 139649654702126) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301387) (lf 1144046255204073572) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 936838891842076684) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270329483268) (lf 12214919222) (lf 6789194543922755797030) (lf 9887797121270329483268)) (node (lf 1450033) (lf 16912449656) (lf 1450033) (lf 1450033)) (node (lf 1098997070428668052) (lf 1022439171136667668) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 9224480056518695862450) (lf 8191201123528620867598) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 963870386017198214) (lf 1035923580733145134) (lf 1044949475108126776) (lf 963870386017198214)) (node (lf 11511308765289750265880) (lf 9297996778346138517550) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1810651) (lf 1022413883576811558) (lf 1810651) (lf 1810651)) (node (lf 1153061709118554334) (lf 8117414150532183326740) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1319065) (lf 117656804687958) (lf 140752254009436) (lf 1319065)) (node (lf 55530505183301) (lf 8855419042361449857082) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498665) (lf 1022425980218163268) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375405) (lf 8191201127926667378710) (lf 3375405) (lf 3375405)))) (node (node (node (lf 139271) (lf 3359083) (lf 1044923081460006944) (lf 139271)) (node (lf 26941055131661) (lf 12483067962) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 1022407284762116108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718383) (lf 936856484028383244) (lf 17114718383) (lf 17114718383))) (node (node (lf 95667109314694) (lf 1089636) (lf 990906278371622950) (lf 95667109314694)) (node (lf 16174686381) (lf 819749698234925100) (lf 16174686381) (lf 16174686381)) (node (lf 122610110881943) (lf 1130525562327777302) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800631) (lf 8191345238716696985614) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877015) (lf 1144014369366392839) (lf 999913479102775356) (lf 14563877015)) (node (lf 1126002723126591642) (lf 95665565499438) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825364451407) (lf 1022424879364341808) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211529) (lf 8191345242015231868948) (lf 3211529) (lf 3211529))) (node (node (lf 92370051022980) (lf 1144034161180262490) (lf 92370051022980) (lf 92370051022980)) (node (lf 98531217821735768226848774) (lf 981896875664425036) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131957033582792) (lf 122059750137950) (lf 131957033582792) (lf 131957033582792)) (node (lf 3309881) (lf 1153040261929697302) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1187973) (lf 3375481) (lf 1153043561135718432) (lf 1187973)) (node (lf 103915460010125) (lf 14630469710) (lf 103915460010125) (lf 103915460010125)) (node (lf 131955422724240) (lf 1022398488803180558) (lf 131955422724240) (lf 131955422724240)) (node (lf 141303419117745) (lf 6124994650483552600078) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14027071633) (lf 16912539772) (lf 114361020956720) (lf 14027071633)) (node (lf 3825508373) (lf 1144008871808450604) (lf 3825508373) (lf 3825508373)) (node (lf 8120901719) (lf 1022413883174158368) (lf 8120901719) (lf 8120901719)) (node (lf 1040507) (lf 6493947549655459119124) (lf 1040507) (lf 1040507))) (node (node (lf 12550627467) (lf 981896877879017548) (lf 17181573182) (lf 12550627467)) (node (lf 34638576148527) (lf 8043744286519220420662) (lf 34638576148527) (lf 34638576148527)) (node (lf 827491) (lf 124808529903672) (lf 827491) (lf 827491)) (node (lf 3178773) (lf 8191075027137100775446) (lf 3178773) (lf 3178773))) (node (node (lf 100617059360931) (lf 138547391594616) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027399367) (lf 119853479051342) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 1044959923018727518) (lf 1958125) (lf 1958125)) (node (lf 3260741) (lf 1153024869035114522) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3227993) (lf 6494001599448057430048) (lf 1204359)) (node (lf 11342766245) (lf 139649520484396) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 1035947767908565082) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 1153003977374351372) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624254603) (lf 3506559) (lf 140748494716964) (lf 13624254603)) (node (lf 97318524510375) (lf 15435874404) (lf 97318524510375) (lf 97318524510375)) (node (lf 16443482329) (lf 1022399588717477908) (lf 16443482329) (lf 16443482329)) (node (lf 2007267) (lf 8117315068041846112270) (lf 2007267) (lf 2007267))) (node (node (lf 10268876947) (lf 1080958476085460999) (lf 1153042462697816112) (lf 10268876947)) (node (lf 100617327796375) (lf 9298239971626505338924) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 124805576114212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9335178535360133824700) (lf 6789194534027151147028) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12684796045) (lf 9060515918) (lf 140751448621126) (lf 12684796045)) (node (lf 140750106263712) (lf 918836586618650682) (lf 140750106263712) (lf 140750106263712)) (node (lf 128108608413863) (lf 1044938474623098940) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178789) (lf 8560081966206000955414) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1220741) (lf 3391845) (lf 1153022670414479392) (lf 1220741)) (node (lf 3959808043) (lf 117659958689846) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323589) (lf 1080990362460094566) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584210991) (lf 936845488911941644) (lf 7584210991) (lf 7584210991))) (node (node (lf 11611021453) (lf 13690830853) (lf 1153018272770555942) (lf 11611021453)) (node (lf 62125695672337) (lf 6862972516317008347180) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106587207) (lf 1022407285433204758) (lf 48934106587207) (lf 48934106587207)) (node (lf 991349) (lf 999877188910563342) (lf 991349) (lf 991349))) (node (node (lf 2214797335) (lf 95666438078510) (lf 1153042463234687032) (lf 2214797335)) (node (lf 1531963) (lf 918829989548884014) (lf 1531963) (lf 1531963)) (node (lf 1810637) (lf 1022424878693253158) (lf 1810637) (lf 1810637)) (node (lf 17249050865) (lf 1044916484390240276) (lf 17249050865) (lf 17249050865))) (node (node (lf 11208532131) (lf 1135024762902249558) (lf 8191345279398627213400) (lf 11208532131)) (node (lf 11953940561512599404548) (lf 1080966172667314234) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642341) (lf 1022439174357893188) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457327) (lf 999881586957074454) (lf 3457327) (lf 3457327)))) (node (node (node (lf 335877) (lf 3375473) (lf 8560172043696106668064) (lf 335877)) (node (lf 33538393350157) (lf 138550948364346) (lf 33538393350157) (lf 33538393350157)) (node (lf 12322920488879339946054) (lf 846753702403866636) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13577312605488510992432) (lf 140751448145932) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473615) (lf 15436144742) (lf 1153040263003439142) (lf 3288473615)) (node (lf 450611) (lf 7896044227642150830124) (lf 450611) (lf 450611)) (node (lf 118211661586583) (lf 1022407285701640218) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 5682272796012252938260) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416458905) (lf 102263641718842) (lf 8191327249606954909756) (lf 12416458905)) (node (lf 68723570860077) (lf 9371981913024715604014) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967062742) (lf 1022435874480783408) (lf 14967062742) (lf 14967062742)) (node (lf 3326217) (lf 6936669408524805292054) (lf 3326217) (lf 3326217))) (node (node (lf 30239724216359) (lf 131950455947364) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035937878814244998) (lf 1080976068271964236) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1080992019110232232) (lf 17181573219) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3473723) (lf 1153043560464629782) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253521) (lf 3473785) (lf 6936768495413189017636) (lf 1253521)) (node (lf 8707709976289488486564) (lf 983118) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107586627) (lf 1022408384407977998) (lf 6107586627) (lf 6107586627)) (node (lf 9445818464107209818288) (lf 8191029986742780477454) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1543675923) (lf 17046757502) (lf 7305793455477668479024) (lf 1543675923)) (node (lf 11363716799950966112292) (lf 963864886311043116) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 12691900403601495359512) (lf 1022420480244023328) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2089211) (lf 6493974571253223391252) (lf 2089211) (lf 2089211))) (node (node (lf 10805797013) (lf 1035940073407561804) (lf 999920069864292414) (lf 10805797013)) (node (lf 1432179320012849198) (lf 9371909859828724056118) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1892579) (lf 1044959920468590648) (lf 1892579) (lf 1892579)) (node (lf 3293461) (lf 6493992586751244533782) (lf 3293461) (lf 3293461))) (node (node (lf 6715398561535624495238) (lf 139646433427463) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564270277) (lf 139646433263694) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 140753059471464) (lf 1941675) (lf 1941675)) (node (lf 3211591) (lf 990906277566316570) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p39355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c298fc1b52487490c3b14b3786fa2cda987cb69261e2e623e9c87d0fa54c76362931b90fa21be4378698903f21d440f476d91061db297fc8750f35302697f8c2d1812154c60e531986ee2e6298bc8850ec54bfe98b855525fd4c5e608855917f54c560b0931381ea022a988c379261f0dec598530d81ee022a985c3cf133d4c260248785024d302e2a58c0a938b27144e1808aa60f47c43e8475b8eb6047442e877c8f4721d43d1530581da022a981c16301154c0616883a0a5ff155c5f952fd85b60b6404552fb85964be632882b0a5ef1bf42a091d689770cb4192810f02aa04ca259c4b30d4212ea97ac3af075212c2979c6ff0dbe194c39952b38df60de495951eb8dfa1b1c8f5481990fa20628e5c48723954bc607c808a8fc71fbc3f152ef85920ab2976c2c905612136433884ca4bb1bec1bc925c912b11bc8aa4725912a1f6437b87250d220d0a975d209110d4ba632f82b705594b9e23e85470a1d4aee39d92baa5cb222c41952e386ca05ec96352e182f6480296fc887101f225c40752698af249a296ec365258d4b6e36986410e454b6630486b10a4920e61e785928a2320e428852d781d6034a96ac6290e7e1c62946c70325194b4e200808aa52f105424385330a49474e38191d306aa475417582ed252d4b460b587970f1f220c3c752cf8f3a493e927806ca3a71c0c307824f04a2474a966c22b0bbd4b2e17292648faf20bc3eb485b8c761c8a2fac85b0be94b263708730a52b1c0c35a82eb05da4a54293474f8e9e222293dc6f9081e188c93d47538ea6221c38552c78e06092c1a952c584961842961c6a30d6a12d21a7c7030496195c1a786ab0e714afe31992bea58309141b492bf81860a0a945c8971049144637c85130a2217b494547298dee1ca295ec8330ae14aee1b6870325731b1c2a0871aa56f191c39451fd8e0647f295ac64f0e6d4ace36b872690731bd444a88990ea61d3c443882725651d463a88838a567144c28885e50d121c22958c10f02714abe31d86d70e454a063819280a55b0cbc15b8398a5531c0c172835089df1894954872289131224245803086af1c0c1ab44e989de1aa427452ab8c921bdc36b837d0e4916662bc8598a55349c438752a78afe160c1005257a3ba1c8a403c42f24ae201c34988578ea6215c2fa52a58bea221c44b8856905b1d4441652a38a5a4a72950c703069d4a7e311852f253b155c37b929b0e12221c3a98825112a47d294dc5570822191c37b86850d121c8c902850ea533222c413529788364a5620c8030a527105c2098030a40b4814413529191121d3c4308660a51f49ac44d528d85ca0d5a945c68f0e454a262c0858300614a1e36a85590e45202e433880aa50b197c941c88911162182940c2e5069d49fe8ec885ea4fb103c37b927b91321d3c41388950ea6221c29787090d12143a93cc6f70e4949de0e382e5040d49d612582b0a4e70ae43305271a4a62252937c8470ea6217c32e526d85ca0d94932526b90fa212a42cc8590be949a61e78598a4cf17d4415886710b549963038603069d498e16b827ea4c30dbc13f525f81860a1292ec2e30685496e2f385f30cc20a3c2325259847e0b8c1a547238dee1c8a92bc50f085e209444b8806a4ab2094929c897110d1efe43387bea4a307fc32a82028fab0cdc03687d5249f21743ad524d85d21adc0898326a4970ea41ef52498086027c21d80c4a48f010410f81bf03ad49163bc9243910a1e620b8c48d0a4105be0b8800902dd490607081b480bf018c02f8091015d48fe09886e90265473e37391cea47b0fdc239523b8d561ad42735239899e135435b5237a46e40a410e9032a46f086410d903ca46b00fc0ad808aa467167c1fd921a8b4315fc2d08610a45b0154916523180a609041218200a45748ac835522fa0c20fa482e505ba0b6418c1f4905ea0b70fb41f8905aa45b0eb41ee522b87e24172914c703048a1842913c163080e488a806d00d204e082c80d500d8422085c8065225841a086c813521b80a6486a911c0530446022a781c187031a3c0a910c2410c66487e20a8610a43b22143e1521b840600bc1f0521987ee11da90bc05507f6022a90ac4050ce2177a909c391072a43f23d0c8850f41484610f8053037e080a907c053044208123fec8830ff9483632b8732a41710140455209912e1f620f8c2e7067207c41925207a3de15ba902c74f113111d68d9846f88de020c23a5203881a10ba8e8d1d10a4d4806381824506c60d4a8ffc63106e20a0a8f3c5770d8a18848f351e98dfa47a28fec35106a61a8c2ff871ea3f71e1c43a8770a3f31ba435b51f78e02105429251f58dee191c20887230d1e143a8f7d1d910611f6e361862506c21c2a1a3c6f7068d0d1637b91ef0ea6221c1a287db0e9e22641a3c7270e521a142f1870a868b0d143458346a3e722648f8c88b0fb547be37b87d9112a0d143488726a3db0b841a151eb8a821c5a8f4c5410e3d479e0e8858a868f0d1c2f3870aa3cb1c0c1b2834ea3c710042ef51e18dee209441387530e9e221c44c87090bc61c8a8efc6f70c9208dc39291dd8bea226442cc88b10b1476e35d86230e15476644b8894a3af1b1c38f51d58a4a1ad41aa51d38a4a474624884930061473e2bf865503fa16b28e6c6e30e71472e29a851e8bb3153420683cf08bd175e2eb80890bb1) (ReplayFast.packedGroup 6 0x14129c8c7510add4e3e31785430e2d4e3623e852f2717103c2875389844e076a9c2c4110a1d0b5616a82d301154dde0878130a6bb103c28953558eae1f24163534d86e61c6299ec61d0e214cb627b86eea64b08fc1a552ff845e177a409c81325cf2064266527d81d6035292fc2370be9496e8a086ed238549661d483e0a3eb16cc37751ed8e861d32403c6f9100d475601a933ca3a3192c92d44ef8dea13ba781c04f2709225e174935c89774d6425d488b8e02474241cc6d91071221630b927c91071c0c8ea487d8aae47d22ecc6430bb121ee2bc937690eb1bec8f6487380924c92438c579265921ae316935490cf18b49a64865845a4bfa42ec6f925cd2156319925e908f0ddc92c483f83023c0a2cbc5790b2d161e2bb85868b2715e42c941d38072074a1dfc03b077d0eee01d83ba877300ec1dc43bd80760ef2059c035016502d601a80b4815f00d405740b1806a02c205bc035016d04a60248128824f0124093412b809204aa092c0490249032602380c8819b011c06640cb808e032a0f3c04b03cd07a602581e883cb012c0f241ed809607b21e0c03b078107ae02581ea823b00dc08e43d3809a0f4a1eac04d07a90f4602683d087af01341eb47278dee1c9a2cac5790b29202644588089077222c41f475d912e1d72400c897108d1d2642e87488fef21743fb47b190ba1ec23d2c85d0f491d9e42e87668f8f21743e3477390ba1dca3fac85d10011d1e43a87468fdf21d43fa47af90ea1eba3c3c8750f0d1dee43a877a8f7b1fbc3de481b9076206a406c83b101917d643385f490a7219c432484190fa21ea3e6c87d0f991fb643e884089071fb424147fb8fda1fea417c7ed10a9208e3f68822900b1fb44024817905e214a3f5c82f0fd51f2641787c88f6720bc3d947a7905e1e9a3a2c8850e891fce44287f28f2322143c8474391061d0a3f2c8830fc91eae44187aa8d3321cc34c475f90e21a623aec86b0d31120e40b848280db1d7c03647578eba01b23aac75700d91d363aa806c80271d3400947498e92004a3a5c74b00251d1e3a380128e8b1d1400948279132222c4138516a56f1bdc95b43438df60d0a1a5c6fb06950d2637d83488e131bd438447118dea1c42387c6f50e1d476e37a91da8e571bdc39545138df2144a28bc6f90a2d143e37c850e8a2b1be428a45898aee16222c5c5770b154dce02a9372a6e3013c9b8532180a24c8299cc6ff26714b5e02792d6a67715fc99d52c18c664b0297dc24125f54ad637f92b4a5ab1bf496a52c98dfe4b2291fc051247d49de0299276a4a3014c92851d78dfa475a95cc6fd2571492e02a924aa563014495852878c8e4a1a0b8c70102e148ce1129232a42b08c490a520d8dfe48320ffc05303fd080602982008407014c101420780a6081a1f0c05507c10f9602a83e487bf01541ef43dd80aa0f721f1c05507c51cd637f87348e671bfc39947378dfe1cda398c6ff0e611ce637f8738a39b1bfc8e6420580a60812291c7010a45148638085208a4f1c04293451f8e02147a292c7010a49472e38091ca8e371bf438d41cb8b06072a1d8c5810761035e02780d68b5b15fc2d6413380a204ca09ac051026904e60288138826f014409b40d5809e0352068c04f01a1034e02780d2818b00f4062413180a204c22d5c57f0b5516a62bf85a88b4f15fc2d345a58afe16920eac04103a9076e02081da83af01040eb41d9808207621e3c043078d0d46381835086a71c0c1a943558e060d523edc6f50fb51c7e37e871e8e3b1bf438e47198dfa1c6238bc6fd0e2d4dd60279374985b1bd461652978e024a5a9adc04126b54d1e3169346a5b31c0496c52a780a64a9a9c3c25f04b638ea8d4c3cf23511d0e3a18012a70b03440519383814a18429c0d12322361bb4875537f87c216041d786b6a6fb1adc08c937b8c1618240559288a6f306c40d5809b01894dde3208594a6eb03b49b85373875a0f7a9b8c0a501a54dbe0278053055d4db631081d104c930b637c86f718594dae02a84e8a6d3160c30581d705014d9e2068464a6cb15442a78bf2a6c709141b4818105054d8624284b6a6bf15442a58bfaa6bb4d64015810f04020cb29adc0730042075a9acc05100a60cb23a9c6f50ea54d5e8ec883ca6a715e432286db26ad4b9611f837b26a522269728888a6af078c2ca535585ae0a1a9a9c6490e4b1bd43925351828e1f529a7c6c10c3a1c2e37a870aa69b0b5c12282808f9f1f3c3ddc8670f75494e84c8f3b05ee44a2386c6f50e1947b611f91ec8e4b1c2c9298724902b219c40a47d98aaa1c8a3a9c7530fb14d2e17786b6a6931bec11f837706854cc601e80412661210e42188670f9d4d1e01e804105960904140534584ca210443e87b8a6871efc3ef486f90fa11ec437534183a2347299fc20b1a954c9e993806ca67b01b499380b6a6630914998533b8c9a169a99cc64f0e6520964128897266f20c42b753358ca20b4433d484b909621f4409533385ca0c92998c36905094cbe4338842a65b19042c9475990ea1d64036532b908221f4446531382aa022a3c1c8830f054bfe0af931290db222c436869892cf0d744b3475b8eb601b290ed2ff0f0d1de644287788ec71d8c90e82c6a6530d745735327a62e1d5a992c0ff024d2fd62a385490a962fd25fed323182615345fe53238a9e15445f8532182ae)) (q (ReplayFast.packedGroup 6 0xc92161c0af2ade0b0aab8c0e3058202bcab7d3170f8555b6aa386eeaad71bbc9ed8592aad349e42f78342aacf1bc4ab2c84110c5558e37285a48ebf17d43af55618456076aaafc401078d55761e792870ab2227440a845eaab714b49c2882d11221c3aaacc63b0c321972aabc23b068555562d782b70cbd554e37386b6aaa306fc0ff55378c761b2c2df953724f1553e1e283b0aa87550c44e483b90762182a54d4a9113555362df85892a8e1bc2aa5c4850a0955262df8586aa8f20ec43c48858c76152c4428722aa8b16c42c3554390a6197aaa0d1d90e4554fe361835d0e1554f693f8722aa7705ec94b5539891a5042a9bd27f0cb954d606e81b4aa67044c08886b6aa631954156445782ae1364099444f88ae17f4227552f85d6093c1aa552d87d20e9c08e94fb077154ae2c781e6aa5300bc1e35527800602c2a92c15504460c6c19e43d78b1e079c1eb88050f69548e3c18124aa4310fc1e3551f8b360f7aa8ec0e1006a012407f875aaa3717fc3078452aa33057c07492d2aa2f101c2ee41cf8fe61de40358067023a00440e783bcaa2b20143c64fcb809a01247e555138ca61ce23b5c3b90ff61daaa88c5df010a1412a87ca270a9a28a2a86c0f908f1542e03f8504aa13111423c550781e611daa82d4ef08f1540e092800f03c95406a7d811ca83b14e4a0e53a5882a4e92a7fc69b0d5212d2a7ec5f70c0a114aa5bc509296d53ee3fd8780a9f3058428254f78112020423b52858c2e4a12a7ac3ed0eb153ce373865503fa169aa78c5fd0c1e09faa77c439088e1842a76c05302a2042c04581f302610cae10a803900920504927432386561aac19154eb84625182a74c14901fe131409454e7892e128c35b54e58a122902a71c0e72955538612a81d4a9bf045435b54dd81fe0472a6dc1c303ad536600480aea9a701a4032800b001e534aa6bc31d06321adaa6ac31f0d6d534e057947702395346080811ca99f01940358293011e079c05993170f59533627083dca9971e14a64c7790239531e00480b0a98b03fca61c11d0eee1e0c43954b9811e52e2a60d3170edd52fe3708732a973032ca5c876ea97b289c2a88a36a977040c0b681270f0e1e4aa5cd317016152de04880af02da1e3c3b054b58132039c06943298d661a9c19454b3a4f252c68f98342a95f089c0eb5285a50a1c22a56c22903a94b4e02192d2a957026406254a990821bc2a53c555281d133636784f70a8e1332a52c6f90dee30aa348c6910685528e0818124a94308341059080a93f037c06e902ca93b02540654f0d806e00ec01c8f0ca9371aaca4cc6b509d549661fa9258a92f210444d549584e2075260bccb905f634ca605cc0b182d524e29f84b4a923010c01e8450a91f1ca48f78570a91b1c0c17291f8a9170b94a3a54898792119aa43c153026d521607480d4a907192439554818f9a0c02a3fc2e5064d51f610b924ea8f71aec386547986ca0d441a986ab0c0e1ccaa3bc7670ef951d61258356a8e3493ca3854738d961c9aa38c82109fd51be172944aa8db07f4196546b821e04caa34c68f0bda143aa33c2df0625512e125944b277d51963718732a8c70b9435b5461880e1782a2fc1d10d8a1622a2ec5070ac5516e1ae8874a8b30d8ca0954578dc64832a2ac6cd2635514e1738200a8a30904158544f81c202daa26c1d105fd512e0c88356a893481428952658e6a1cdc35592648be317c428754478d865102a22c0990061510e32b8738a88318943844c3f8db61b4461f51e1a3c21442a1fc151026150f637285a6a87715e436d931aa4bf192c92f543984a20d4aa1bc0c7056150d6361870ca867030c319824105920a0aa18c139256204441a8475d8eba221a967d2cf036950be1a981670a2550b635d939ea857183c141542982ae04daa13c2230409509624284b4a84749542895421878a12c29e3d3c70e714f361b493cca83f054c098541d882a500aa0dc23b06b60d22a0cc17b2821505e1708348a82b12e40b083ff0a09504e12292a0a823105429c8524a81f1b2c35d9400a81b18743608708a817150c38f540986da47f2a03c0a301ad5016127825109111cc636f86530e61500e31980c308a550068f0850f0bca17b438492710e454ffe41988310e9e476438485e30e454ff68ec850f0bda1c8a9fdc5af079216929fcc48709614fde938870aa7eb070c0ea53f382f60d948e953f181da0ac29f7c6350c214fb61d483dca7d714c49cf881ba722224234cc81b0d314fa632986df07f2101c2d253e78ca61b7c2d685a5044a17829f2c4850961033e12680cf05614f8e11281fea7c3043c91f53dfa532143a9eec3b90ff601b241cc8390dde4f6e4008876a7b320b434c53d7814203429eac74f10f14f4e08793d182aa04c29e7c6bd0b661bc29e6c24506a94f2e11885dea793141c2af53c78c0e0d4a9e2c2b10566092410153c38f921d5a9e0c2110eb14efe12592a0a77b028406b503fa0f241bc376903ea7771d5c3e482c4a4b7496c8e453b98fe60ee29dbc5370a3d4ed61b992b8a7671d143b753b182524ebe3c1874ca75b028496b53ab8142034a9d4c2cf059a022a9d3c52b081e21729d2c5332747121c28f538b8a564e2a9d0c6570e6d4e7e298939d8c461c229cdc6e124194e3635d86230a5e4e349ccd2550e114e5e07680d4a72b2054415539389a6) (q (ReplayFast.packedGroup 6 0x34a0f5c58f03d516761fc816127250a1e2ce83de84fb09f42ff8286ad7300ac0eb56b782525976a8a83d4aaa70584b2e54c9805607fc10082e92aa5207627f94c910395ad60b1833cad670f54b2983bcad63080c92885a4ad5f167c10156ad8b3e0fec1ef56ab87ee0f72b54c3fb07b957feaff81b4ad4f03a406956a5888211c2b51c09101615a86118808aad3f14dcb13c4870a49532e09e94cb2c4d5a7604780db01955a6e29b855ead3354cc099569781fe5a5608e96938ef21e640da56918806571ab47c16324455a361fc83dcad17091494056898dc61cd2b43c339003d5a162438520ad0723fc47d808aad03100c28254f5809a53d200fc017003e022ab3fc1c305dd59f600a801d01151dae0088009084a1dac058567b884a02c2b3cc049259d59dea999646a9ab100ca6a567587560f1ab39c40309a60f72a69c04d074e4f723d2c06b04ba534c0e987a30f4a1d943be80af00120472b38c2310bb959be0a294d0813f027404f8610acdb135cb30566b85320322ad9c21f2b6559a63cd81b4accf0214b32c0890a091d6e01b875aacc71b1c38d566182ae51aab2fc48509e1597601e80ef011552ae22394aaacb7100c23c5659a97605b403087950ece02c2b2bc3e9074e0f44b2ac3b92ca71fcc3ff56518d761c2a150c2a1054a1842b27c1012a5959362628126ac9703cc21c809f018959262cf85deac8f055c26b8132ac8b1ecc0f456438072050c02483f328f9137626e8113026559060879320ac7f04f4a624105820604149ec8514ac7b11dc238963b8c561152b1cc0a305420342b1bc3f527d9482e07c920aac6b02540645633898a3362b18cde90ad637dab16c0a125115866305962c8653014402983289ae3586468c8d7105f632aab17c0dd191d58b6142961d050547a6318869f06ea47a2b15c67708dd58a609e962781fe0492b0bc5b117d15856b0a8ddca67f585c99f8d32ac4b19cc2eb561181ce5842b11c041007a0a12b10c0e12c3f0244057561d8b0652bab0dc0df191d5866b0c8caf05e63292b0cc2f505ee3472b0bc21704223452b0ac3f11b71584e0708c68ac230264068560faaca197ab06d60d1aca08346a5560d8436084469b55e387f2578ab05cd072c13374c2b58dd8ac0f1e240935605abc21e62b01c5f50fbe0d22a9bc6152a6d580606d924eabff548c3cb55fd8b065712afdcd7b0dda37923e5d2090f95338e6718cdf05ee3282afcc5851a0557de09f8126abeb1fdc3c455f3809a012466655f181ca4d52af7c6a70d6215fc2c083df09d957b66ff8ded0dda3602af5c6a70d6615fc2c18327040557a66ea856d1ba5579e2c195e58456075a9b4c077010203cc07c9368abc715fc2c084d307c1578698b80aeabbf10f4aeec3fd078d576e1868cbcab7b00fcade55d98d4e1acc19355d788065756a858476aba70ff4079844108f157462bf807500e6176aae7c203055954260799508ab9b0534ae5d3c30581572692382aca6df4dbc94455c781e611c2ae2c22903ad570e0a282112a395706362858505fd379e67d8cf305ee328a6e6cdcd1bce131466a55bf859619eaadec10d01364a22adbc4050cea486e07c8476993b05e40ba803093c718ec36592789043153c5d744df8092137c74045a38bee17fc15844df80963a8ca928eb3193232740268ec909be168c90d95330b3e3b749238e992b6e3b5441086ed13c60bdc17981d11ce63ae4491849b06d21adc18f81c705dd56de0258ea3248e3a6464c8c9d009a3b2426f85a3243654ccadd831f0d6e1264ade521b809a3b240258ea309be167c76e9525248e3accae18e9889bf012c751804d1d92014464e8c9924360c8418f831b1d6656dc26c84df1daa491cae08e992b7e3b72adbceb300963a8c0268ec92b6e491c74c95c11dba570eadf8ed5094e56f2ae0c2252b8156de0268ec924b23acc0258ea3193a4dfc1fc83fb1daa491c410cedd1d8a208474c521b80963a8c0268ec9193a3264adb82030056071cae184df243604d2ae1c04d1d92012c75195b7040600acadd8ed524223a64a928eb32b7e3b74ae0c3fb0bb956fe4108ec5095e56f617b8e72ab77055c26c8134ab6f012c75192111d32012c75182231d66021417b82f31ce63ae408581952b6e3a4aa6ac0f708e12086376858513c513963fb882089bf137c27286b6a437021c04283e124360ebc19094d4ab73088c10155b7809a3b2409a84e109b23b6c2b58ed4ab6b48fca6a8130ab6706fc0ea538f8d8e4e3a266c47d099956c617286e7064d56be175824f25414f8e2d693e30b4956b63198284aa931af4aa455ab873a19dc1cc51d382f614e48e955a98cde199c30852b58e7a4ad22e8c5d1102e1dfa94ac6b52529569e307824f04a2222aad2c47d0a2d568e16b867aab431b5c93c5541aa8221daacfc4150a3d567611481daab371b5423e9592ab33145c416889f250d565e3129595a7ee1c8aac7c47d2b1d564e29694008d070d9c96a46818d0617dc340559182a604caac7c52d24ab1c2492a9384ab1b1c24ac5d3d50ddd56262c986ef0792561e27984e6ab0b156c39c48398c7a15e42dc8838ab0720044435581911e214c32e52958a4e106c94a47d98daa1f62abfc40d08bd55f62df86eeaaf714f48eb55798a6a475aabbc41108bd55d61b39280a8c71c0ca3155738fc6228493c556f8402) (ReplayFast.packedGroup 6 0x278ab01c6fb2c05550e31d861513c616fcaa15731a5965192974c65529e607f42d792e8ae5f194412082cb0c5a0ab4923827eae5b09043168610ae57473cb5494f2ab5b1b142df971ea95f18ccad694af05055ca638e871b0bee1a6c3995567aace197ab93c6210d8a16fcb8f954728bd5c961b0823705721f6c9b688938f7a224a9fbd3f724f15c8ea9f92eb28b5555e170835b2aad5c86197839aae3f0cc436886f0820b1204082550581e65412403c40f100d20760a4881ca9a70fa4a69555b8a92556a1ebc3ed07ad20e636c8838a6ff01549bf55738dae55ca272c3eb09c90cde0a783369dd30fcc77456c981b65b220f5c21103d5532695394c8adb31b2cb6c48218a962082a8ec13f2a3954d60a59534aabb191caae55178462545aa88c4072a215c761fe8470a9db00fca7657138ca65c4aad0c63b2b415c263709708aa3f0554a8f54cf87fa533a983c051260d59360a1964cae37051408e54b981b652e2a8cc2312a3154ae108952aa79f1b349e7571984565482b8bc1612d0152ae07394aaae2b08c4b5a56af844a5aba9b4c5f926d1552630a9548ac3317e4b0c54cd87ee5332a4ac227292950ce1b7943290f71b4c43d4873827a21ca438c6d310e1211e37d8846aaa3087caa8563981d658e226fc04709bd544e36f9512aaf718bcabd524b87ea492aab9c3792ae64972b89c6df27c55c463f188930e195c3e20a85390a455c361b992d4ae17178c2f394b2ae13194ca8984e10b594c0e1169302ae0f0f1c01480c4ae0b089c0ea5703845e1782272c143074e13141de84e509fd5bfe1fb83e2aa4310042ee551f863a0cf2a6cc49b095e1ada19bc6ed066d4e0e37285aa9f6b022404381ff005604d27d9c04902861d627d7c2110b0a3eb60de81d29f33003406642a9849a0aa49c14f6f81da4eaa7afc10102920472774c21d1c2f053c3ac400780761fbc3ac800707711e9607593d68bab490c9204287aa3e3d7c1438fad07d23ebc1f78fb307e23ee47d883e72a421e94774803f031605742ea82871f5a0fa47d783ef1f660f9c3d28ee902ba14142698fb72a3e3d7c0c58fb51f6203dc2b48f6e8bab015404584772c7a17549b947a5850e3eb41f48faf07e23ee47d8806900ca1e94020822b1c2e1e64a6c921701ee3e62a6cc2871f5a0fbc7d9806900ca05847ccc1b51edd385ea908e1700d2019498b87791f32047412a94d89f330a1c7d683f11f7255843d2cf83050e3eb41f88fb91f621e94adb8f988f4b548470b82871f5a0fbc7d983f11f7201a4032806b04ba1e941db82f7016e3e8c3b494eb0f925bf632d82c6aa430a1c7d68fb101e60fc4a908fb8ad931094a5c551f87ce0a1c7d68fb107e23ee4a8f82871f5a3ec407b80f32d923ba40b383ef1f665bf42508fb4adfb14a40d656fb852658d2b64d6c902023ec4034806501ee5a547b756c9850e3eb41f88fb91f6254861f3951faa3e11da7c5d3e70bad166e2fb860704fd0a1e1438faf07da3ee41f58fb3094a3ba47c58f830b3608c417b8fa2aa3f19c47dd459b850e3ebc1f68fb91f620f9c2cd54cf808603cc220808b2417008c1e34fab8f8e1e727c5c2871f5e0fb47dc8fb107ce08ac2cdcfbb0ce21782143cfb100d201941f382871ebe166c7dc83f31f663e2c70b80911f56107c05887650ef653442528ee89f570f9c7d8859b1f720fcc7d996ff1f171104b7c4e7981e65b222cdc3e707523ec42cd93ed1c2d166e1f38fb1050e3d7c2cd8f8300ca01ac04896fb083e02c43b287af249616342cf8f8b037a079cadb8f9905223eaa664c22f24150a1e73c8ee9050e5bea054c0a9014e1842143c3e707523ec46638cc9094a3ecc1f98fb92a42547c0868055008610d430880a700620724257849b050e1ada73cd6fd1f720fcc7d98e79093a3ed273cd7031c2e5bf47dc83f31f665c142cd8f8300aa010c034806500d60f9cb838f6f02c25c243d696f9083e5c2c3b2877b023a003c17b8fa310ca488c7cc8f8b04ba1e942da94cf03ce39e414493d6ae175b1c0588e79011a034ab84c06900ca0f9c98b8779023a002417b80af1f4609744328f98ae0f5bf47dc83f31f660ea47d896730ad23edab82c3a91f6259cc7db80f71ede12742b48fb4adfb5c0c08d8fb10b363e0c02a96fb087a0bdc7d196fd04624b4c0af81b0ae073ec41d483e727db11041e3459b9f625bec1f393ed24961b941d495211992331c21a859b1f720fcc7d994e7248e536c99d94f68b3708ac2cd86112e0307040eb56ff894a12741f384712dfb03dc0d856fb87ce5be61d483c6adef03b4238530d8c561842983c15326190c561718315260e0d0ab7ac6e126715bce0bb817325113c0e15080eb1e055bc62068428aa170fdc1ef42b38106542a155c2b30c0e0aaab77c6570ca62d1ab76c2410592168c14148a191421ca2b75c5230a4a12342b256e985ca5162b73c2e5277d551630a9544adcb03a49d556e3891a156c28f56e185a24be2b6fc6a3064d5b761cb867cadb7185ca9f56d98d765652b6bc64d0b495b563c78776a99703fca6556d3827a5372b68d23f09ba1adab67c4e102655b3639e9338ad974c5cb5156c988820312a6fc25503b1045e08b94dead8f023cb6341eb853207aab63c0db01615b160de81e4ad870fe40455679827e59e2b60c80500d95afe1f892cead7b196c23756bb81da)))) (q (q (ReplayFast.packedGroup 6 0x1af436883312e3e1bcc18885af2f6613dc0ee986515f961feaa4957d30fb0ecc27984b0aafb1af4abe587b8aa24adac3cc0e5259d61de1ff84b8b0eb048c19e4847aaae2bd21a5c2e30696211c11d8aceb0e70ecc25c57bfa532144aab9c6c725a91e9e120827e862755cc1ac837905c61b44bdf88410fa61f34a5983310d7e5c7c18082ff06260c4410887a70efe5b4a3d3c1bd0f4d61c627b856eaae70d64c368373047655ccc37c64715010b2e120865105960ab2c36c6d10d766162c35c54b271561a625e94ba8f4f1ecc3d381e7279e074ac33c6930a2961862a8856e8e57191c2ab872ab0b71924c30585985c60de4b85870b30b2616ac32c6e50caa169ac31c08100fe0cf2c30c6471695617e32685a88ba7174c372864d07b216925fcd2790c8e2fe220bc0bd082e114a956c639255961760a88134a8cf0cc4a33585bae164fdac2cc8870bde482492e5857847e6152ab1c6552ac5614e315836f05ae614c33d585586864bac388459b8452166abbcc5bf2ef15dae32986df2ed5614e16b80c3257e21acc28c2432bc9613e3e682feb09b18aca48584baeaa16b2c24c53b27e561162fb9844a5db195c97658478c2e1c22c22d4fd08aa0ff423b52678af219149335843845a48d2a05c62f2815610603f82dcb07f0b5c960513d861644f2a40d48111194cee372933ab07b1c0c9df86b3258960ee39d9728b073602c4f1582586f20b8c28f85250a8a059cc128726b06f14ecc19583583c61f743e98310b0670dccc0a58318b721b4493588412f220c2437853fb881a19749fd845e8be32234443931b251617c2aaac2492aa960be1b093f6b05b52d47b78452b05710142385829847e6022ab6c5bf2ada5522c13c6fb04761076206841cb04b47cc1a5582383c65e42c10c6470e45607e365885aa40b48143ec57c58df21c8c44d97c5113160762bf85d71bfd606e170830290870744a2f884306051f2e170823b03a20d243e58302b0330b8436594b386f6192411f94b2b02f4c6c414850eb02b18a439f871cb027031c15a58118692603e904883cb01b561430296e2b01722648f89556b013192c206885689271944380862b09255e76208979cb00f1b8cc02c55f0e69600e1b782d7073d600616882aaafff0b94bfec365277d487690e812aa5cf4b9c44d57fb8c0e0a0abfcc5392b3d5fde3168280afeb1ad4bbe84190a4d5ce631296d8ae6f5cdcb9c851eafe705e420d8526afe316cc43d57ef8c5a0a0abbfc5792efd5fb62d9945e8b3319042cc57ebadce56bc10057e982f65f9e1b292a883ef1054b7141f38482195c16482b1055a52d40f981f703ae09f2956c5b92f164ab432f57358a725cd2b88c35d2e211d76170875d2a7d5f9612082c92e9d5f8e30a85f4afc306ac0d8809b02f95f7ea5a81a6afbb03d4bedc22105b95f6637196ccafaf156cbb657d583861adabbec2e72ef95f4e8b091690dda44a2be8c6e10d6d5f3e28f81910a4d5f36246855b0a4d5f2e32b95858dc25612b9ec1512e795f263558738af8f078c2cc57c5a6364a642f857c38c9249e2248d2d909221492be0c7010ca24882bdfc7dd113655a2bdec46d24455c46b888874a58b1944962572d8ca25cb2bddc6ff0cae4b12bdcc6e10ab61cd2bc3c6ff0cae4882249c4150a72504496c84918922124cbc38610a92301f4021803d00ee58f4a4857b7a75e049abdad75527c55ece58785b3162d5ec60d981a8af5f5dcc22a57ad8ca61692bc1d783024d4c263a2813d26115eae2a29512af53214c41b57a78dc2139aa28c24128a25d2ca5a81bf05015e9620a8452af47202c214448f825e123c08c533b83ba4ceaa2ac57928a95e8630486b683970b9c0e581f703821814ba5555583f255521ddc58507755e7e20685f4af3b192c2fa579b8b5e53cabccc05300aa16b2bcbc60f05011ec60f287b10f114a5631c9294af2b02241005793837e0802bc8c6390b721b342ca578f81c21984bc6c5ed085d5e2e2dc86cd0de11d2e3d9874aaf130b9c0e5534b805a00bc9a55787849a092401857858d9a164aa8dc0c32a364afabc1c7490f115e062bc86430be95dfe3218856aefb0ba4018577b810e02142f047eb8c2a16fc32e478b8fd61e2abbcd549107720ec32e560f8c2a16fcb0795acaeef16e461857758ca61b7c2d357738bfa183c1425771808200f413e576faa26175abb6c65723995dae0ee85a697c7186430a8be2aed300b40be5767822e05f290fc62b243d5d96372933a88631034218576381e2031220ec6270be90eae1d5841caec318f433055a783c64f6a94ac5b90cbd3106ad3929506a930d661a85b318815d7e2df8c42aebb10ec2258610aa9b1854aa6575b8bee181422657598c7e197ababc1b101e24de2baac05507b600c2ba9c22304012006400885eaea3055c099574f83fa54c2a36c6e728d95d362dc8c32ae970ab496b82b4ae9348ec99084f0ae8f4a0430391cca7b71b3431c85b90b2a4f6c3785745ab4e4a541ab53df8fb211f42aa93df11315d0e16b862d0cfd5d060fe972b065a0c94016815502655cfe0fe86e729e60c942d7832f0de1555632a82ad2aaa169ab9ec10b0265072e12481f703955cee30e86c10b11148eb9b8c9d0a42148c2499739883600c20fdc1fb03955cde24884190a3d5cd620a80c30c661152a11c40f0a5e508ca065733a952) (q (ReplayFast.packedGroup 6 0x4f8ac87c577321d60a637d9828b23b647422655898d9a5622c8ec1a508a1568e31695a2b23719e433d80f908e16466307844cb22f44142c29086b22b297c1bd8a34aad716ccab55913a3b24aaaaa1c37b2a85644613380e304c95cfe35c86a32e7d4ff694593fcb21f188492f4b05881a2c12c86c6cb303e525cabe590b8aa229fac84ca3325562922c2cc35f30b1641e1bd87288d231ca439385ef0d21641611f979cb20716c455559018c761ca2c7fc6d730b163f6328921eb1f71b3430b85b92b19560e30b97912b061c22c7cc403243563de32385570e45634620898d0b1eb28d415c8a1ca9531b2ca54981eb1e716e42d88c38b1e30fe41f058ef8bfa4bdac76c6c70c5e55ec25c819f08a963ae1e29734b1d30dbc16b92beb1cf0b5cbf758e5a776086410d86f0b1c712c40cb84b6a733188c295868f0d0a4e649c558e1906620c494c91d930d61a3c39358df81525d9ac6ed4772da5636e0128132b1b3043cc6bc0a102f9635639e8562b1a7110425956a1880a5a82c68c64727bd633e30c933ab19b153c36a885ab1971cec9c758c98c2e631e2b788890e1163163658722b18716bca2f58c186e655eac5fc52d281947ae314873f23d562f60a6821b259d62ee3448708b17315040d658b78442071414f81feaa071e1c3d79502b16b023c06458b387fe010c02780eb260562c61768356b15f0db4abd53d98df24e9c23e93d8b15b13dc9f547498e921e540b5584fa88e0d840e8984f11195e36bc6865cb15711f42a99384ae775cec995940cb15320dc2b758a78766046c25c58a581fe1d6ac51c40f0be95fb631097eca58b1c0c96243bb87e20eeab95d7d72e5548863809220a43f1c0490f4337843a0cdab7dc0df2df5566e2a5959a8b331b4c2cc4be38c2e2f8a0fdc2e703f5517e310945eaa33013ca8c58a1880e4f2ab8fc1c32b89220e29d836d02f60d54351971f11051e9e16487a6b13f103c295842eb13b18ac33d55478a820dd431891d6a79f18842d9945f2a8e4f3ac4dc1450eb560d6171983516255eb636f97acaf670b5cbd9589986de2c92c45c377146d61be1ad8b24b0db193cba1578f81ca5e3ac29c377146160962df933aaf674afc3039852ae3f17f438f55bf90a64ceaab2c61526df16fcabe956526754d26419856ea67718f432e52b38c72197291dc0952975472e37f86e10d6e13c491d81572a6604c258dcaad0b722aca589c2e3269121be11f8342908f1864bb047eb8c7a1faa2f9d1cb0bfa475a1a5c62d0ca256fa189c86f30da0d2c9598379113247c4aab831289071a4c9c54313913621043e9831330da21bc1bc82e331162c4c58d8b1e869761b443786d10be6120c1a585f30d7a4cea1a5c379113247c4437986d0626211c2f98acb06952fae30c8660908f61b44378379113247c45f58313313221bcc3683130be622648f888470476227437d98930d0e4cea423c379108d2faec36886f06262c4a2f9d86d10de0de436885f330de49e22f9c6fb05c6226cc4d85770da21af498d847b113a1c045f5865105a217cc29c841528226094c26817902ea08d49b7921e8be7227417186d106f2226c3e9989b0df615dc35e931b17d62104189986d10de17cc11d8b1b8d7a1b44198971f06221bcc9e785af03ba13dc58d9765160117ce37d82e31136626c2bb86d10d7a4c6c44c91f1113a5ecc31085f2af671bec17185770da21af498d831330da21bc578861f0be70c4cc36886f06f21b4429b85f30c8e211a5f5c47b062661b443786d117d614e420a982504765ecc58f4beb862661b443786fb2f662c7c11d8beab1370c4cc36886f06f222648f8955716256266aab8af0b12f18ec32e589581c24b3a2f9c6fb08f61a4c2f985f4980718645784beb8d262c7c5f58c033127191c20e49118aa215c2189c6bf06264cea2f9c5f312214cee437986d0da24cec24158918aa255fa189d86d10de0c4c1bc86d12676278c93c86472e5e300a99dc89b10820cc436886f309ee226c42087d330da21bc1bc82e3154a2a3c36883312b5a5c7c9e78311156616bc99d8aaca5674d7c9594ae98a5a14c45744fab9f5606d2c47c5372d0961b61ae986cb11b0ae45ac588b908256b45895887837e5792bcfc6232f3d2c162bb861f310d2bae29f81aa89070de4c2d92788027120c0094acb82ce4a5a488c40b304921be18983790da20b8c37d8b05159618ec4f1889d1136227c99788530ea255ec363854125ee184c318886f0a9660e44888aeb122a14ac32e86610ade62142b8486f908221bac42c5cb0b920394c424acb86260de495c957b25ee1cfc3188acb17be2fe45764acb960a152c959889923e24a6444d88410fa6227418992f70c62184c95c873f06f20b8c207938b0d26621caab8acab113181422a58878df6192411f85f497f31af4171833103a2555c1ad8b0fb09e1f72582cb0f06260de436882e30df62fe44f1889d11364cbc42086c70a824bdc3188b0510df15dc35e886f30fd2c16c1c8b0497f32c3c18983790da24ae497b873f0c622c1cc058bf8b10b13f496758838d7e5c7abc1c1432f052fe61bc8bf8b1031a4c28698378df608ec30d85f4af670de4a9b4b0fb06e14ec18986d10d8e4bdc24385fd0c62472cc12854504764acc44e889b265e1f4c4208b0f30fe2852587c6d1090e609411d823f06f20b8c565cacb161e) (ReplayFast.packedGroup 6 0x5e842fc860b04fe287abd0cd7106c2064ca67cd1d1aa609746304a038c0217e4500c57f0cfe19ec20282250bb915d6194857514021f6c447932f28be2a9a500d74d0b6a15d412a99a706521a9c359857f1402280ccd58d331a32345c6798c250296039419292cf044a0f9c2ee4c3d9ac234b412e8c6c984b085410c8d16980315fc2c18c248aeb15d4c4c86c30aea0ca46004c2585b20b441004c0186de2c5430e857f163a0d64358869f269e2c8c447888d0d9a4cbc42086ef0b0e13cccc14575ae9a1a9c3598575073127fe6bf8d3305e636824fec21901ca0b1a4fdc57f0b0213641f049ef9a2a161469f47cf8a32158a194c329154d16de2968dee86531f3c194974d0b6b1a9c359857585b20b449538324865315fc2da87cf065230f435386b10d66160c2c0869f299e13cc2ba8529281a22443a885b70b6615bc2a2994f193a5e822dbc57f155d16d64f785b313f915d6358869f0aea010c01f84b88aeb13cc1948305180216cc2db85b513f627fccd9940d1af635844488751334a15d2600c6090d6215fccd0940d11221d442b785450a3e30942a48c00a99f5d342d785f90c0219f419483050b02533c02183fd078e10f422099b10b6657eccd0c57f33226682cd8c57f188a27ec4ff85b70b6a66c4cd9c52d332230aacd8cd7b18da37946b0814f01c61f52a67d4cf334f1a9c35999a6a99f1a7c35884b1096e17e430594cf034609faa67c69f0d6212c425b857f32ee068ccd747cf987a1f3ca6785af0bf25d34300867b0c1615fc2c183390712075c13f9977335f0d849a05977964616cc58e54cf8f9e30f42bf8c3318761b3435d85af0bf25d34300867b0cfa0cbc358860b0b061a7c19c833b0712075c940827f178a2c541ae82e10fb634746a9888d04ba1f344208c6106021bcca67811b09e612da3e7c32f187a5d342bf82b707260e1416b99770f9e2c541b08da48f9f66bc2d98a590f9e2c72cd7cb2317921f3e1b087ceb3535bcc1aa4c3d987a15fc62385b3189157e6afc8cf2b33b064c0bf937aae9b2ad4ba699a90b0665f46bf999d23d2076469982f306e63682cced9a932fa35fccce86a70d660c949238d3333560bcc1b78da0b35b66ac592835b1a3966a655a974d0afe175ccd483891bfd66a62bf85d7156a5d34afe8d33333a182c2fc869f2502368460b99a933561c6438f8393031636cc6b28cef04b60d0457359ab987a074459259a99b42182c2fc91e9050a28145e595bd1b660d0467759a7a48e0c92cd2c14b01ca1f52cd1c5370ac56676382999f3339644e30485f9322566862968c24b33f5d3455a59918b061604cc8599d8e826072cc1c3b33305666e170835d05fd66660e88d32b32f34d46b4825d18e9360669a8d8105ee32eaccac225254d664e2bf80830102176aba6c57f2e99664664e92d8b31f151c611598d831204840cf937aae9b5d342df85b118895d362bf974d1875662e2c1826f2e091f3e17086c5047607449b687cf05fd662669685851b79661e358869f330b0ffc25a59838962068c25b598180125c6acbfc5b3303958b6087962cb2fb15fc2eb597b85ea0bdc84b5979880611dacbbc3390bf2182c3009281070a19ec33f9975880a52c2cb9c5b9155d65c6070996f828a06d2982c40326094a3e30b929c8b334b6c9478598b2db511c99597ecb2d71214363948cb2d315b48d851f9aefa47e2a53c47d294d659e31186bb0b7256049ce59659da6116c8cf58fb8d7663eaacfc48d2b3d658e370848d32ad658603880750a0a1b842429956a6931524296934932bf4a643a7938b0d1214bacaec32305dd47d636691f4b18b191cc6255bf8c3a4b6c2d895bf1139656e03880750a09656632986df2f31655e028805509e15d264d389a500614ece3559748884f4ecc06542e78dd20b9c35b426384c602ba211c427084617d2caac30d03d150fe085943ead870154b6159538762486422654918c1e17fca48595181d2618c1cc594f9532152c55c594d8c621c7abe6d7cd0c0a5612ca5c531236d604e0ee9812b2930554a35525d913247c444d87cd113a1eec997862104760b841ad86c503a2517c92e826505fe6444181858b07e2086c9a859478df2556c349979c9f3314fc0d843d380da1d6440287711f320f4a6a4c583040e352214dc645053565161af823b06f61a2e324868ab05f1894c17452f8a5e4e72b29d65307a9650e06893d728715c861ac9720b2830fdc1f0585585c21b0cc2a52698db249a2bd0c7012f42149ac9fd2d90e021484292841908361594bbe86e30d6d60d636d9834b27b04fc96757e38aee5f8a9a6c73b2699644e05e8454a54b15dc30e92a5269d1d4e443870e88671d4c1a4442b8866179421554b18afe1772392d913110d1a2e392993d0d1652c2c9ed2790d0a1c92ad0c3792b4164ee9798200ad531cec9da55698c2e1c2a9a1c6d72ad1169e3458348875b16b42d383ad2d510a6e1bb8b1303c64d0c14d59398c2e5c8a587c2e128b60d743618b0ea5df0904977593784620cf2c9ac22b03a964ce175824f06ad64c60e88d1ea4d3190c934592f8a8a5652977c65725dd64b604d8030b2570ab49d4812d06760c8ac94c65314b1649e2d785bf2f5a30d2c92d28326755ebe31997aeb2474bac9a759218aee60a442f9824aad71b3c1e786432ad5647e0bd9478a65b1b3c99653e38c9a))) (q (ReplayFast.packedGroup 6 0x2d8e30586b323c9255e027805305692556300860b0afe4844b0e82ac928b0974ab848498cbe4a0cab44597861e330a2cac3290b2a21248f48adb164a25141c68b630b2e0d6c5b5494586522e3442491e915b61884cde8595056e17e434f871906b20d9c6d58b6b28be08ec9a2484986522124599859512aa251416b8adb046e347c1ac82b70afe2e445c6936d0f721fb4bf68b9692ab0ca45cc8595071a2d8c5b5895517260b5c56d8b2506be165a4aac59516c60ca42bf8b9110922ccc3228b8d1732187415b85b10cbe21843a78959269d2126194859505920b4456d8b25128a0e345b189590b2f0ca49a08b8c8b2b36146b483290afe2e444aa8957171a17742c18db317321b042ca8b970b661b346bf8d6510920774103921105124ca41ac838f269e343c447888d02960394426884131ca165c1f586ee8b2b0ca46d98b990afe2e445c685b1109216543668b96909336146b289430652180430582ad1a960a445994595865215fc5c88639171a16c40ee92110b2a4ca44248359334936ce6c28d6906521804305857f23d21cfc56d8b93333e359415c8b33055a48446d58d329b0b35a4194857f1b0a2e6439f85d69b0b36cc1948b8d0c02250c3058d85055a2ccc2bf8b910c8a16bc6b48359269e223c426997d0ce22e5c36685950522356a6b4c3290afe160c6da82071ad22cca6dac3290c02182c2fc82ad1b0a19ec4a24db3abce4ca24a1c329128636d42bf8b971b66175c3388daea6530ca45c6860b0bf24ca26d9c3290afe250c5c88b8d0b6636ca994c27f335e2b6a6d5c329171a47a40e88ada9a3f0ca434f85f90e322e646d2894505ae0d8456d4945865215fc5c88b8d32fe2e5a4a1c943128a0e346da4c458afe160c1108202986730cc67d4945928a250c2ee83290afe160c2c08c451ae63554c3782032422309499480891a3e0f7c1c780391b56340402683ed029661e2c3ac03f0b061604050810d006161be300860b055a36146d953298bf216bc99a999e928b250c1b795db128a4ca468f55db8b060762994cb5b03a22b426c2c57f0b060894101494392863612677c0dd1913032459cc76d162b1e5c0da4943928a0ca430585f90afe2c546448943059209fc9088c449287182c3598b6506ba250c59c4c898c161acc62393bf1287250c1aa4c47a65261bc5e54b158bf215fc34f8b150e313116300860b055930ceaed8cf4928b15fc2c183290512081c62289450afe29642bf8c330d66160ca2c8b1d03b264c25b1c60b0d660e349504b158e7e667c2eb8db2928b25146238b1516c5311e2bf858306520a241038c4583c634f25b1c2e30afe30cc623835d324621ba58ad1e90afe30cccc18b1c928b15fc2c183290512081c4a28d4d0b5e2514ccf85f90c0219ec16b8b1505120ca42bf81e3188a2fe461949458afe160c1948289040e667c39f8d3d0afe078c6198c470c3a5c8a2eec329335a66fc67785dd06ee322469e45dd8bba18044a283930c160ca4cd682ad0afe2d7c5ad85b316c533be2ee86b3128a0e2430592a10afe2f1452c85b317913226cdf86b3128a0e2430592a10c020e4c19499ad055a15fcc3a99bb1b0a1774ccf89450afe18041c9860b065266b415686b307124a84c3a99bf337635541498c8903c633bc2fc869f25aa311c1af8b1d2c220a0acdfc5dd337b0ca42bf8b8d172216cc5cb59bb86ee33bac3ac5dd0c0225141c9860b065266b4156857f16be2d6c2d98c4499df29640f18b388bbb1acc4a283890c164a843008393065266b415685dd1a9636846b28db305222ce45998341061e33bc9e98cd8928b17746ff9875045a25140b18329067961d62fc85dd0c0219ecccf4d699a9a35a46da49458bba2514cdd4c45988a2e5c0f18b62928b17742fc86010cf60b6434f83290d622514c3a84b6928b17742fc86010cf219ec07c82d9266a0ca4cd686b10afe160434f83fd2bbe12d491a83df128966eeccf8dfeb36b66d46e359b3b3663412cdccddd07e6374acdbc3ed07d637a2aefc5812bbd66d66ee858f1a8566ce67a858f1a1d66a6cd48dfeb3630fc41f98dbab35b15fc2c195b89a4736dc2c28d22b357097c1308d16b35335342c78dd0b34f10948ea59a18b0a34aaba6cdff1b8a161469a570dabf2343a4f8c60b0d6666a24accb9906ba2daa4a2c3290afe01444ac89f1128a57bc0f189c11a8a33042628d409ad30a446b445dd8afe0ca411885dd010e0cf2194d74d06521a7cb865983a8be603caab5977880e498ab79c23132e9498e11794b0962b15fccbb8b14964b160cb82457599ee096c67f43298aea0ca4118974d0c1665d4afe96f324c64a0459293291b1d5bce30085f9070a0e2433f4b258aea57f4ba6860b24c64a04cc143298aea0ca4ba68b2533425bcc6d059a58e9e4d3a592c5752e9a2c94cd0c6010bf20e141c4867a964b15d4194974d0c161acc6d095fd1a662c940c3835524c666ac994c3612651498e30585f924c52c9619485752bfa34cc6d0860b0bf231cc1428261164a4a0499456f3abfa305aa90c57f046254824a1c943128a5bcac4ccc5519ee09746794ce1844a080266fccdf19c209746294a03880e52c22dac083010252c22bad74d0d4e1acc2ba85b531320e3c5018324b1335d342da9899334e182c2fc928104fe660ecd68bcab13315d4cd3974d0d4e1acc1928a03071e) (q (ReplayFast.packedGroup 6 0x37c2248d211a7a316a500c58108020f1c20f860b0bf2160c50087650ee25b1c2248d211a7a316c6f280cd012a34da6f2c2890526665462c4d55ada6040c627964d1aa92806063860b0bf2160c6f28a01011e02542248d211a6f314c0bf818305065bccc9a8d709403031c6f28d370b0210041e3841f008e03343ba876f0f924c5c05884491a42316c99186710cb60b14500820d18b14c8e200857f0bb64f2c104822b18ba315c01c82f71c2e313c6aac4a518d511262c08401078e31a422486090b06500c0cc8193326a35526f2c4010b0634f46e28d890332064ca4a8d559b1e32d417d8d269a6f0a24cca8d371a860a646d74d37880234dc69ec57f1bc934de6aa8289332a34dc14a8d3c9aab0a4c14c93230cea355270bc3eb1c2d4c8e200857f25fe3552774c5811a0e0ff469083c718aa107ca5c4de58cea4bfa6e6c31b335934061f687af008e1ac434f84f31dd212d467d95fd19e6085c7d98cbd287e0c1418d8d0103d633d26e2c5810802370e29f83c69b7737942628cd29b730d7c3884db78d62160434f9985078d362630485f90b02114c1e38075330e2e4e0908b929aeb135c2af4d578afe492a38bc717071e1c7a690c58107fa4fb2666c3290d4e1ac42bf924b09e22fd499144c19b9a348426084c3199934866e484c919a1340e0a9946a99cf014408795be9963116c6e34c65a98202ba592c3f913f516562ca8cb10afe3484cd28b251b76370c0a8810b09c236dc02683eb32fe062c0d181970342339c6c48d0318ca053401a80e11aae588409887650eb236e46e2937f1aea57f418d9215267d65fe59299989b872c94cce4dbd8d4e1ac469fc05100aa13b2592cd210afe578c6db8b2500a634fc6de8dc30b1e237a6decb25199701cc03a94b0964b669469084d7199665fc2ca8cb1007e0484280928932262c946818b932dee36e2578cae915e12c962ca8cb1007e0484944808d334a348426b8ccb330665fc6de84bd027e2c9467381032976049c3c29317335e3194070852b016166becd28d2109ae332ccbf8595196200fc090928932261404ae38db8964b36f42ca8cb10bf21a7c0c481871b121c7c6329619164a28742968a12b34b1654658973d199665fc01f99a533224b640c481871b1231946ab9619115966962af8d20b33f272429689ecb33b332ccbf99998d621a7c258597f8b2a32c40c5997eb3071654658803f0b061604cc88c9d32ff065c673997f1a0551160279444abff04fc08195fe962b1e0c58a597f827e165465881a30342362463280e11aae4c7cb1059418cee5432c98c15d2d0164b65558a8d079e29fac91c10b251161be08596469b7f19c42eb4d219b7e61bc6de8595196217e434f8d2132461c7a690c6090bf261bcc98845518ca36fc6de992d19ce1424358851f0b2a32c42c1994103b234842b48d03032a36241308ae916156506c378595196236f4c988dbf2c32648e0ca9922b26336fcc378dbd0b2a32c40c99922b25b1654658986f1b7a36fc0bf99238ad2340ac37c595196212846df8595196236ec2b5986eb0eb013cc3a588b8afe1604ca0586f832e340a6abc255164b098412f8d21164a355a2cac5951b7156fe2c18581007a64b2930c22105464a9a7d5c25d1b67024407180ae8b2b3eac67385951aea4dfc0a380370afe160c2c082f705ea34846c4961d03ae579c0ec82771aae02246e1825518ca038cb0f8db30ec93eae9308fab1a0549862ca811b24c203940708d5718ca58740c68d70a4c316546ba814724c206d29bfc57f0412087410c8dc31aae19d420285daa4c316546ba879b05ee34842ca8d752c3a355c10c8147006e15fc2c185812bce075c6e180891b6753d4c374da990f21bba2cac57f1b7236cc6ab8da91a0605142ca879b24c2370c90a8dc4a4c336cc6ab821b1b52340c072814524c200dcadf8758a68b023c0574da99b523eae08d86b10d3e061425c4db3abfa348417d8faa9b53622c6818da9262e339c6d98c65268a0e446ab534581c64dfcb0f4db39b66648a930c04b24c266b469f4db39b660bec9a259239a06622e6738da90ef259baa74c19b09714dfe2c1825504ba52b469053418c1217e413981a5089a538a7d5c3851b1136a63c28da9268266b26d4cdb91f56332c07f8da90f0a100c1fb8dbb2c9a36da6d4cd3f1f56332c3c286a70d661ab42bf869f311636ecaf7937f1b6e36a4a74588b9a7e3eac665878502c6622c25e8504b11703fc09e81291b530c3c6d455bf8afe16041f395bf2de6370c1f6986f87be36daadfc57f2b7d585606d98b4ab7f59c4b0a4fab9b72371469f95bf1aae083402580370afe48546e18fab31161d54072986eb1170514c37c3951a0556fe1c98dc4a68b57f4690534186360c14b148ccaa653012c1088754a4c3012c0248d3f0636332a7d5c3e733620fb44fd8db69b6b0f9c93196149ad305fc0858d689b6706646c44dab8eda62d26c2c22f0ce6176a6b4c05126f5347e107830d03c932067d582c09803180430582b133292e6606e80e519012e4e01f999c940318042fc8c0114012e4601f998c96c715fc2eb8ab118862c84c79999892ab0894cba49438b6616c455845dd8aa256fa2cac0e503690ca64a1859516c62a9c2ee832914c2622c4aa8b91143e074468c833115712e4619489430b2a2d8c530988b12aa182c2fc82c924c1) (ReplayFast.packedGroup 6 0x334247859493f70c2ca65448f891e31dc1c78395190e0bd4641448f832e010c2fc869f169206540bf848f03260ff438f8b9313f632c2500c15b121a16545008cdd16922e4c33895d099bb1654066890d02b6280466e84010b020f1c358869f292533762009521190616041e386090bf215fc252849d18ee175c338845303320bd46434a01921a165420089550b020f1c0ad86010c12182c2fc804f01d2280466e849d02c2114c9698099044a0ab40684cdd8b2a056c6b18a0182b603a448685950802207e338847682b7243406685950d621a7c63d815b103e341caef8a01096925562bf8d84903f341c2c0815b094a342420083c7083e15fc69086712496485469e8c550bb6341467d8cf712aa082402683eb029e34320adcd0702b619dc1fe80ed08ed056e1fe8d212bbe352467986b10d3e62640ad8d010969056e6908c5519ee038c6a498991a1e15fc925858107fa0f1c20f80ed19e6085c02184a530ea207c66e8cfb0122056c05892230eca33d4cd987af037a079c14493969aeb1ac434f84b49a93343c68395fd0b06537c67d821d0afe492c68283ed009a16041fe83c7083e348462a881f094a328cb0e814719ee343607191d4903f16041fe83c7083e348462a95df1a161ac434f8d09096a0fcc0a786ed30ea337494b8091016a1d9440f84ff0ace12f42af8d0c921b03344868d109a0312946518581078e107c62a80431a021df43b380b701c633dc17b98b319f53406651804f2da632f4b1681a8980308c491a4a01894a5bccaf38de692ab160c12a9935313124362ca8a0112aa03dc48683ff094a010c600847692ab12742528db70c1217e422980ef19320264069490d921a5bcc25283ff1a7a03dc2bf971912aa3404300860b1a9128062ca8a011ac635d4a8c8c989aeb1004358869f2bbe12d469e8d69832a0e6a6b1c401058928065008de0858b182435885f90b021a7c1e394930a7e0b12500c59507fa03dc23b83fd0d621a7caef84b502b2010c30085f90cf6280464c43298d4e034c06a808d05125b3419485630aa231bc69789451ac5352615680d49a0331dc64182f718f9300630085f9180219ea658c57f009e014c6458c95192631fc2c7999e9803058460092fd07163402500c04f25f924361ff86010bf215fc2eb92630cfd123e29b92d8858b064c22940cd8b2a03341628a00882f1854bbc42c58b2a031c1628b490afe492c6588dd90d62160434f8417096a14fc0c2819d0a6e066c1e380890abe158c24786a70c020e5c399448f8b0615fc92586b10d4e13b46de80c700864dec097820319d2350c6ad8d8f18d20254106825f052655c220bc57f249632c46ec80430c1217e42c083ff093a0f1c22981810d621acc30485251aea04642fc84530b06160420b81990062160c03981d702c21a9c3599359067a35c2162c59500860ff4aef80f7121a11dc16292d9030666446008d00858b1ac4aef869f096a0b141fe81610afe492c353848f0a8a13c4282448f8d62577c34f84b5058a0ff407b84770b020f1c6908d49091d355618694ca9a9301cc07b84770c023004680838f071652c4c4e4d0180e6160c65bc1d71ae1300630085f92de60e541c8867a891f1ac434f8581078e031c02186a70c161acc356858326fa060cc7481d90d4e5b342b18cb71b360bec69742c587fa03dc23b81611a42577c021930704120b14b36937703065f6419c83290aa232dc6be82f51b350b16028865b02c216041e3841f0afe492c06380430d4e180430486b10d6614949bd8d751802036cb6387690f9253e424792fd0e720ca42a88d63058a031c300860b0afe0ac46b182931a913006633845b18dd24362ca8d21018e010c6b48595094a15fc9258d212bbe300426086090d62147c35384ed018e160c5c9819500e626d44db961903ae152448681d11a5d3006252857f24961ac435384ed07fa03dcaef860908ee05fc29296cd0ab928062bf924b1a0a116c6838d0d0b020ff41e3841f1a423154b6387650ef6577c358869f1402328c25a81a92da659b465e4a019a42315406d803507fa577c0218583094a34241f58a01197a3ecc10481d719e652c410b8d0e9403048409187af18aa036c01a80c70b060144cc6937b2c324ddc0ec8d01060a33cc6878d3d180233dc67a821305265b12066c0cd0b2a160450083fd1a420f1c20f8d572972319a4fdc0550d4e1ac435986ad0d3e4dec09084b513f64df2500c5950afe11269258dc6819b031c2ca8ee9089203345008b498326065c6c44a01889203341e48601018e182c2bf8cb51b5e28045a48d55336a350c15a8299168d355662283050636532c6674b499b5e377406386010c1617e42bf867d1ab60ac414a8b45168e16c45a44a019b5e32d401b8ddd07da180406380470c1635dc10e81471402356c158961b052a0f4c9dd85b1168928066bb8cb52c3a0bdc69340cd8b020ff41e3841f29720ff46908047008631cc1f68a0118b6037c10d80cd1aaa4c1c6f2817f189d37960a9810f0262060c19c8c6105ea31726aacd2118a205fc6278d37827a6292066c0df07fa34840218c53019a3144a4e87710ef61e1c6aa40cd98a6025410d80df07da03dc02380c700a24c1c0a9937b01fa042c627875b028e3174911822918b2315c14981bd019a54ac3bac7b30ee92806690839718e911262008a0101b6))))) (q (q (q (ReplayFast.packedGroup 6 0x35ea65fc595002212741ff85f9094a36dc30480cf08a634f42db8df118da25540668043009e4984b168d472b86334a2dbc595002217e424e84a51b6e1824067845319a23dbc2ca801107fe17e424e84a51b6e182406784531a7a3344930961d267e15fc9258a0112aa03e42db80cd028a165400883ff0bf212742528db70c12033c2298d3d1bfe31d46788dd101c232fa668cd2b19a234ca6a2c0e11a8359bca3b96a29a671654008849d094a033cbd880cc9a5703342b485f90b2a004424e84a51b6e1824067845301f20ffc2db8dfa99a325542ca801107fe17e424e84a51b6e182406784531a7a03e406680432bc659b46688c4d192a322c63c83ed2a3a08741088c832d1e31fa668c9550b2a00441ff85f9093a12946db8609019e114c69e80f9083e033406e8cd12d8e1d943bd84772da619dc66d4cd1abe631cc6338c5107da532c69b83050422311462c49558bf21654008849d094a36dc30480cf08a603e41ff8cbb0b6f19dc23b40cf8b2a00442528d21196a03342ca8d210b6e58bc0a280cf031a160ca4a8011093a0ffc6ea8d27191e33a42b480471bb23784af189551b8e377410b8cbf87da33322dbc595002262cc2c194951a42349c17b8d76819f160ca4a85951a42033c69382fb1b1d11261f6924e819f165400884a51a4232d2008c0cf0b2a37140088595019e577c2c185b70436085c2248d27292a356a61cc5832c1a525499f4449802211246688c39002216dc10b84490412086c66e80631b9a32fa66ed5fd1a2d32fe2bf858304020a24cd6830524c257f46528c57197e31f4c5a91fb2c513346afe933e8b6f165406795df1bb900462ca80cf2bbe374c2248595019e577c0668de1002203941c98d5a802303342248595019e577ccdc85b71a02053466880370eaa01b43bc880519ba33346748011031e31a2008cdc72e3654740088ccf07aa5494cda4cd18b2a033caef8cd09a2b5b2c3aa4d0dac220b24a714d0194023734af94cdd897a03340a685952bbe371c02684c5199e0554a358ce9199a33462558cb48b6f16542db80ce8893165406795df1aee033c2ca84ab0892577c65a8c69034a0bd46c74ccd82021d6a658c04d196516de2c083f51b85112606685b70b2a033caef99b90afe58246ee8c39196a11246bc821d1962372492c84e12a3a3342658c21d019a038401a8583009a53d43aa87650ef25c6c17b80091a56537c0574449819a165406795df1bba30e465a960901c200d42db99b91aee1bb410e84490a3232c46e3804d00da208c27f8cb7897a157a658c0cd0b2a15fc92c84e12a3a333a224c0cd0b2a033caef80e10afe33a42248101009a1d6a61cc5950956033a236c46d332530d610d8213043234ccafe8d7e97e3002c0f24b6384624b4a588c6010c1615fc2c182230402488c07c93f09087087410b8d772bfa349a247c05132450ca63628842819f03342ca80cf1a4257a2067c0cf0b02165420083c7019a18242fc84531a7a0ca46af856d1ac10ca624780cd019e165420085f90b020f1c30484531a7a321c35895e70d3e12d4090841f0246010c2c18b1106520144018808d01621da43e495e732fa2d8c338825d1a692d8eb7e997c8653165402180cf080216041e386b10d3e12d409195e70bf218242298b11091e033469e8c87083e15fcaf78b9324b20ca4695825d0baa02da588cd3d0afe08246128213041a176c68c97bd1a290ca6194825d0ada34b2194d5f323aa0fac194448f986a0332067cb110d621a7c25a8123024230e409880cf019a2d8c2ca804300a20ff4358869f096a348435386010c161acc9bd80ed01164e5ca768325045a0ab2194c56d1b95033e2ca8b1107fa1ac434f84b5024216042c1804318720144018808d078e107c0918d21019a15fc0638b9126f658649bb81d9019e0ca49258bf08653123c06e8047186a5b1c3b287610eb21db40a685b7063636c4b358d44819f014430082090652022c07c80ce9873165458883fd0d621a7c25a8581078e3484021860b0b0630e40638cb103b24d6ccc694ae996303342bf859507fa57bc92c8bf1172657cc6908c350b2a348424780cd01ba16041fe83c7083e023cb6387650ec21d643b683290512032261ccb110d621a7c25a8121024630e25b1d87516c530e606685951a420ff42bf95ef24b22fc461a8b63019a038401a857f0b2a0ff4af792592be616041e3841f1a42010c2c1804f01da00c4045808d041230e2643c0e501c2316a61ccb930eaa4c5c0588c3598d615b46364bf1b36e37241f98dce9727053409f8cd096c732442b68c92962357a40664a01809a012c6a049ff9b76372a486c58303ad16de0a68597829635e2247c039006a315a194c209254e4cfa162cde92c66373a0adcd390b2e35ca066c5950afe24340ad8a01019a123c1ca924b009e2e4c6438195032658642fc869f0e3e010ccc886010c1215fc2c181d9072e27fc16283fd08a619f43a083290b6e30d4c9397768b6f2d8c61c43298afe5e841948ab1163216c4588432995d257ea162c5f90d3e065438f819302b2010c027999101d21a9c30086b1058a022c65882090e72139c3a0973d065213046668bf30b6e2fc2658d8d508ed321e6ba8b9381d212941c780d31693026405081ae891f056c48685952bbe12742c18197033a0b140448395196d0336500815b121a) (q (ReplayFast.packedGroup 6 0x11c73f804b1f22335c66a82a901a5255601a80472c011e7e14982c08e2f088419145958932129c35b43e1a31a116c8c441d38bf21a7c38b400f801e031c0e981931a0e031c00781d30326160c1f09495030e1acc305819f06aa33fc2fc869f03421c7c00883b30afe0abcb8687b1154a34442ca99b306ba29622cacc45072657621f0c00f03a6031c0c98cf701be31ec090811e83a7003c00883b30d621a7c0e9818f0971074e00780c70d621acc2c18119023e074c6518c7b01be33dca4a8cf3058a069417d8cfe858b00441d986b10d3e12e20e9c6b1001e00441d9869f29d1056e00883b30d621a7c25b411f807a160c2c09444801f031c00883b30d621a7c08f80e307c2003cc718cf6801f16541f081d33116031c00883b30afe0abc0ad800f060a31141c88cbd1a12343ccd98d05098a3054afe95f8801f056c08f80db018e003c930839118f5003e0ad8595055e0f840e9988b018e0184032806300220b141c88d0919ea66cc68283a7098a0f54b5b8803001e5912162c15b018e0e4465e415b8b2a0abc1f081d33116031caec8c4502b60b143cf8cfa858b576462282af03a6622cb0e82c5072e57b2162c57f17122e3c5be895505891e7e2bf8d091a1e66cc3768b8e82b757646228c3302b60e5c66d830d1a99056eaec8c4502b5074e35386b103a613b22cac595023d0f8608f83e10b2b37840638d0701c60e5c6ad43e181b200441d9860908060f84a6a853f2c790f86201811f01c6031c06c8cf708ee19dc68841d387ee57ba08fc11f18ce015462880c718aa018400883b30d6215fc2c0869f03a600fc0cb817f18da314c25881212bc60fe49448c6f07c20234284986883a7047c633857f0b020f946278c51097a03fc03094c2823f31a40638c55023e01840e9841f18a2313c07f952d0021074e00883b30d621a7ca6a84b6823f31a40638c55032e00441d986090d6217e434f845529aa12c2063c06501b2004407080dd018e047cb098c4d055e49846398c590f62319c1d3858f03a631447b78c53020616543cf83d52a2a57da3cfc7b118ce00441d98609098a31ac20184a12c79165608f80e103a63144032961301ba3134063926118b20abc63987b118ce163c2ca8011074e013c06c8c4f0f3e131463584032606587462e89d985ee315a3cfd65d10e5074e070811f018e584c1578c7301ba31349308c590f62319c2c78595009e58b40e94595802215fc020859513b1074e08f80e1018e0374626926118b2584c1578c730f62319c2c7860b0d6615fc62981d318c20d5452c834118c516562c28c5683a7047c07080c701ba31349308c592c260abc63987b118ce163c008998b18ae16142bf8a9e823f031c00883b30b0652542ca962f2682349c02780991b1e074c3cf811e83a7160ca4a8d272b7a2e6208fc595018e00442c194951a4e074c2c28ddd045e58bc027803d01324a2406c86b10d66046408f81a10116101caf4479f9b1e00f463b41d38b06031ca4a85951a4e58bc9308d43009e00f404c928901fa00441d993411b1e182c3598daf2542074c3cf89ef199e31de2478b9985f632d24f7c061061e548a0e9c1bd00c6036434f81d304aa0d841ad80c528162f0a2cac583018e525406e8011055e165464a8c7d0b0a1ec44f78c91173231dc6e68c830dda2a8a63bcc9119161a9c3588c7909da13145434b9981ba16544f787b11916004406382af192a160ca4a8c7d0b0a31fc2c78b99072632625cccc91192a15fc64186ed185d27be06e85950f62322c00880c7055e32542c1949518fa161401e80d90afe100c5cc8c7913de31fc2c789db26065764641830d170d2e66201801101ba16543d88c8b074e031c1578c950b06525463e8585007a019406c805102ae4c0c0458c83044231fc2c78b110ff20ef2588c1bd00ca018c3d9881703d20cc42e749ef80a6311498195d892ab00441d98d230b1e27ba3d8c57f0b02542a2cac09925ae031a157c4051a79033e1d383d0819b1ec409240c7973252d464340118b2a03340678011190e34841574011819a031c0a28011036916de10d821d042e33746a7446d8afe36fa008c7990b2a004406380cd0ef259bc24e84a51b6e107c22996d308da34846748ce7199d11b62ca8011093a03346368c5318a215a4b368c6e88a74c5c3bc998101610abe06780cd01ca356a063c5950afe492c2ca8011094a32cc65a8595002212940638cb90b2a0044252849d1b6e11b41ff881f1975031e2ca8011094a348462780cd093a033c65480e51b6e107c1ff8043055e32ac0b18b11018e329c0768c772d8e0a4c6d58760855f033c2ca8011094a32a410d8d21189e00d4066849d01ca36dc20f814b29ea1d94b6396a318ee3dbc65040c787da033c2ca8011094a32a410d8d21189e033424e804d01ca36dc20f81b30086058c0638c77009e4c141148ca504ba47540d4813f2c5a327a063c595002212941ff81630086488c653858f189e12740678ca91b6e107c300860b0afe031cb638293055e1d9449c87af011654ac11481bd1949033e0678595002212742528db7083e03344aa85b718da038465f8dcb08a635046764cbf9aae1652229c0cd0b2a004424e80cf0b6e31b407083ff0bf212946db860908a634f46f88955028a00dc20f83ed197e324cb638765262e1deca7a93292da608746a38cd31b9a) (ReplayFast.packedGroup 6 0x26b24e3d86123de631248bc2c313e5221646889b30d964a7c4428917138726949a38908922f14cc468854b2846059ccaf887913661b2c295940f0d2e49ec96d929f1342270c4ae8313129653ccb9f85af122d270e4d9942d111a1f34447932f0a662344125947506a6522c3518359122e1ea4ae091e69367234400b85330a7a27dc4c489b3139e270c2a889a8938714c4a0688910ea2314a4d9d29f1351254e347885a922f1b2c01f80430d7650b4446888710824a2c377932d09e612dc23d8487090a61ac4d948778a96607a299c9e1002e25ec29989e50a7b1b1c6314533a85a221c8ec88d1133a0eee2a898c4802f23443908077007a010c03e853d002e1d041688651268e18ac48a88770b5e19f41dd89e518f6270c29984152c790eee2d7862b268e23442d989530f6e0eec4d089170aa2191c95196d9138e0d641af8415307a29621ddd3470b5e16cc4a987b70ca215fc63b88d10776272c4cc890f0c8e0d84b6c49cb91a20eec35e88d10d9614b4ac992a327fe15bc34b89090dda613a4a9c2d10ca223444d689eb0aa2191cc62857f29e6227463b8953102a274c189841112de11941259436802f234429e8c790b5e245400b89e50b7e31fc4f9401791a231e448a85af002e31fc4e54c878aa2321a4e5c077007a010c03e8477139614cc2274c878c8e565200bc8d10b5e005c00a8019003631ec2df861d25465d2463fc62b266931ee468899d2546185c63d49cb939616fc4e149158a7a27dc4f0861d00ee00f4021807d13524a8c4e78533122931e6468853d00f601f463c8651268e21dc4f089f71352187495189cf18ee52c46ff48778a7a010c64387b70d761b2c01f88770dde13cc2598c8b0a5214cc4e1929d133921de35d887910ee1d3c8ec87090a5214b463f94910d3e487c1dd98c51331322e3db86bb007e010c25985290a661c24b9d83bb110e4764c6281d11211321e4f28925135a1544c628c83913a4cbca2f4c7980fa01dc01e80430a7e1f0229ec079007e010c03e86c70a7a31e2640c4251cb931fe03c803f008601f463cc4b32a9612e2631c079007e010c03e8c79090a318a63cc03f0086319263bc5332922487a633c487007e010c3638c6691a3234403c807700f601f4b414c53807e010c2b784f318f131462bb931c925301e401f804300fa1a6c62848d198a623cc63b89290d52234263ec4f70d9e1bca494cc7d18ee314c479803f008612dc25c84f311d6232435d892927d614fc4604c7d98ee314c479869b11a131ee3db934713b9234647588d11192235c296861d281a223c42998252d9a238a63bc03f008631dc63cc537096531de03c807d2f961412633c535097131962a084b898c714142a084b298b3185c3874c5380f200fc021807d0d8e1cec9068c518d521b8428284b6989b404417d9036988b1ad425c4c338d361aa425c4c158d6a12da5ccc21707e254724f7d01720d6161482e49298a92234248ac4152c7a113a3e0c477089d1ede30e862512251ea64a58331135119a64a9833113ed166604780db18ca62d22acc57710ae1edc9b643bb8a9615444cc427b84f6022c2a2976d2d06154446442c386ea0904318962284f71514bb6827b2d050aa6029804f0c1e181415a427b84f6233c2ac88cc84f7015402980510a8a1ba427886b5065902ce466855711a90296071825d1f5e1ea43d187fb0eca0eec00680b2800b012c0238fcb1f2239fc05280050552386c16185990c5656cc13d8f871fba16847ce825d122a16147e8843f1f8d168607597da8b333f440258f91058602942cc95b31f0e0aa470d8fcb07ee19bc33496f91f3a3f747e3825d0b0a24522ccc0471cfe3f2c7e880ed24790b0e7e58599014a18b431980471cfe3f4407684728553001402396111cfd09ee11283fb2c910016002827b1c3500160028255008e39fc0258f9105460aa47ce427b800a09540238e7f13de0292002c2c3014a011c73f85a11c36039c04c827b000a03122d0c0471cfe012c7c882a31f3a0a24001805b2ae116661fb8fd08587012c7c880471cfe0a8c7ce82890006016c7db85a1058655c470d42c385863ddc0258f91008e39fc1518f9d0b42029400294e304f2064c7c382fb1de500160258f91000a07f4bb680a5009a18cc494859912310b0e0258f91008e39fc1518f9d058616860258f9104aa096cad98f868587011c73f804b1f220a8c7ce828900ae016402d8c80800b011c73f804b1f223efc1518f9d05120014001805700b616849088f87058609545cc8fb704fa0b043e082fb0f1e3bcc0c38f63068205aa5ccc36f0587012c7c885a124223e1c0238e7f05463e7405282c304ba386c4f7d4ab1fa10b0e16185a100963e4405285f71f96246448f89ef12521ce43708923246616e47ee49ef809601342cc42c380963e442d092111f0e011c73f82a31f3a0a2405285fd0006015c02d8cd719aa196cb96862b29c6386c12e82c28b43012c7c880471cfe0a8c7ce80a50bfa3f2c66b8cd50b3e3f742d0972d0c5656cca718f871c36097448a85851f8e25161fa96f88b433f2c0258f91008e39fc1518f9d051202942ff85f70006016c66b8cd51fa203b41fb847329de18cc70d95b3128a3e1a052c0471cfe02940768fd0855356cc12e8f86814b011c73f804b1f223f2c66b82a901a200a401380a3014a1684bca83de8553))) (q (ReplayFast.packedGroup 6 0x421a3dcc61532410a6e11f829a8f6f0b9419645598d8a51321f0c6cf27b10dd61f08ec286e318842ac407985f64202019c8eb00f20dd41b380330c6225da019c37100f20dd41b3807b006601f42f086cb0f6e192400b807705ba1ee446b80410d7a18542df90852ace0bcc87947b98066238a1b8c03311c601e415b83710f6e0ae4455437580f600cc03e80790bc21b2c3db803f00821ee41ba82b705720dc448989050d7a16fc1bd87c12e660bcc17a8f1286e30dc4bb847b98d9601e401987b712d21f041ad954712390dd603c954700661edc00b807700f60b741ba89132a8624121bac07b006601f42f087b706ea25941bd983886eb01042df81d1210900ce03c803306ea00f439f87b90faa09741b98e508fab0dd4019873f0f7201041b990988f7300f40209386806700cc1ac957300f301e4479403380f247ac4f2807923d6229c3db8375046e192437b803f007a00cc020862103a24db42ac87b90fda479ca2f83f10faa219c8438f151c760e141c5908f203a051c10e989490cf01e4453803d006601041c4838f071a27dc83e900f1c62171c19a98948fab102c01e80410086426483f8e330cee19b42108451131d0dd61ba807923d600f4020886b12490dd603c8375124a27dc03c803d00821f54433896e8fab1b2c1ac87b70f830b84a59437586ea0d643db8367120a0b84a5986cb12411ede00b87b7127601e44a09573002e01e41b989408f6f005c03c8941126a1edc0e887d48f6f1edc32d8079002e250403b803f008201f43e083592af6221423c8f0e910b005c49a86c505ea553449f47c1802e01e43e089408fab551c48047c1802e00f4020804306e655ec7199091125a10942a090968d170d740494533af2e11421dbc36f05b9024e1bd868a80f301e4460853f012509ee361984680f301e444786c3273d01e603b807d00f2196c20f8479007a1c1439087411cbe010c8c88421008242ac6ef863b012614a413d86170dee005c42985f50cba19842c289e1126a0a344f1427b8c2e005c44e889910a61d3c330827b0e1e0adc1ac9771126a0ae4489409380f2196c382872100ee01f4049841f08f21d04ca54093812600fc02184b309e601e44c486cb12f655944b8409380f2196c03b803d008601f43e0407991c61b0c0498079002e0edc29987d512624a7c49747d5807e00f429b817b06ca06ba299c0931156235c1b082370c9201e437b934f254a223c99785330842479a299d34f111e1eec03c82370c46074413343b780f2188c1db87d5120a14cc4b247d586ba4b92299c5770c92188c37b82370fb6223c99787bb0bea0d840e891e70842099a1dbc0790c46005c01988a3120224d449587b706c21f6c0e8823b0a660b84447888d265e1eec3e6884123ce517c132991133360c0c1db821d028e63943ea47b7802e1b2c49f4093807a01041b7886a80f3005c01e80410126234403c892d120e22141bd87b6910b25ec30e8017125a00f402097230f6f219c4ad4079910a242403c87b7121d221644289110c3a01e448b837b122a257248bc01712c5245601e804110cd244600b803d008224d41bd886712c9221644289150bc6187400b8935133a1544394889923e224449988964922b00f402086c3122a245c44c874f0e121c2c29483592ee6613248ac6cb122923460498983123a18cc4ee861d11a225fc3658ab091a3277430e8577002e24ec1be88d1129d25fe361801712761924b9193f712d20d644bbc2452c45258e49792a31261243e951890e8d1708fc345495d92ba4a8c4b14915922a2622049c7db110e47644bb8093131125de3ed888723b224541dd88c892eb0d94940494b92b65ba44834917802e5f0c93c8647125d24461bd945a91a3005c49d86490dee00f402196e90c6625a411f837b28b60d74c2a87df0a5217d42058454910b18ac31689068f530b7c628474790b619a693898468cbf227442998968a671b5cc2c43b58c76197a17fc0491a6d09ee360939e80f300f402184150a7258ea02fc63b0c2e565200bc01700be01ec03e853300f217849a389070b5e26cc4688c8301270eec4b84079802e017c29989b30d7a2344365807900ee00fc021807b00fa0bfc13d94f312fe16cc96d889b012621044c786ef265a1b1c279936112e90bfe00b805f136614cc46889490626256c29e898f05fe14b4971897685ff187416f83310d7a613c3848907111a4d1c42095ad1305017e29e805e85870cc416f82fe847301249d8405f8a6626cc02f85bf002e01dc03e8471058608e49a38916858716cc2d78079008201ec11c892513d60744a79833d0cd2422211cc5bf0b6616bc468942d111e2234443932f0f9a47641dd89c313420d848f394f312961ea416f95c080bf017c46889b30d9614cc00b82c304720eec4cc890918ce26b429883b485872344390807700f601f49a385e108f246f41618740876b0744b9d42398472320c48742398126319c641892481271af401f804311362264420874f0dde503427985290965017e20785330c3e26cc2bb88d10dee0a24019854b0a5622144e584f309ee13ec27e89950c8e631444e8899113e202c40a85f525321d4490196f108be1194049986b0a26244407083b5009a58d424087710ede1d1c3ac93170472017a4cac03f008626b44ca86c726c1272e46889b30a96221429589c70a7a) (q (ReplayFast.packedGroup 6 0x1b0cc2743298c420ca203ec04d00f914ce295853292cb18946dc43ad8c0a0eb2173c58305cd258e35d958292bb0ddcc1a47cb86b61f2a067c3e9019d168615185a092b7082cb624005809200124a7c55b32c5252e013945092931814c2245f18df217c24a0c6e72e81041637c8104927f1bd4bcf493b8dee624a49bc6bd2ad91f2e36287ca926b1b0cb88492f8df25e72496c4052725249601d94d287af08441eb49178a96564a48ac24125d923fe00a8407045e4c5246cc31b27a10f4609e80ff09920f44b0348ad8e9e47c4170953f0bce0d0a392c7252739177637297988847607c9ab954884b323fc48a802300ea23342a885dd078e096421191b30aca245c27989c711dd108e46c88c500de007401080730a62109447b954703aa031445681d11c6d096646c85dd118a01d401183c7119a15dc2a886470dee01bc00e802100e6462c29888f72a8e23bc0ea80c5115a63148508e5704b2108c44e45dd91b2233448a892511ee24b447385dd11be24bc498c565274924be02a805300e601d42f09382925b236449288f70c3a1b0448a8415119a154402a80530c5611341d988ef318a227499785870b5e16ccc2f88de925703fc09e952c925308349e1879e924b245420a862f2dd65e940c6957a924305340a586f2922f123402a805127f21a6c27649158ac6245448b80b32366247646a852d11ed245e05991b311aa14acc6088c4922b158c4eb89b10a9246cc295852d1326630450245d9a74e4e542ec45a784760d7c2d3870a92270a4410695028003052c04a80dd2a6a0d043cb92cf0f1e00040b5491189ae50a2487ca4f0a62297a271c15509ba535c098813709c654ca484c25f1b65241e9ba80d501a611dc23880a30ca24c32482c5510a922a72480c0152d4101f61f6807c91f700d468a47f59c9239b43768e6487a31dcc3fa80cb001a0f42479c3a707d20ef2475c03501b61d32471d8070ac11e2e092878b06fd13361e784cc90971b3c31e83cf0b72164c425845e91af0c8ca29832691a3100cca048c981c25a8a460c6150d9e13dc9b748ab8d9e13dcabe48678c7a214c40a93fa8bb721043e986d10662620c18885af2ed5156614a8293219914f67548e9f05223af2299d3a70a8e4a2c418987088c70d6c11d82e103a21b14310888f111a221c99787bb0f9a48248f382653222666c181834907e208640a38ccc86eb0b7c198855885fb0fbc1dc428b86f62aba03ec03928f901ee0a1812680ef092c156404384fa5c041414041802a0144989403f861658a201ec03501c259e2019c5f70c0e0a1200dcb1325d6476a00ccedd230e0a6487240178d860d74c2b401590ce238c464807700fa219c23b80150a7a005c01e8041008618f400c89f7127e26243618617089e14a4384888f10a627843309725056e14cc4904019803600642df88d6803714f430a861713c9006646480150a7a00644c7933b10c62184420874f31061f6cb6d894b1291006635f88c900ee01f443384770a7a00f4021844f11e614a4c928708802b219c29e8017002a26b449789a50d86188c31f89a9273e223c429865d0b7e267200ac01710ce0a2c49d863d0a7a2504311840d00ee01f420f847300660064020807b002a151400d8375111e2054429845f0cba0f242d782fd2f5a080449b858f20f5006e4338033007e0104021807b00fa42847a182f705f644bc8a5801b07124bcc2ed401b8066010c02090a1007e3d0c17b912f05f6452c8c7801b07124bca00dc0170032006c021807b00fa08041ef893721a6163c8c440158066544c00a43758c461b0c3858709084a22aa17ec01705f9005600b8867051624ec31e853d1282188c361807700fa107c239801501a200fc01e801900360104021807b04020f7c49b83751182118c22d8e5b1ea2429c86c842511a1118e00b8867051624ec31e853d1282188c361807700fa107c239801501a200fc0208e971ce2118c74e88d185f61c442c79580918314f400b89410c461b0c01f803d008239647a490a3084a0bec388888f10a6197417ec58512690a2e145807710ce005c03d88c105ba01f420f8473002a034401e82fd0572234412e88eb1c090bf6313823700ee219c00b807b11820b74325840d00fa107c239853d007e01046ae8f232102356417e82fb10b21074430888f0cc21c2c4f9428b9182219c29e891d05162492475c03d1c7e0a5472948c19182219c47148d190ce14f44f986c30dea192c03b807d083e11cc00a801701a200f402080431a4a428474b8e37084a4e74447979f052e426a460c07700fa219c20f8473002a005c0688041118234946948e972136211e30c8295052e211cc04885e9183005403b801701a200fc01e8041118239c47aa88d104fa3ccc1c982f31e5523461c68f3d052a3c8a460c2fb05ee23041b7912491830bec01e804106de09f41c9915a8517186403b807d10ce107c239803f0082010c37a86c305161c2c38488ab084a428417d8f42915700fc01e80411c220bec71b4463807a010c76184251c090a2e30c864b081a01dc03e8867083e11cc0198015002e034400c807b111e221c40a88530cc219742d788ab08c632341e498092f5a0a2c1008e9c9157186414a828f1b5a6022299c6330a65229e1bb972291474f54c4148858dc64cca433c03312525b32019c03311f51f5687a8e4504c2) (ReplayFast.packedGroup 6 0x3ac1d04d1580a2014c1914c5180a608940454c1b838607624e3c9c7183530de31f863d0c722d1a614c261184f161450a4c1d8106022416e4c1ba12609747254c1984ba3932609ced32c2a397a5bfc56b2361255e2ff85f712ad2afe55f837d15a52dd65ba8b7e964f00ec01c80351c692af655e835b164d303e1bc8a36980b0dec1bb8a4c97fb0a542cc4bf5ab66076c16682ac97db1b5c1884be58c02472a5eacbd1150615345484bd18aa2153c53a4b9797ea2ff25c6d0570b0a41325c2c5510a9629da5b3c3e912512cd65b381e316692dae16f8b6a96ff2b6c1bb8ad096eb0dec1bc8abc8e0f103c29585128bcb179434487070a1d1a0e363868296b71b0c1ae98fe926b0dec49a48898ae222243874b538d6e12c41d980108b2717fc97b44bf8d9e49ac42094550b2612fc377483d8c8a5f1a414d1571ea20bec8534713a24a451418490c68c5f0cc436886f2885310a4318836725ed10a62a084292576287a214d2bb0c5e30ecc5792bb17ca50240b388831846103c35f8367302a30dc30d852b0e262d6cb7393bf171a1a8c35a83310da220f4295840f0a2620ac414880b108210a4c3e86f2907b15245ff47138c361be411b863f05721984430929930ce2162317c36728122dd48eb836725762d4cb3186f9110617fc31787132aea2fbc5cb840f0a560b7c41e91e7076635ccca78829251620c42b784f3096211ec2428c510dba306a41ec52b081e20f49458d7296eb2dd41b3981525762ad25bac36716ea55d42ff91d696eb16fca2f932f10fe1fb443192bb2b5a1fac5ba4b538c420d9cc0a88832576309c61585bf28be1fb4997886310fe2d4cad68b8496a7220c95d8367302a309cb738d2916a52d3e4a1883b2a89220e1b395790bfe220a388c655049607f4a45974b0bd3028415a452f8c324aca28ac5e90a822aec28a85e90a6e14fc54e8a73274e20b44488d148a2b2d3c2f485370a8230b4242847b0a7e14a45ea8c13183a27043118bd116fe1b0c3888bb318c6145441688910a5d1456207851502ce4a32388c6c305c20d74388888d0be24c6c2bc8d3297a314dc2f48485182614fc5ea8541183a2d3c2948bd097a70fbc1de4bd1890a11ec5fa82df0d8617c42974b4f8bd2121429f85410a6e2d3c5ea8c13183a4e645a784850bd214dc5fa8c12802f0ddc00b4b4f8bd214fc2a085370d9e30ac5f78c490a8e4e622f4cbed17a614dc2a08c2d090a1ad423d853f0a521b0c6028bd1181e2f6c2a7939f111a221c8ec87230bd2192498d8b4f05c2512c5dc46698cd26332602c6850daa303c5e8c54b2802566c9cc8bd097db150429f8bd317da14dc2a0847b17a63014416986b185130162428541113e30642a0928718092fce1b7862d30060b5c33d81b712020e6a5e9c5370a8235e429f847b090a2f4c2a7852917e6227c608c75130e12fee09f81b497e74a1c2948bfb0d96153c27b93fd266d2f4e3658c1117a661ac416889f31ee2fca6bcc537090a35e454285290d761b2c27b854f27fe15ba6bcc6bb0d9611ec48b4d75b0ee12d26b9c167329e144a3e2c103027e0d0496881b485830384aff400b8522038410695710582002c3e287af03c9358e116822904f9244e48996689abf00d4071924e9abb1b2c2a58722915b0d744564d598bda17a4c0b4d57820605b26a4c17b19911c9e2a5836d0e4e1ca441694688fc300dc0a280e50e99033610695030ee20324004800b01991c761bd948286db152c44f947332020db455845e387ee5bda1b6c36d0a96227ca3985e30e52191c60245e38a96227ca3988910a5a178a1b6c73f0a96227c3f094731a9218a438e83590d224adc1b68ba89a9315042a5889f28e614a444885e3a56e1c9c39486850bc61c246024d338a8a34cca89854914f5350610f97929a7b027c0624d37880a11e2699c5490a962a0a3a5c04b0e96256a695c56f2f521972694c2b92eb1349637c98a29a47030cbb994029a430c34aff4ce78d86339a68ac6c30a5d3416079847299eb0ff4239442d806a00ec20686190859339e01c803706ba606a218c035007610c266ec10302d5204e07295fe8db3038c10693271b65123e36c83cf0c86154c208847d1026117a00ac015091d335e00a930493e300544f84cd5802a6642668c0152d85333e00a91f899930054ba24cbf802a64fa659c0153255329e00a97b499430054c254c41802a310264fc0153091327600a977c99330054b9b4c95802a5fd2248c0150921124e00a849299230054baa4c8b802a5d5a291c0150a45320e00a930698ff00549814c7b802a4fca63cc01523a531de00a8c9c98cf00546644c63802a5012629c01527512c4e00a9378940b00549be42d5802a0b524fbc0152629219600a886493e7005497e49eb802a4a4a244c0150911279600a92889117005444549e1802a488a4eec015244d274e00a921680630054018408b802a022a4e7ce3f221e109488049cb81be038c70249c784be096c71b49c39ca2097484c49b38d6261cc00849ad8d824cf24d4c6ff2fa12696159965a9343195c3298200933b515cc9d4999802a100c97849958a8e563a4c7c0eb32a1262630c978e8b4f18942d34913861e244a3cfc0df0f3d114e0708452802f0b8400b4983809a385a4bfc6f5254925ee35a93b292ef1af4ab549718a9663822a1c54331d925be37c990492d3)))) (q (q (ReplayFast.packedGroup 6 0x2782989c65b2ba64c1415b83ff094a4c4c1b780bf01760e640b189e125de5dd4068924b22d6426e8308f731e0a426c83553138cb6574c98a83ff094a4c4a98ac3ff2e0d4c4e03f8f731f0e3c12986d67f0d6d4c1e11790f2a60b196cae9902d0cb6574c24e84a501e20e34589827125394c0e1ff9702a53b3c1482082fb202d442698f96c687830fc42c283c1016d440e00391030019423610d821304324bb4846502b811e49046448799057257827f5d2370cb63fac0a0846f20753fae17f80490cb600342378e8b9e0a1284833400d80761d643b284252cf600349ee4e3d81b2039407184771c4d388e711902b1ed640cc8178e751d1600d40a083f12539273e0248f9a91f7052c4e788fb0076001c9ee8765001a02c471f48fb9c7a23ec7f551038eca549a87fd0ff22060fa488450ff87e20fb487f52e5a5da4b9297ecc1b03b24bc62c186b6a5db491c74f52e5842a087484252df84b62852968c9e50d6d42468488f52a25f00ec96750a1a25e3e9489b83f104360bfa81bcf85215240dc8504e479f4a449489b912f2112391c8998049027e09841f8821701c2669a952cfa5226e44bc8448e4722663fc4024813f07e2085c070842511f52e667d28f2b226e44bc8448b991c8d38de0a58f851e1e38dc85090a9009203fc07083f1043a1d6a869c58521a54a763ac808f0eca59ea949d22b05fe3dca80ac6ff0d6e5eec30881c932b9404e782903b05ee405a7c6c04d00963e3273bc04b008e39da7d1c215043a406a7c1d61d044e5f540eb4e75809239d25c6cb8d20293e06029822101153c4e7c18f8105f63e8a626cc4d1e170bd417b90129dfb3bf479782171e153bf610a821d1e2520fe41f8f0105e63bf27c1c2f505ee3e0a1e0c3c10ec92dfe5bf91ba87831fbc1e04e75808e39d2946c217042241ea5f2cbe50e714a2620390f30e8149ee04a87c4a4c7051c0a2813d1ed9170e79191132202439c9318f9a8b7b172c2e185bd185d35e60278d78a4f359f4062526ba2260fc48805263843a40da7fec1bd1a3d3fe67fe84491ff12cce6078b32a41712e46ba920b011549868de83ed233d48f60dc9978a44f036c7535223a05a038471f4e039c063a2c06d8e229c0b381471380db1d1d381607080dd1c09485e24484b9023238d287bd4cb21ce0c2c87b52159d6239f401f8ebaa423052c09f8ee6a3f3443c2b49110a3df013c073808aa3b71bfc09b81330dc649328e9c0dd1da5462ea4f8ea6a21b44342b6910e9c4b0ff471245a78c2e198443091f10e9e4d3cab48a150d76169c5e04e0381c203747015189880e1412424c6170d762122712c0f31c49413629691c695933cac7238eb1209a3e92560cacf159a2b24cb38ac09eeb05147ba516b81be3a3a6d5c2ff1ee63d840a28daaa1e7177ccac808aa1c718d469e4fbf9f7e387412e8f88a19b386412f8fb0875f134c1d750919dde3d0c024813f212138467088eef1e8600d4024813f2d7d431e8da8569237101f603e8f48a18746d42b691ae9227039448950bd81ca41aa85bca150b7e16c458c40b784ba02da7a5c13f12253d160728ef51e263d147a5813f0426249273dc0471cf5309e12e8c26a14f037c0718e00a14703fc094509b87da0bfa1d7d63707ba0ebc25c509180765afa83fc25f268941360478e4c9eeb052409e8f7496732ce40654ef1827e05347784f9d9d22037c7ce4e799eba3e1c7f04e25acfa39e2224c04d0891130e261963e9c2b3854712903787e20bfa80ec10f02693f2e0dc847919ea3f2a808c65b08ed403e29f846e80074c5c00180ae9e9f3d3c2b48f509fbb5424ae98fcb880612da7e3c4e102713f1608194b69f7f38746d98f649f3b3c2417f8f789f230404b4a4f878a0a12f4b1f4f7787f213647b1c1570a093bce01d93dc9dd313144dc4ebd9bb61c0437f8b85970a241454144518bf218242284ea984e25d8a74fce9f1d52086c10690c29d533a7c85b821121d13a7e107821d043242f2746d4fb11e53a260ab8cd09cff0bdca4a8e96993f08840ff4bdb993e2f6a72cca3b06fa289272bc6e509d935762a594491ab9394e19881e317d9033614980cc814b3a2c7438e911d1202947464e4db1ba02ba5b3cf491e862d9c78d4e499f923e947778fc5009a0fa471dc1470eb50f4622d83d09387464472f8425236d1f563ea9387138520962a484f7104a62aa71ac3c500611a1e31282370dea104432586870bea20ac44793850d125102343c6930d0e4952719c63d082214b422f92df308d38c606e8eb492771544323862306be08ec277870f0d1a24ec4474e1b809e538c04c89eb076200c270bc15f01ee24026f4d20923b20b8c1bc934288c7223c997846328bd379e0bb94389bcb14acb634dcd8c4a65126e2c4850a0212da241c6f9081e198443092990906216266bc04f19ad0f4606d83d09b8709b40e081d49b7f1a8c35a84b08143028405382b09b7703cc1fe96a4903f101440f4d3781f219d469b4db9aa6656423aec6f50eb936de523833115612dd60429840957f2dd455f4db1838e080a6d6ce8f204a0a4c8164dab9f363f247e28eef01ca01341f48ccc9b133f7c18790e29b0b3f7c18591409afb429c17b9134977b45d484d858522d52be65de854b0a9e2be25decb0d0a8e2c0a59ec37b16792afe55f8ae697672ecc2a38bbc9af303ac0454d7381d2) (q (ReplayFast.packedGroup 6 0xf9490092a906a6618c2ff86070c1634f21f2c499094e5a141f286ff1fce0c1437191cd0c021adc7fe831723f222fc7ff88131f9d3f9e24c84a71dff544c0b186ff067a022428286e124210f9615582231dc90cae1f2832b073122fe2b48e771d9e22fc86c4e778a5614c454d4dd99baa15a46ec48bf85262892195ceff02ba126425381a107ca5aa405c865b01e239dc06180bd32f252d407896850cb645ac8c5920b06a622fc60e90f7065522fea8986ff24290cae144976d059a334445f921d01ba32240da80950f3a3fc47b0832b1fcd48767588ebb1d063b3473e8ecf0616539290ac5051f021b841919211acbe3c6c1ef520b8bfe64628c5d03b202e0bcc820516b81e2089cad98dc305ba195cba5509b8cb6175c7d185bd207939dea8980f1056e196c4688e7704e20b4c164920119a24a24b088be3186e3ff433088611012405421690a1040a426c87bc13f02963e9284dc1b521361e6a850c6e311ad426e19182a7117e1d6480fd28d226e3fee10a90a8917f0f9c6da91cb0a0910b645f842d118d34868958ffb1f7a3484865501581ba38c475882f31d2d3ff68338fe32082413c7fcc341121d3bfe1f28eff07313e363bc844a9e2704644f24eff8cb6544c05c8eff07ca06ac24f82710bae0b24b0884951fba3c4c7becf7f1eca3dae0da87990ef2112c7b4cefd21213d9606e8e311d2e0bec7384eff87ca06ac32d96a90a7e3bfa78dc58126953c4e1f281ab0a7e5aa4789839904e23c2e81d8f0b1e093c4e32d8eff873239debb19513005239dc28086e107be597a73bc0f10c6a39dc73fcc1d16ea141273bc6ff0cae510c3538d3c87cb02e432d819f034a30cca8987390bee18141f288a98806541a1f2d4b5034a067c1c6991d03923c7c7bf91f9036a1e643bc83e5097a3fe46268eee87cb0694a5a819f1efe0dbc32d82b32a22031401483e51151072632d879f0bae07221ebc18d030e0f5a6aac5c11e8a32decb787990ef25b4cb378f64989b59bcb698f608f8f101c201879f0391112eb698f12887740a47b5901f1aaa3bfa0e4c1c91e090a9e0248e76853f428479541c9a46e4a4a08ac0491f1902e637f83b3094a127424b83ff0946004405c80c3018202f421d844b1cfe1cb439786b72eba07246268253022a058c4f0839307120aacc1681aa822b02e406180bd0766004437f8e7f0e5e5d7425184970e5a1adc0e484a5093a3134129828918361f1c1e2844b087611047bf81150732063494b829f009e0a9c01880fd1efe3d240da87970f321eac3bc811d1dde3c3c7958ffd1e350a7e1558f1f00a600c40da80fd0f2e1e643c18779023a3bbc65b8126822b1bfc35b838d053e405408a81aa80fb01f47874f4981ca3c8c87b8f9a9e7b03948894f1f81ca462a73fc3ff092e39fc0b184f10a0939fe25287c701720ffc24b849d0cb613c428280850bc252d4a8992591efe4e94225843b0882030406183b300221bfc32d88a907320b7432b976d2f765d74bf08249316e03f473f81b50f2e1e643c18779023a3bbc79e812506160c3c78b4e7f81ba39c473f8eb0915306341c691f901ca06d43cc877911525b4c7a74ee5aa26195cbb693c48f8f02e405e83b30022128c1ff8497093a129437f87c70e5a1cbc35b975d189a3b940b183890a0a06acc0697669dcb02e406186ff0766004425184970f8e1cb435b8c1b088212948094c4d86ca0d340d549138f3e426a3e3c49709e202e41ff84a50a0a058c3e3483f86123da23e3c0c3010a076c22090128f3f45ac8c543d7989a20fa05cd2250766004425183ff092e127425286ff0cb6574c05c8255017e02ec1b781ab07ae141437089a9301a13c408b83ab0e5e05f4a5a948d05d648a448a8ca7241609e413a820704120a1e4898eef028a00dc73b8ef701ca39f40da92cf0f3a0a1c3e382fb0f3e3df2489cf87027e3c8c79e89131e350f5e25283ff0172196c1b780bb017e574c91283b300221bfc042813b02c60e6498182c904e209ac13a9529128a59d49f3861104021cbc06883d71e263bba1ebcee51e7a3d4478d8f531e9239c478784c9037a0a6422d83d69dcb5b4c3bb87790f061e640da80dd242902e61d980110946125c24e86ff1dca0adc98a80b905661b84908818d1e3d484624b9315056612f49128ee529c6196cae983ff093a12940d5838909e2134c7c58edf9efe3fe4454ce7d01ca06d43cc87791dbe22a415d8c889dbf002404a811d1dbd13c6370951309e13fe67fc80ff02063be27fccf7f01ca3e5e58a95f69eff051490848a981ca06d464487990f3a0ae414a877911523fe4b378eea9e4304fc90e81b489e3492c2784ef79e463e1c7cd4ee58cb648941d980110946125c24e84a50dfe3b9407880b905661b8477b81ab1e3f045cc06839930c6518c0be4ef78cb6489477280f101b201fcae983ff094a06341c48f9b1f0e3bdc790830b1e3d3b96a7195d30766004425183ff092e127425280c516264924a9480250136589c1c4838d06ca462c9828503135249e417783050646087c77b8f971dca0bdc7bf4ef79f0e57fc77b53058abe47e27b3cf6d1dc20bdc7b35225a60a0adc32d96a9244a4c4c1b780bf0732058c1189288a627196c91296a9076600441ff86ff0c6a4c4c69e80810bc14c4e32985d6a44b4c1415b83ff2626086c1099225246e406c0b195b3017e) (ReplayFast.packedGroup 6 0x41c4839306561cbc39696a901721bfc32d801f2eea18d40e49585038a061c0c78b13188a0cb4c3141c5a9c6196c454872f09e6071478f8713112e400c7688bbd22b249ec7e941c982c60acc2828d3d01121acc196833c838b196c45486ff09e6341c87182b32b0a27bc389401f82c662848c484d30b590006a5a801f0a0604ec042808706561cb405c8001030e063c6228327031a0e64162872f0dfe196c0e280c304e209ac13a82c911a2184491681c927ce08120e4c1871e1a063432d82a70b5a4bfc0e48f65036a04643cc81e503df1de42258f52838b06341cc80f10cb611dc0e241e58b8217242dd8c2e838b06340c3818f0cb60e6407882dd1916482c15a95b30bc207140f28f6a800f06d43cd92cf000e011c73741e5ab663d920e2d5b307ad007ea5a801e82333dfc0f2401f8cb60cac4548001031a0e64078872d0172061c0c78c45064e0b1439796a90dfe071408c827104d609d416994591e1a184466892890a3a5eb490782a7003e0f9c0e48f7f1eca079696781b51dfa3e343cc41c9831a061c94e401f803e5f8208cc65b115203c40c3818f031a13cc60e82dd1cfe3e049838209044e12f4c0684d327ce0a9c78681191efe3d949678713170217047908fd2838b196c19588a9000206341cc80f10172061c0c7872f2d520b241668c8b2512482c5fa8f7d023306340c38f0a80030cac397872d2d5202e437f865b00020e640cf81a506de0d946228327023258440e48087010a01fc09d82c503ca596c90c9505083e02f41298dc3038a3c3415385ad166a178474f81ef053e4b3c6aa90fe853f039406e8e951d5a161475241ef9d3e10ec82d8b8d1f3a3d9c2df85b110d22e3a0f2c399033e04ec042808706de196c0ed85e120263c7c0da87990ef2170c626829f043242420e4c65b065622a408c872d017200041cc819f034a3114193836f039202241f3840727d21f1c0ed82051e3e3dfc78682a71d3e4b3a0e4c0b9065600041cc819f06de196c454850509a63e2c9f38505097a3bdc76f81c882330cac000839906de06940cf872f01721bfc32d81e501ce04640438085027611dc1cc836f29c6067c0d2872f0cb6482c15695b30bc2404c7a481b50f321de46268f6882330cac000839906de196c37f80b90e5e067c0d281e529c6039c62296a91152482c156859b0d4204640f78cd123de0f9c944839906de538c20f819f1716347c072829f043234820f7c08903de14142698e1a8b370004195872f01720e640d2836f0cb61bfc0cf81e529c622a490582ad083e039c04c804f188a26cc90b923903de07e4282918919a20f9c2cd85bd1716347c0728d219b56424268fcf0520ba3f8c83092632c9d2e2e8168f490b85166e889919d1ea6400c83580e5211a01349318ccc83cb311415585a30562014c305860f013a0924244811900620ec426982b332a634f2000c65b01e265e419596a90172166c253849902ba048400096110dfe1cb408f86b701e21c84279865b05120b2416682a329c6334494493f52eea4a5c70d81bb170e2e045de89ef070643dc3f387e50f5e1e5c0da806303ca41ec86990da970f0c8c1f28b819a1a44ac7de830d21950f965c08b8b170e0f945c44d0d9a1a3e941848f8e9a1b0c2c18790c090d30c2c18790208e272a945518a93153e0f9629698fa8003166c090815d0932129c0d0838d01e20adc195872f0e5a5aa405c86ff0cb6000406180bd252e482c1a983e5183a0b7473f93071f0201cc11384bd09a60c8cbba8c371e3600c40dd918b21ee21a469081b50f2e1eac59a86150cc2218c43088410e9e1c4c5208a09149614b4a2347138e263434ad68a5c9a1b0d041bb8ff11ec2347c7f44b35942a2a945168a4314ae186c4534869a1ee0c8c03280dd1c623ac47418ebb1d2e3b0c73e8e9d1da23b1c1a0830b0206161459a83a72d6d0f9615a8f810a02157a000c32b0b3605741c6872f2d5202e432d83e5000110b618595fe80032f8c07882b70a8a1bfc279865b000209c4169946119a25eb461b90a10cc208144308869054e20243a8842d0ae615bc80a8d0d2f9a14141f390f7203e4b3a686c55f123a140416a400181e2307416e90e31f0208246da8daf1a0e35dc6748c8f1b1e0a9c000459b871a06ac29f8d0d06561cbc1c6872d035614fc29b852901e25aa432d83e50b35225e2df99028b370adc2a284f30abe140c28084d31f0216b461b8be30cc24e4443443e581e21bfc16482cd2ec6027415a95eb21c50cae05c865b0656061c0c7818d013630cca218c451df2058c1c988a92a261ce42fb86070c0a4a8422683e50a3e05f42cd8339112d166ec31833d0b362c4a77fc79f1e0a40b4835821b25253be605c832b030e063c6228c332886026c0c6865b2a260e6439c80f10c0e181406892a107ca147c0be802b292a65e46198c45064e483c9508ef8988b1a8c6224ef98cb60f9428f817d0bae03f494e8f7f054e3c3480a81b5218e1e643cd928d0ef21d6408e83f11e85122e015817c87cb122c24397e086575aa405c865b06560e4c1c488a9296a0f9429f8ef924024aa41a99863013a031277cc495093e128437f88bf060a1b8c8e686010d6e5c7c94e80791df2204c7778fb105f63e1277ccef929963d8203cd0ed00f23c8a45fc495093e3bfa1f2c1ab07ca482c1a98fe72eb647321f2c1ab0dfe))) (q (ReplayFast.packedGroup 6 0x4661cc86ff0cb65eb408c80eb0f4a4dc416486351ae20a8208cc9ef075e016e02d806b02310ebe7bf89ef036a07bc3cc879b0ef253d45c3844b00923bb205bc65b069e3c1481d8fa3252501f606c93ab1c09001e03c80010cb60e34003840308de107c29f834f0e965eb403e80b7094a0624c988cb71c7a12f40e483af117e06d409f814b1f4d22fe3cb87990f064c5c7df95f70012040c0588e20875f417c8398e2d1ef240f482d8141220502de03e865b00f2001c237834f0e965eb429f841f08060d941c6872f0e5a00040d48f6f117e02dc71e8f7f075d0f5e0268e7a875f07240da83af07ad02de4f7909b13ba170c73a90a7170e1d944d980b72d8e3a1a4d9ce151c1122fe29f81a9058a100c37f84a3087e045c0548477050e0aca03ec65b00f2001c237834f0e965eb429f841f08060e3400088bf13661294cbc8cb701da01f40e490e91c863ab40a591089367072458948bf81b211da3a5c4d305664862003c0790cb60d3c00345c3a4c63b840a08f00800f0e3400080070e9614fc25085c28e97001c0008b27071a01e422789b3171643dc3a5815d031210ecbd68cb7117e273c952900322ea3f4c1858812939f079496788fb809a01247e448bf9716273c93588fb21cd1d2e1c68001000e113c2e1c9b31716170c2e0821b1732384417b8e368b872e2c2e14007894a001c2e043af966a1e62003c079000212941d7838d000d0ebe25183ff093a12941d745c19ea62e3489b4007a02643dc5c580071e46420417b90e6869f101c2f08f8b010a10ea143c55b02f901e6000865b0e963484a8998a107125aa41c9827d0b8214a429f84a1050e5d1c1a79863284e596cca18c3700f2271c50a8ac1177a0a4414a8e9c850f125424f84a10cb6544cc5086ff117e0c1437191cd0c0211bc35b83171a562e2c6d585bd050e3842695d00d1a55170632d9513314206c46d7974730c665e422785c11aa936be24c84a704fa196ca8998a10dfe3f9c18286e3239a17dc302860108aa1adc23783171aaa36ac8fc89c7216d2c662df8b189b5745d48898e5d21b6271c0054d558cb611bc489902d20ce41ac713901720ba354e21283c09a57244c9498f049a43129424e8d1f871206c265bc65b0bae32da68bc3b3002259d49f74cb7a11a16f48748c5ba11a4b92626c141185f10948814b8b81ca488a489c91324452e1e2de81e50eb11d2e000865b2a26175c28e874b0a5214fc250849d03220e644688b8717162e647a98b8d85ee42a20f7cf7f1c0a06d40f787989717544c0e44b87a09e40ec7b989fb1d151d2e32d80010e9663e428e839903122e1c61987390bee181422a846e970f196c3a58403092e13c4aea4b358ef2114cb698e1c962743a484282f71e4927be01b8039006a382a4eed01b207a0bdc78449b3a45640b482e8e271ee6038c7f5491381c6389a44bc5bb01711f1e01497688f3b0c8c5c38b810b6216fc5c7474b8e96544c2e0474b8cb6544c2eb80b88a3b000432d874b0a7e128424e81a7071a11bc32d95130bae147432d85d703923cf465b8f3f1df63cbc2168ef48e97544c000865b035212943a5840332621b84b2f873926e611bc2fb84548e97544c00081a9094a113c0d6865b0bae0e3428e85c18cb6175c2ddc1c9218d166ea218ee50dc2599228ec1c9245640cc82f8e2d1ef242f47f5432bae1a626450a429f802209f462d8d531aca30a468b41c5a1ee4b3a05cc1c920d501f67119028800f06d43ce821b00fa1e643bc879b006e5b4ca7a8fc880030cac396800102c6001c114833d003f5c7c923832c800f0cac00081630876196c454838907261cb405c86ff003e107c06080bd29d60714029822313c20cf41f38317000e129c24c812125a1001e1828007053e0a9c1ebcf451e49001e18294b52f5a16f478689131e3e0a1c777813f000d0a1ea6582868393225c55185b9153d071632d8001003e53ac195816308765eb405c853f1152482c1c483930e5e1cb4b5484f3055a58440e48187252e1c4c0e283d688770fe49c943d787ae3c7c8018fd31da2456493d917487af3f948138e91171a406c7bc905f20c6040c04a8299037a0c3c01c83a70e95072632d94eb2eea058c2798c45065a0cf404485052b0a07147a98f871fa5071644b8712803f196c195800102c622a41c483930e5a5aa405c86ff09e6071405f80bb29e2007c029822313ba278419e8cd107ce14049f48305062e48c413f85f903925844bc4848907621adc24f84a7035631dc389889707ad0a7e78294cb1ef10726a7881c9030e3bfc78f829f07af3d4c153d4cb1f720bec7c4429f8b7a42442de82ff050f40dc17d8fb084eb09d444b8fd329963d4a13aca6927d62a920e4d69f0abd007e000838907260714a7880bb04aa196c195816311521cbc39685452d5202e427992ef003e5844bba81c90a0a56142698275030e063c622832d067a0824143891284eb30dc5f192010e26225c5de91591a563fe480141c982c601d404483f9067a0cb435a83b11939071632d832b0002058c45483930e5e5aa405c86ff09e6538c0e48223067a0c14a75863504ea020c06c82b3097a561426993e7038a061c77f87131e42225c7e941c58dfe0cac397800107260724111865b2d5202e431a827501060acc26993e72b0a53ac1c481c484eb538c0628d3d013a09ae15892a68393) (q (ReplayFast.packedGroup 6 0x50fc0c983b10156333a119c44b301a136c39c86050bee1404a89816109e6196c11986a3094604644a8821f003d25462798325117e23ec4898331128f072489b491387ca16fc7a982f5226d08cec0687390c02181424295130dfe54cc25c89a92b6a0ecc1198c1b186e500c47d84170e2523ee0e48a6f1cee46d245fc1c922b1225e61b8ac115d22b3a3cdc2b90e97282c1ae8a1c8b83169c1b082b916c1169e590835d15c9122e79190ed05ea439a225d4f9290e564404486e3239a00ac08889a10649079624a849d03361adc1d880ab193904d6880910f220e3a9c888844b1c7d00060008135091659b426b838903c9122e09a80011eee055c2458389287e04dcb2081ab090a136c24f8be489171bfc18c86e3239a181c30286010b2a122c1c481ab093e1254a6b448b8632043cca484851352127cb71838912ea5f82225c45b2d910f4e01b8317828a4b3a0f7c03109120ec209ac00102ae04d426b81ef07320dbc159966d2e7a591c26e855f004a14dca0880c5035107be000813509ae0e34b3681e5ae7a157c29b81aa838b16fc2dc942d17b904d6000815700a207bc09a84850a02136c0e284a70dfe0f4a0e2c44b000207bc09a84db288614047bb815700a2196ca89848b0e720714ad985f70c0a04640ec81db08de009c0408209044e079406280d11c0a03ec0038317259e05140a58f2a862f196c2378316889700040f7813509b61404242815700a21bfc25183d389164bf209ac1570a0a022492381d70056070c09a86e306490c5e0038f0520d636b481d90611d1e112c3cf9025006e051c1f6858f07a50a1e12b828f0b3107be32d95130bae0a1c000865b062e12842d3850109b61ce42fb8605023207ba2d3c001062e0484ba843178cb60c5c29f846f2a2607242e0451db2de4914b374317850e30cc39c86050bee000432d83170a02046432d846f20263d3c6be8569214a0bdc899448b86de0b541cc431798661ce430285f702ae14141598403089a0c5cb3081a931b6031218bc1570a0a100c1b7801e84e706a413981aa850f5aa4143401f803e0c5a225d0691d1e116c830401f803e0bd41798f0e862f449479982f721250a1e32d80010766004425183ff092e1274252815700a21bfc8ed84d909b626a4c0691cb2a661ce418f9443291a18dc7c58286854f185c30d8c02850f196cbf0838d06de0d64a8983b30466022c0f780c10352059c14381c900f20a9c30a84170d8a2d3c62142a7b11a285203cc6172b0201e2143c5a7162609aec79975f186107bea89865b08de225a08cc53f08aa1134060847680fb051466640798d8655a200fd0891e560bec8924007809a012c0238e9a8003001c000816304520cf4371801e8003001c37f807d0e5a0004253849900f207ba000c6ff000e01f43968001093e125408c81ef9f060e6208cc07d0002125424f86ff000e1cb403cc36f25f90006000800700fa06c40d4836506de01e40ec855b0173009c245407d83de14740c4839903de14740c4815d09421264253807d000e196ca8981c5248e0c8c00086ff056e089c7c198f903ae076c37080272b5e551c159850519a20f9c16480b91702113c5f18c3701a2198470288630f9a09ac08c85bd218d09ae4a88ce7128d07bea898007000214740f785010dc2597c1ef802f03ae0764169836f073107be03c81ef073101e61b780790112076a0f7c227071a075c0d88027005656bc29b817c838b101c96640fb806e00ec01a8e0e816f075ca6d92f0814b1b1c632407d800e0004252849d092e0ffc0d884f100f31414042836f03b5001e00086ff0cb601e4396872f000e058c21d8393016e100c2378505083e14fc25e848500fa53ac9f3847729ee0364076986307120c140d884a704d602940e48f211f3e3ee470e8f891f823e4c130800a814b02940e490492066415c80d8e2d04c22ff2052c0a51c0102de0038163072601e421d872f0e5a000437f865b038a150429b853f0942127c1c494eb04fa069cbd68635016e4eac9de9863060a51bcc6f81c9054e32e205bc1c5093a01e400381630876196c396872f29d65eb40f2800109420e240d38495093e02dc1c9805b01f607bc4f08505022a0a1cb43844a838b02dc000800702c60e4c02d807908761cbc396865b00fa53ac0e281b1035a048418b85010ab60a1c9d593bd31ae5b9cc314287af5a07941c9872d01f6278408a844b06720cb4172967d050d112e593839300b60cf410481c9327a3f4a18bc499094e058c21d82b30a0a4eac0f7c16301120cf432d94eb2f5a1bfc0f7826b862e1adc305826a83df058c044833d060a196ca7581e5164e04546d585bd259e04fc7cd90cd1c323ef40058f8e838b0e2400340b7800e058c1c9807908761cb400086ff0cb602dc250849f092a1274a758d072f5a34ac35b8223062e36c205bc0070726000403e844f0cb653ac6aa407d894a347a02dcb8b1225001e32d800700b665e407c839880b7001c03c800100b61294250815d035a01f405b843b0cb60d3cbd681c503cb07948ce83e9231d071659381190b7a3fec723411991f6071205bc00100f2016c25284a1000e06b403e815d087648bc82e90671c4e40ec7b98c4d2076085480b405b800e01e4000865b069e069c0d8853f093a01f405b854113de046426982b32756016c7bf83af1c2207ba1d7d6930895) (ReplayFast.packedGroup 6 0x80e10192970abd23eec9888bf894a113a44bc35d0a5a2b82436c0e5214d1e7e31982828f3b42fc2c7910a8f3717dcc44476b9e3e1e7a066d11521ba44e47ea8ed301be050406646b9861e0c34896465d9f863e541848fa88c6b0d7c52c4203ad36080a2e1d06d200a3d548e9851c8407080c2e181ab0b83057432d89a50002170428245c38cb62694000816129f217068c493e90b35168e4c8852b13a915662958b0a84071564101459d891646da2cdc1c923791566000865b134a05748c484a10a0a4fa4252819f138629bc535853d8b7246f2139d4572141080eb4d865b000214f41c59667035209ccbb194e31cfe009c04e94570cae0ad497982028a7b14f434d86a91aea53e4000850502c60e8229ec0010e666014302962689e304fc734902b1db1125610c92ce8923645c891448b9cee29c42968a6688a33f547aa926105fd0fe636093ea84f309e429e83f921f1045608a849f092a127422886b6822b0b1408a43d782820f5a04dc09b018911362fc86090899112e2fc860908a907be4f58e3503dd0fe614c90b887cb1acc3588f1287c7042cc2e43df8d9e1b443668b7887af0c3406643ab80920f5a177cc5b211a41f410b90e88563416c67d8e3b19450a9e1178d7884f3156429e42758bf2182c142426d8bf2182c141426b8ed61094a9642498bfa50aa119c5f72ff5079635f886d1b5107162df85b917b9070e7bf85c2822f0fe41f14115a9ce113a07dc23b2c05028e0e081d8800300041ca800102c2196c0f289a1038a1214051853f0942127c24e819b030a3f2c1cb81b9038603ec37084850dfe4bf400f40fb92a21b8428084850dfe0954b0c920104fa32dc4d4924706464bbcb3f8f1b01aa03f41ef8ef7170203ec2d140a38cb6070c0e28001022e05fc0c98121094a129c37084851342079437f865b12a204541cb96a9037265e4051835125524b741a992770c0e1ce497e84d30f3a2e0413589c71205028e37084850dfe4bf42278951301a1b8437f865b0c6a08cc13686572886134c12480d326e2028c30882a70021092615582b100a6183c124824d03dd09b606a826b138e225c50a8bbd052a17042df8ed084d7072488941158dfe48041cb849103e6045208bc65b022e070e1a7976e822f196c00081c50a0205840f289a1037211dc1cb811704d606bca5a8ef7038656cc1918b810556168c136859c8387196c0e1426b8cb611dc9d5801f2b660c8c5c082ab0916168c135859c84db306c1a8426bab5e076208bc65b0002071428081e5134206e423b980d2d520e5c370848509e609ac08b968b28b24b04900817702e60bac622816703024eac9b183b309e25bb42fb85452aa2329c5c08c3704da105c1f2426d97062e545c4942316e1045e00081e513420714280826b0cb606e423b980d2d520b14370848509e6045c0d780bb018609e413682750dfe13c41d5872f0c21045e135865b0a0206e423b980d2d520b1437084f303024eacb768117089e09d66229247064e5dd45c086b90b4509ae32d8501038706e423b801e822f1b8437f84a329ce045c0e18951022a0bba0e2c00103ca0acca7c807501124fa41cb81c504d6065c253849902fe09d4225865701a6009c05195ce88970acc06a81c4854f37746938c2918d109d63718cbf2142157ca21426b838a0004159839729f24fa404489a101aa5b9406994b50cae06bc01380a30a6e0ab42af976d0405071600081612d520e5ca7c93e907fe0fe404480752e2e09ac4d081e5036609d40cb84a7093204840c9817f0f3a462427981c50cae166c9e28cbf0abd07168508205170230dc22782a703b608cc55e844b0a4215142b988371066214c3a786610cba07142e0444b8abe1e6c225479d9bce56bc1a9860f03dd167655e82b9141109d6a7c80892e2e076c00f426b800205848c4826b02fe064c24c84a7032e551c12a89a103ca1bfc27982b329f25c5c1cb808927d209f492381d7016e4bbc19180270e5a0344b42879d243a45d472e8bfd222509ae00089a104d653e404493e901d2035406992ef03e6009c101426b800205848c4826b0cb6127c29f84951f96066c29b95471342079437f84f329f20e5c48a808907f24fa413e90a12aa202dc396879d0b3a251c17a8f5284d700040b091891342079427994f92e2e0e5c48a83ff27d2546c04490a1040a551c13a8181170222fc243852104d635d245fc8bf0d73244c47d4275811242841028c4528b230ccaa3827d035e075c013802b038205f414184870bee2e046ba873904d71ae42a28274838b071413549a1871e00024a8d7ad09a6544a2d1cf3329963ec208ad0a10646088410f827c81f7272c08a80fb159239240a082f516ce39c22cecf33229e45647d891571d6a392c1f683d0892306bc13e961909320484986444b9f36443c8768fed222238fc840922704c23f12119ce4b22b2424c8a5915521da038c6a941e5800205840f284d72312591c08886ff0b3a5eb43968911064a0094015872f056653e404483970402034c26b966d00a20ac42d1860b0c1e59dc24f84910abd079602880010dfe06e47bb844b090a136ca21873901aa181c30286010466127c0c281e5239508ce37f80011eee112c0dc84db2886035439c86070c0a18044a8951300a20584280808b0cb611dcb548397071e175c1194951890a014425384a502fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b68fd96148b3b038428e4437874e0fa41ea41198f2e1e643c1931702325b1c2ce8e808233384c4398e1e80b71ff41ea400b8016016c201865b08de110c21b843d0231016e00581a51386002c2508f550322067402d45ab96362ada2cec7970f321e0c98b94c7024d13c609f83c182063e5a0e3d317119106a608195f6819b5fcc64a400b8016270c2bf865b03926072005c1a90306196c00581a9171a270c1b98199070e03340b8836f032a071cab0848b1eb242c417b913e838f101c0b885d70dca071c26c83c0819b196c4e1800b080e06a40b08485070e135c26a81b918a22e3427885630a4a4dc406644f1a41a521406643c18a06101c1e087310bad06a632d89c30352002a248c84131050f065c28490838f53f42f085d7044a16b20d4d4eb0741002e0058199001614044e181a909ae22a430641a98016140c2428501138606340cf81a90a4213c20d4c00b033e140c28089c313f6002c28088a88017071c26b84db090a270c00581830e6a14841e08b852375002e0e384d7090a270c005943f094e0e84a6b8dfd1bea15a4689400b838e135c4e1860d038e140c0d4937706ca0dbc7bb84d709b6270c32d8a6701720c141d09525295a16ac0e4800a838f140c28089c3038e16740ca89ee8b3b071c1e0c65b2479071e4e181c70c1a270c0e384bd09a60dcc72f906d24c23f542ce81890781167672f906d200a26a42ce43c19eaa54748de821b2229071e4e1836f06e6071c1e081890cb6299c281850109e312445ca8731170912467ad8f871fbd0f0632d89470cb6299c1e0965b091603b427843c18cb6107c3cd92c91396196c53383c129ee076a1e0c5bd170a42cc8e491211cd60f048ca41c7892206244e1865b08de134c26a85030a022e542d597ad0b4a158c301879b02f205d40e394e68923196c4e584d309aa270c27989470352129c242865b08de0dcc1b791f70bf61e6c97e85a50b7a1c4c0e484911fc239b42e19078801741e48918e6d230e439455e800a8b3b1674283906d027e401404894ba973312348fb45c38b863b725cac1c91cf12e36a7b9460971732741934b6b85c22daa5c4c377181d2e1e30d8d2896f3185c99d48eb808e23aa38bc3390e2d2d9e09e90a296a31b8ca3f4b4f828a3bc259ac20b1f5924a60258928964f1864bc64b218c72659a589c36f2f652b263728ca695831b946504abda16a0974736428b851629624fdc54513f5299eacf846e89e316f427849fb9eaa46ec7c384d71fa918368db91bb0ad241b22fdc5fb0c1a11524f7cf551f0e3f524eecf5521560bdc89c49a19eb626848a044f1a0ea13c488f49cfa1fa3e8418590ea939703b4cbc49c786163c824e1c65b0002270a177d2ed05dd270e1b98740936702546ab49a9883e397c2278d45094a3d524d0c2f7216520ee8a091851eb627ec7ef4589907616224c8c055006212241d484b892a324ac8d942039816153ccc741c5838a080a4a3c4a52ba606a2495ce5b084a4632156c5f70bfe0ab247dd5b327ea0c9238dd06901ca44422ddc0dd1d9d166e07280dd1d5511ce1b0835b1741114679b8f2d05e63c420e3c053038e07ba1e8c03726a10eae07b965a85ff54f43304203ac2e2f8209ac2ff0cb600041018731026a1144c98859a826b0004101873105fe13cc32d84a1026a061cb4283d10bae030c9d083aa87a30bfc2538001094204d40cf871b0406061cb42865b0b76167209ac2ff094223ec09a43ab83920f448914135ad520004101865b026a100cb8b847301020eaa09ac00104064e8417f84a1094a1cc408b91b71cbe0acc06a892b091604d40c493a322b6270c124825f141924aeb42859c869f0d3c8cc43d192560ae41e845c3827e40aa2ddc4031a09114620392fe85ff16ec17f818f08a20004a5a865b0a7e26942e145bb88a20acc32d99790b750f461e88a269257284450b8a0f091e284a2ddc65b0002080c39885d70b7641b2454c0f32021114617f820300021cd434d86a90336505221dd9652375033621d80cc85ff0bfc29f800105fe196c10182b312921cda1e8ca2b145e123c51442ff8406000417f968928510bfe17f865b1256000410187312a22166a17fc00104061cc432d951105fe000432d83d1134a14dc4549667300e064422843d185fe000410193a10e62045c32d81a9277a26941e843abad125ad41d042ff8002080c39881172742196c0b09717290a1414b33951107560ffc7aa89470a6e0614c039005040a5ad40808e9f05fd251e61987349257100ca8648a99eaa016e836805b0a3a401217fce5f1eaa498417f886d81c6445217fc2ff1c763ea21e8d2611faa397c7aa919f23760f4476945bd90da380a278c4f11fb50d3e22d8ecc8407080c1a781870b7a080c1a7818b11f51706201844e8b7b17041a7443b9faa43741869138869f10ec32d834e887710ec32d88a900024bcc2cd4451ad6a0e8a21dc20308760acc9d5443b8cb60d3c21d853f0cb6575c21d844f07fe14140b183c50002080c2de966d25e663c422845bda9f206141ff844e88a3381449585bd08a124ae8c38fe11eba27ec8a1443b8876196c00092f32a220acc4d282032cda4eac08b8e05233e46f422885cb325910ee32d8001134a080cb36816129f2061421d83ff1386467c7aa8fd512564642489c0dd01c2381a481c5310a562d423cec79d2245) (ReplayFast.packedGroup 6 0xe64336839c8bab1b0c170843280ff01fc23b400590422e5431480048407080c0e88af88b3709c49c4446b98ba425460c90ee800b11ac002973d035511ae4108b89172a27ac00281ad296a00140d68821172a2e346018b9717ba0e646dd846b201241c476b8fd9012a166c3e2446b971a06b462c848b018636fc1a8959d189a2b7c12d856d2031110633782d7104d030633b921a800b300c2f1882117122e5433180052e7a06c4060846b0e8100165ca8b89000a061c66689eb171a107c574825f172e41c48df814d0ba900165ca8b89036203042208bdd172e207c7ab9193000a46fc7ec83ef1766532c1c9913c8cc71f1c0d88821172a2e345c485e30cc6300c5cb8be5112e097c62c89eb8cee1d0244bcb97021a059c4f58c47112e2c2c5808af508fa1044acc49eb82ee56bc4f58031078a58ec3a04c59a23215b48184c4d912e2872235d5ab08d60554607901c95bf446412d90ac8f8f20842f18b95030e634a2f1c663180620845c68b9518b2313466685e302ee2e5cb5d9071237e05340708b9517123b5c673808f04be322457482890cee313a2f1c8210cc62e5462c8c4d199a2e345c48c030f8e63642f18bdd15be097cb158ae9a23a445c2b5902e95bf2be483891bf1fb2469407084c516062b7c1bc8f208f8f20843318b9518b231346668b8d1712300c673825f0f8e0e4c57447c78f8e4472673caf920e246fc76b80e1029a023c667d605036933367338e610ad638a2626cc0309152f96715856d1cc52ba6ad58cce8ab32ba42ac8af08bab1754a274bb3a23a41c48e28f571fb2039410d80ff31352086601855c8f8f30243e3835d1765198e60188210cc6300c62681b1021a339c666824307262f92682c37b2649339e3318ccf8e820e72121c63304924afc22a8247048638d2666c46f0cc7300c33188218aba2e52331c8210cc52f962ae8b889043208416b862d10d60a0c6b1824303ad198e33182d70c5a030cc7481b10492091c121810d1c6a1152331cc0305ae18b43318245050620860c38be48f8f20841ae8c088cc70b5c1d186630f8d2ff6040847097cb2ff40d847c78c5a1f1c5f284b3030e0434141824702f9316e92092432c412f7662d8bdc997310542374cb79b5a44342b690d505263b2a32fc65f3201306ec7796269807300c60d4b6596ca2ad2653c1fd0645270e4e18ab4994345bc8b8856d209d32561f6919698cb430c8354b6596ca2ac2601cc03082a15949d14c5d98ba3904130908298bb097c12d8e389807300c2374b3981ba2ce262dcc5b0ad6159c8294c5ba2f215a48284b339666288a62cc0f30135313e60e950c989b574c622c1870965300e63d8c029887092cb704c3387fa0fdc1d848bf8c4a22fa618c6710cea0e8a607c33b0672022a601c9311806303c60dc5651729303e33b85651711300e6018487302a15945ea851f172a183c9ba92f9090e147c5ca964b171a311c60d8c0f322a41542b6917a98374474733825f0e95304ec8a835d06c2282a607c53106ba0d8456e4c0b8d9655043784b4196822ada601c2d70aca121c28f8521172a09240c38bfd9b7612ca5f2d55f2bba19f25d0c63b240a145a5cacb95174118a68eb86292af611ba5e5cbe522a92e365c68bca97bb41548bd856d22fd2ef65de91b697132e245ee4bcba2ba41142b591629743419c8d9856b23552e565e58ba0971b2e545c64be5a08215b48a94be3848600c25eed075238215ac8e34bbdb2d241b25d0cbbd20d12e265c48ba09797159c2b49064977b15b48d6482781e634f2395c411104e1caa5d0d0770ada470a5cac5670ad2410a5c6d0470ada457a5c4c5670ad241ba335c6630cd52d9652d8313148d2d0652f831314952cee5b2931917952c6e9798273064608841d04abd802210946344a6780220ecc061844a8607226c3e6889d265e07448f398a7060527eeaab91f328e5241e07689068cd719ac308490392062cec2968b4093b318944ec49ef880e100c33e49d9847610ca4e5c4032ded271e20384030d0117061ff85c0914300441f883e91b9d1f8e3f188a0868721bc1a1823b140d270e52d837b146126b654b854914f9179638785e50e19232629688c8928f26b430e896f111d232694d870d110e4a2c8ec887c8e3b47cc38e48bf8c3a2852454c54b152d211e2a5852d0add1c4e62e89d9189d1356cd489da899f4dc4150400b86e6002a152d6c72982585208cc2a524f9002e005838d070a04646b992d724fa0b3428085032cf9063624697ce82330dbc08c800b07160e341c28713097a133c26b89a90319133e89c906d22ee3f548e989c6831b44e483691772376377c7698de30296474c0da8b850f2e1e6424697f30eda4c5cbb18c131cbe5b1c423969c823314040058713070a0e3408c804f0a0614fc6298d792c2222fc11389dc8233002c45484d5071a046439983850e260dbc9c489dd0346067ca7e41199152135c267841f00160e2c1c683850e2612f42b19411031a062470281c3023206d483648a980160e344d487131152251c46449a98dc21cd24a3c48d082a5f3a464c00b07160e341c284bd170a41dc8c28fdf228216ec4e348a980160e3438984d109b61364bfc87350a7e10ec5c28a77209a2a023cdc61725223162398c65b24351c4e32d98f90015180e31d8639155d17ee39c87408b872e242dec37d1445)) (q (ReplayFast.packedGroup 6 0x356a359ce4318aa004401d8755262e363c63499ab1a9d15d630585f904fe00441d98574844b068c08ac54102b61a9c30086b10c161acc35685f90afe160c34f8115044a06140cd828313de386c502853f1396076433e95171ae127be30585f903360a0c2bf85d72bb633cc1ca8d70844b067408ac15b022a17e43008cc10cfa27bc67182251c1e366c0d34115844a0e64afe815b19c608948078cc10c1617e413f8cc3034e0a7c6c78da1142a14640b387410a8a1a9c35986ad022a000458f8aed28462c1a661c15b1986182c2fc822504fe33c64f8874b1b1d338e112839e9987100ca844cc1844a056c2bf8407296259c41158d70844b160c112836f03b10896112815b19820e240d28c552bc600441d9860b0bf23094140832b032232c64508ce31a3a14746584cc1834a31540c895e3114233cc923960d140233c2112c15b2bc6004401d86a70d621acc356857f0d3e101c2eb94b12ce2386c104822b044a003c6618cc1034a064429f8a05139634843aa93170e264b3cc4c4d9b8a32635233fc57f0bae38dc30085f9186219fa697d5fd072609d2389cd4f0e25168e2d1852d0a6225e2637cd9b002237dc6378c291a5d35fe30585f9050230f450a4d4b9ac2351c1498c9299d333a46834d399a9608741088d389a9735fc1078d4a89ab00441d9857f2e9a135269ad5fd034209d613a80111b4a37fc63a8c291a6934b66d28cbb05f634d2655c60b0bf209fc00883b31b2e35846f88d2d33124b7a654c0110076031c655989b26aa32a268ec011007634726d0c25b04be315a690c01107d2371a5c8c40300220ecc304963d139601bc5c84ce9818e330c6744d1da59e32ae0a2814b195533ce30585f9050200441d98e3899e3344465d807d19e133a68978010999f031c6748d2701220984667457599e65c342ba8a1498c309d46908010984f00446308d1d184e368267bc07500de11c262ac0c719ee038c62a4d9389c204da6a7d61f19d134660638d069a1337240084cbd99fe05346c94c259a9e30941098d1897272e4c65e45979c82165c6844e4380220fbc6e94d2199e633fc62a8c291a1d2cde9878d21166d39060a7814d19f5353e6128d4e997b34240a18cbc9983012c0248cc09c7f01d403784789c6729fc7198a3c9c7b163c4dc4e3b87e63eca71cd74d332e285270dc6010bf2386a71bc6010bf238dc33d4cc3998633ec0a08cbc998704fc0a58cc29c6f5bcc33f4d578d76355a32ec65d061636d271acb41157538ce5288313150538b60058b649c572ac427b8a8a9c53291cc298a5a9c37135c70d4e27891212d25ccc56317321592711c0f505b9388652484f7147d387e59784f71655387670e86d10dae2ae270eca490d96293270dc9ef1ec5339e67383269c3303dc90c4e15864656c41004e13a0720c3481146b9a1a21ae47e14e11810e022419e4cb7996e09e2707c4452b8d37261f483ef1b91383628181649c17002c09a4e098abe5bd42b14e03acce5ad24aeca311552257452d4e019416287c5048313143537f6a5f855e9a3f1a6c68f4df584fa61441414de3826604dc01581112add377e5398a6f149e0c4c51d4dc586624f3a6e1c211089136fe01b803b1e8d36d618790c497171ba45c54db1890a0fdc1fe84e70d3637126d7c3f716fd13b62768945096133862cf8ce09b5b0e9c1f4965507a935e636586d71af136ae7738f17061e3ca26d4c6b509d935f624284ec99f300dc3ac48d78dd2235a04fc15b096e1a7404f4c59829e051c79a4929a2a624a48ab466b8cb6416c9aa8cf919ee19aa5a7cb4f18b135e63698b8e98b33dd462c81431dc120fe41f8f6c849347a41244d738a9238ca5aac5b90b7e2d52494c56b208118c606f892884930914318823304921842310c4870969010e319804284cf074431082669ac708ec37d977e8c5f13dc31743038d8a0c0a6abc5b9308e4a0c5bc486f8b5e0f24bd68a588fc70dec3f1886e9aab18f49394d5388fa151c2f84d458d7e18ba695c6f70c9208dc92b43e185be0f822c4c6150b112e8623e8ba0897f16e425f4b7d8af2191469247a98daa2df236ec6dd0f5134a6312925e88d30f3c40a884d08d2604c9344b7d8dae2df2624c6bb0d863122690d3111675347e35484b69a271aec3774b7d8d962df25c3d8c524e251ea0f2c2e103c9251e2bb89469003200494a45db85be176a25fd82310022e1a183d78b060e12fa67ac5b9310514d6363853527f1339eba9832c999b16fca2f48678c32219a5a9c6a716a532269a7870b0c4a2852424c5b910911d76361875c90eb1aecac5947a8e3b0dec38e887483eb07d4a98436b86d665321ebc0df07ad317614a82992175306e2fe86050cf117ce29a85f295eb14d460d4ae995d2159c57a499d8dc60e6c192822113391f1e7eb906f200e45f489d830b0f8d31665a78f751e0d313654d835d14a9306610c80df1c75300e01b80351c192d4e34f86b30d622d4a03fc08700fd2f9633b8cf497bb4b1cca14bb3848257225bfcb7f20d92e3607182190ec52c2e04880951c0d2c069ba866f0cce3c0a3b1c25f0ec6242257cd52f06a609440f74af598b2447256fc40118a127aeb5d80292d55225e148820d2b95209e16887a490433aa413880272e09110633384408f8f3f5c1608e648e971d2c1ad836114bd198e2449421006118a612298e68bc7) (q (ReplayFast.packedGroup 6 0x12c0a5821e84eb160c2c08031000633542fc869f033e02ec38f85591ab6349c12d8d8e843f348400640158182000c008803b0766342c06382c502ba09d46f883f1043e107c226844b080664c407995bd097a022c6768209002a334c024813f275e06a200ac4bd0006004426b8b25002a37bc6e580992cae116c649421f80060304162815d04ea160c2c082810506087c090819f006232ac05d81d88507000c4688df2843f000c140801101820b140ae82751be20fc468580c70076160c6b085b7050657f46bd814b121a020410f965b1a8e196c02594df26a90a0e0018011076666246bf42818006375213ac0031a16031c008803b0afe65dc2eb85b5080e280c6b0865b2ce23144104822b1af6351c0a5804b04ea4d549dd8c3d051258446a54275800600441f48dcb0f623752136cdbd199601540298051000615fc6f88d471b9627fc71e42258afe26344c085b312f9056e6658ddc822b15fc0e28bdf12862f9a060c6ad00062d4a05bcdf30007000c05b819700e6182c2fc8583044a06740cd8397072a0a0c0ea8d70816f1504001806f00ea14fc23885f90c02000c66580b70a8a030429f84a102b6045433e8393071a281208ac4f30e8200044ef89f507f22612060c00300ea045413a80c104da000c0288b9319960154450800f00a6011403980110076182c2fc85832c1a0a040d0828303aa4b3c6304281800609d408a82810e7a0a7e037807508ed0a061368275000602dc08a8051172636f43a082810a321572140c00300a6332cb06805511420144007807100de01140398075002200ec1d986090c16069c22292cf24f209543354275800636f4665805500a601442bf8ded19b666a47748dd084db000c03981a5121a08941c6805319964cfc0288b9300aa22840078045002200ec1d9860b0bf20a04967832a844b000c0adc053199601cc486805509a904560018de1199601544508053008a014408a83931a7233a208ac0511726332c02a88a1001e014c0228011007658349678d06816f332c02a805300a21a9c358857f32ae656c26089bd136e26e42d996313365000e2a081150d4e000c0cb80b70c0209b4250822502b509b6001819704e9089633b85fa816f000c0cb80b70006045430585f90b06068c14184a104da076430585f9050615d414f8c6f184e36841128a1484db09d4236826c84eb045400184a12c1509b600181a30cfd089600896310ad6668205bc1a1000702dc001822504da06741cb827484db02dc001801107661ac434f997731c502de2a080b70c1617e4112828304da576c14f82af184d09b605b860b0bf20894141826d08da33c2157c9f10e9509b605b860b0bf208941418583326a15fc2eb8e371b0108960cd8002816f0674001c2250006281400180b7044a0e4c4848274844b000ccc58919070a000a0adcdfb1a2215ac6f640b7800606942c194951ae2160ca4a83931a59000e008803b0c1617e41578317016e0a0c62a95db0aea0a7c6138da1142a305c1f885b7044a161432d8c57194a0b1c0a287c3000657c205bc317055e09b435386b10d5a1a7c2cb82ef0d66576c05b924704aa47a4044818f017627941f2815b01fa2c944508a010562196c6548cff19460bd467d42b19142056c00883b30e8254240008d1919520ac2359c597062e35c22cbd5fd062e27c4157826d0c02182c2fc827f0b2e19f40798445018a009439f815b0806058c60793210e9632bc7c38cc68b2f09b408a86a70c021ce42a08740862f0abc136811500220ecc30085f90e2a0c5c33e81a5032231542cb86b30e260cac61287b119611c4e2fc8601055e04541368715062e19f44868089010219ea359c1a5022a1ac42fc8601055e09b438a83170cfa1a9c30586ad0d3e0a0405b9369011219ee29f84708b2f0e2413643178d4e18042fd42af855e0e642bf951702b50abe136846d1a3215fc2eb865b034a0644af3815b2a2e0abcc4c8cdf0a3a32d2157cd190e261da43e48d071ab627f46bb426d8c021ac42fc869f1bc20abc18b867b1a5a576c7ee826c862f15fc4e585d6855f0abc0d28c55002200ec6888dff197633cc1f885b7248e35340258316855f3784b7999750456360208ac1150b2e1acc0ce819b072e0aba359c1150b2e1acc0d081a3055e19dc80742af855e09d6b0e82748d671acc08a961d0f9e0e346b847cf8d660454b0e8d808d6704542cb82af070a0e4c69a86a7022a0e4c3008733070a1acc3e781a68d67160ca4a8d2c8b2f04542cb8197033a0e445024597822a587408a86b3124e28140c581a1123e12846308d8f0b2e333c6344a05ac3a35c24f7c0252ec5249e3598115123e249c0d08d2e924f0e4cb0e8d2c923f15fcb128de08d670454cc581a30d6624661c68d80921365dc0ad46b3870a0452109c0f9080631fa08ac541022a065c10942258afe28544a18b19162d084e08a84a1044a0e642948115044a06844f8818b04261acc3d88d0918aa182c2fc8283002200ecafe8d010aea0a7c61a8c271b42403c32d82c726aa1f0c0a6931719d6242463546b3873217e4300867d0c160a0cafe8575053e363c61a8da112321acc0a68dd2923315fc025891f124e24644b18922842715fc2eb821313975bcc6184213873215fc2fc860b03420a0c2c19935031659c41fd8d0104261acc3a58cbc8427160cc9a8d270426) (ReplayFast.packedGroup 6 0x12f446c923f00a206e42419105084a36b43ce8901222927f62028c5093f752d4757439f83660e7a4f8c18f1fdd2796044820907ba0e9477949cb82fe3c9a4bec56d223d130e2618fa092cb1de4b69496387de0fac882910b075253324a1cd6d029a052c09f8145223643ac7d08f27127750fc486d73d063a0c6425384d107550da61b495af1219249e2b59130923f39ac717856b1cc924661768173279924361228369018652ba484c63f0b7249bcc1149078a6e31ea468c76d0f562fc406448a186823372449c103061e0492445c29519dd215e054817c908716dc0d64801824638323f1cea3061a3a021d6c3ad2d3d1f661fe973508dd1f3e22a93208f9314dc30647c39002608a2d8c5b90b622f02356c6f51a51099631286ad112609923d8c05126d51d7e936946481f7190c2bc84110df6189411d80fb1ac61d7c443850b12c91dd6ca68a148ec718e4424471f86e629943b1871f0d8e4b54536471f8e3e13dc2a786d510b6226c420990d06e6551c97b8a150bfe1afcaba86ef173616bc0e289fb29e62cf238fc6d51316261c36395470a820dcc38f92d515de17fc5588be10a9e55d442d8769a4ba2e7a3b1ca650daa1bdc1b987630ed2262c4c3898d0d8e551c96a8aef17c2153c558885b1136497436e8b9f08fa2f6a3b4c76923d629b23b4c4f70daa153c42d889b108235123b1c37316e21b1c96a8b6d0a9e13dcc868b6e8ea721e4c414715ae1637a43a947138b7201e236cc61713291ade3b996348d671b0c3ed836129011ac63ba96148d5b189438545558daa1f642aa847d25cd1a9e31e88568d3f1f6c9958ccc848f4a5c0ba98eb048e2f8a21fc43f086a0eda342c143298919fe35d958c8cf35a348a8466bae7a069a314c02501a50b067278ff51f6e0b04823461196663014530460b8d460c92260c4c126ea4bea304c6d128cd180624297a68bf7155c540400380062c02220c003088117e600198fc8bd7000cb4c45d5800636e22dbc0031a79138e00184e28b6b000c48345a38006535a2cbc0032da1165600185948b07000ccb5458180064b122bfc0032f8102a600180a88aeb000cbdd45438006488226ac0032f0d133e001921e8983000cb96448380065362150c003054111ce001967688db000cad44455800654ca226c0032b69112e001946287f3000ca7343e5800649321dbc0030c210eae00186b686570e9c1ea43178d0a611a183c5ff0c0e19e2177c029005e106444542c7847e08dc50542c594820df451542b18d76611c44688410dea18e42dc830712c50abe517837b14b10a2e00180eb099d0a0ea798a5885030a2c5af4275b2e62ae2139c6e52aaa3244ab1426d95720cc4526425b94ba0de452442259a2a2e2a10fc555174107661ae85d483a719243f1415b89e62ba2041c2df0105047e2018db0822b03e45f2401181120042063c0e51e9503061b186288177186424140b797e65d0a051c0350db1011602297c481070df4729404781462fd2022c5eb1ab1005697982728023020c1db400f8a6224ea001c69f0bf2182400883b30006003c02282c5002a06540bf81930e3e4b6422a85a2808b000c00780c100220ecc304804501ee100c16281932c7901160238045001e18042fc96dd0cf1011e001800f016e074c02340b7801e48f406040478006335400a800f00220ecc22682c5032a064cb0c89f1157a2bc42398d8e808b003c00a800300220b140c98045084a2af42368c74808b000c00883b30c1217e4060800f058a064c22a819513e21a7c38f961919aa280c1159977002a2bc423994ce802b003c00180c1008a37c405d865b016e011c0ca817f0326005467640bb8006003c00883b30c1217e4023819308aa0eac6ea4045801e000c2bf85d732ee101c32d8d612ce20b146bd819502fe064c6cb8ced171a31b200ac397000631b46cb8d610b6e038c3b1400f800600441d9857f0b060054039805300aa332c0078d0b3366343c4ed95f903aa47a44f6853114ce2602007c015000600441d986090d620114007844b058a150c0c392d91239003e0228015001e01bc03a800300220ecc3048225017658f455e40bb8006005402282c500e201bc039807524f2061c8f492d90b45011600a826d008a12f4cad400f802a332c02a8051001e01bc0298075000600441d9860919b2373c0ad813f08e258f420f8c39124901166658055114201440078053008a000c008803b19a6351c6e58df1027e08441d3858f00b7016c3a64015800600441d9801532262794090804780060b1200ac0150176011c0018cd5018217e434f80c70e3e122a063c00317220b1205dc0c12d22011e00a821f0b5e18042fc8047157a045433c867d0726587405d838d18c102ee55e801107e2031c4218c691aee052c88140478b0616040018015043e0b14090803119aa17e434f819f023e02ec38f85591a0e160c0ec801107e200ec0638de11086363c6478d27008e096c6ad92cf0726052c6bb421f802a030400180110b061604162821f080664c413a8d0f018e0484018808d2b8e31cc21280b10eca1fbc14085691bfe37dc46895e309ae359445095f3186a0032140c01100d204fc1dc8cd9074e2c946e74275843e16d4c15421f818200546838ddd018e000c162815d002215fccbb85b5080e280c6289671041208ac09082751bb2350c6bb8c692bc6)))) (q (q (ReplayFast.packedGroup 6 0x71c74c81d5025209dc1388eb905ea39cc0c983a2825301cc01081c71d3207540cc805300a21f8c751820f1d02050402a8ec91c0e00d40948e7316ce0bd43c48eb904de00fc07184492bca3b72094c19900a601443f18e81028208e4749819502fe3ae47428b0b020604a43c2879111423b0211cc19900a601443f18e8112263c820e3c19900a23a040a082f705e639cc75c8195033e06240d18e931c0e3a1476c8b0b035252ec3c2852b038d066602980511d46083c740814100aa3b2464b8c9b09be131426484cb098e3b540cc8e73094a12847628ed907d24d6c74c82f105f20bcc98d8eb9106a067c703800d122615ca0ccc2f702db4d6c74c4161841e0c3411c412780964f02065c1ad095a069a01fc0cb206a00fc88d842108a605847f78181024e44520b0c0cb206a09ac7d0803f2236050c19b81611e4e04743bb878f084212f40cc91210abe141c0b689b3011a27fa229c0cb206a066c72281851fde02441358fa1007e446c21084bd033244840b08f27066e050c2af850702da5b5408e442182c23c9c0659035007e446c13586851f4106660b08f27007e446c065903504d6130a0b0c0cb206a44540c98e4502fe3fbc048819521ea065c19b803f223609ac7d0812700f61e143c888a121f9049e065903501ee09ac7d084bd098a442c1fb9637245a58f201fc03f223e032c81a816104d63e840cb8f2708a63e1a01fc0cb206a05841358fa1007e049c87a911501ee100c90989e1066e42fc18781991e4e064c0bf84a51c8a3fbc88280910682109466e87930f2a1e1c3b3812500c202c20ccd11508060662093c03f01960e1c81a403fa1d6108487a8455019640d419b90eb08a609ac7d081411ada064c0bf8e451fde024401f85090a5644849e484bd024e1e1498b8de501623abc2da886c807f032c81a81931c8a05fc7f78091066e05840b68795094a1d9c88284252d8e4454757803f19ad114e20191148843032c81a826b1f42273c0ca879c873f345445b4199819640d40b0826b1f0e3e82065d11512fa3fbc065819903163c9c3bf8e4501c265bc2298798819725f47f780cb1ede3aba065c77f1c8a25f47f7839f2236250c04780cb1f4259b408784572242442c22d8b3881971dfc722808f073e446c4be8fef0332062c793852901c235ac6b3849d2da658fc72691050eee189c210876d019658542a6925f315106661cf911b08061dfc72280e112fa3fbc4a18d6d223e15a4890966d0b6a3e8475781990efe391404780e11286258c98f80b092c7447c3bf8e45073e446c21289628eff52d44f8911f0efe25f47f781871e4e0e7c88d966d1f423abc06e89432d2d27c64f8897d93f60e7c88d911508060e7c88d897d02ce281425291050932447c5018eaf012a15a488a912114ce5cf47d093c913661e542af876723ee59ecae38e4494cf281488f856922420e7c88d897d094a44145018eaf012a250c25e84d709a63e848858103024e52ec1d383e90f0a14ac9dc4a05873e446c250897c940744541cf911b1ada280620185b492fb1474793439f873e28040d1897c94033c9c2b6911f03223fbcb378a011c8a03844a19692940306944be49fb81c203744fd8e4493972c54b264963894a44123fbc0ff2e350f0625e83c08faf0c3409f94a28f3b532c793477f8ad244820ccd6971e4d00fe01f8e4503263c9c0cc82f521e900fe01f8fef030605fc87a845585ea3c9a01fc77f276a115419b826b1f4205043ce8f2729a21ddc3c1803f21f91e7604891231f4205041978209011235b425284ab22364e0488f83f30b6a3abc4aa8ab70f2a14b40b6477f88aa441489183f104d63e840a0879d0efe447a3cec08901ee19ea3bfc209011235b461780db14051156115908705ee3c9c0ca82f321e90cde1358fa1020603fc4e58fee84d7445407b879d1e4e054c19b818126ee5b940c281831c8a3abc88f80db08aa0f9c20183fd07ee446c882910b029209aa22ad0f500a2303c17a90ea866f44543ce8f27066e05240a3911b21d6100c3bf43378f3a3c9c7f78101222a054c028833721d6385c891877f080611523bfc38721ea445407b879d1e4e054c028808b04520bec8434455a2360fcc793808907fa0fdc882910b023a1ddc3be87fd0fee23ccc8b8455097a20742d9832a88ab5ae409943378f3a3c9c7f78101222a0cbc500877f0fae11541f38403080a446c8919381066e207418284bd290d11567f78a010eee1ff488a8d6d08aa44144b194f9097a136426b910b2242033c22d8a038b6a3aba4b1c455220a054c028911501ee022c7f78a010efe1f5c197879d1e4e040488d83ef140a0c14a4384bd103a4e046288a03217d11560a98051222a03dc0458fef14021dfc3eb879d1e4e115488d8963026e0c14502c2f7066e421c115912292c711544b18a05033a5c8487a4a05a242446c2b3911e92c73fbc22a84bd2236054c028911501ee022c197879d1e4e04044b1881d270208ac17b908694070c2487e445582a6014488a80f701163fbc50087770f1e2814a7c84db09a213643ce8f271fde04040288d6d276a1274251911f0a421f3c1738455140602340f7848a940b135cb334a039fde4484284816c94031e74a688f2693ff5a9c757493b84fa08cc5d9479d9ad2042c0a98d6d1276446c0cb911f287e0c642b391212d9e442c0c98e452e7a) (q (ReplayFast.packedGroup 6 0x1c4b40852d00aa01440278fcd1fae15b47bd9959003201bc00e802100ea11dc23882590c9e54ec267929726b6060c0c0878710d6094a027c52d32b2013c051801900de01d40ea84c7099613146f5847708e2193c12c953b099e08d414f83cf08b211744b3897f13b50a7e4af899f0c3a1d7212cc9c9079e266a0eac055234613dc4774023853e006612c88e7004600641548545009e028c038806f00aa01cc03a81d5082a5a0c8bb8299061e22cc45b839f239e23bc19788df0d7e16e4a5442a980aa013c21d88cc8033008c12c917711ce0aa4cac8053009e01cc03a85df11be006447742a9855622cc15489570ae90aaecac807300ea0aac47785df098624f429e89388987013c051829903a900662dc80188557656402a807300ea255c906869b0dc2177c9a682ab13ea27b44d789bf0b5227e2155c07332b201d490685df0552195c37f8957076e09043708055009e014c15582b70986154c4b58a5912da25842d4c5b92351154e027805305560adca2b995911de16a41ae86430aa516a64a681d5061e10522a9c84911cd130e4d389a31356257c485863906be212220ac0511fa90966011825884d71394459425989ca075402780a311660a648bb41d580a64372082c055281a469c4db930b13b5008e477810500460964038806f00e601d4382874121e6656402a805303aa105413589e7130a14c48da91990b1e435a135c5450e0a1d040ea9959082a0004135855b0986268c4b985311641130e35d84c3130262b44dc44c39aae14c446244158a52239c46f8d571199075629f81d50abe12f4382874132b209ac279800113ce1e4c366852d0986277a135c55f00e201bc03980750e0a1d04879872d00a60144135832d0aa5075629c841503aa589a2a9c8e732b2014c0288553072a2e0445b455398ca16e446f41d580e201d438287410ab61414a0e85392a7601bc03990f332b2014c02781d505560e5c1c68c651796154c2dc88e68aa718d448d41d580e201d438287410ab61414a0e853900de01cc879995900420b740ea8553072a0e3c0bf801e8aa7014c0278cb718ca2d5449e425984b2008a272c053009e60021a7c23f03b1096639e99a304b1041608288f684d7015402886ab1b51058617081d2820b008c39d82590a76158a062c36f2a35008e46680c50046656402a88d511be253c467854d09c9008e2a480c5004665848d6402380460314135804f00aa01447e8841132b2014c279814309d226fc45289b90a5a15e41a789bd0d7613ec36681050a7e2994caf883310f243648cd85710f3a16ec0b086f084d7656402a826b0a5a27b4272c3cf233509ae02a804f069e6564cb091ad09ee27a429f85d913190316011826b018a23dc3c885a9009e015402885531fa211f4296877f069e20ac416880b1122503429f89930c464e34b78934909ca466a3c8c023018a23dc1358055009e1e444e0852d0f620d3c27993490a7e264a3c8c023018a23dc1358791253e01540278a650a5a14fc1a74791818a008c13587910f6201442ab8fd100e201d42508f871ea11e460278055004609ac06288f70a5a0d3a2d4d8d10a520962062c0230b5203144ea45a9804616a43d884f304d603144e889d70d7615449f589790a7e09622d4c05500a203145cb89b51fa21e4403880750a0a46b2135c055135e26c402880c5133614b4135854b132e1ec4b2f89ab09e61b2435d93ff108d09ae29694a71355031629b825880471cfc39d88cd0f2a0dcc037805500a60074011804f00e601d42a885413182551c97b826b069e03142f085f7125646e42d481c513091e76029858f21b11e56038806f00e601d4b4147939376253c4e64791898a466a3c3d7d90c9e6564027807305a24f12387c81b0e1d1dfe2a493848ecf1b6c41e434f869e46ca3aad8f515651a3654b8a990b7e2a4a331d3a70df2103c11b92668b0f532c7ad44ed8a5a354a261c61d0b6619fa22ad53f27aa3512229c5472719112631e9366852f188c32386f50a6215449cf888f110e202c40a91d924064d9c95b87230b320a5c34698088843086c4c495ca870f0dbc19bd41d2e6a0ff406194f72436010a17cc54b105622744a9850e85e308fcca3427781c2037472796111d6d09be30a86c50b0d09aeabd83c684c315049f2424d890a13b2105c37315e9071e3e784db285106f62ad813483331ba497481fd239e1954aaa824d07b62b0464e812f28d905b629f86628253043ca0f40a381463ae409481c71d65028e1058e930146064c0b640a384163a4c02a8ec900a63a8c0288e81004201cc26f8e07006a05b40bf81971d0a3b64585810301463b141f483a7084a0ee43f887ef0e861d940de80b529c23a62051c0511d02082c749816d02fe3a1470381291d66015476480531d46137c0cc84a51daa050c1c8803f04be028a0b6ce7305f605b211cce8d0239082e0b6820b1d8a0bec73984ab094a3b642b68ed48417014c751820b00720144740813f00aa3b2426f83e90472381c489826123aa1d5417d8425262e39cc76c962103163a1211cc2fb1ce6061c038806f00e601d411c92791d0a3b049008341117908e60288e8500aa3b241d383e91d0204fc0298ea3083e0ee43f8878311263b020e3c3871d2604a475980531d46014474083851d82031c01f419987d20fac76284a51da904a6197802100e6) (ReplayFast.packedGroup 6 0x34401293208007000c237939708860a2a18bc88f113a0c5c42d436bb17a15c2143c40d0c7a1864405881510a617d42179367050e5d821b3c22b03a90ab62df81d10b110986bb081f510bd09360e88a1e83eb1be420886a6838b152c00e40a181420d9c97b85410bfe55d41b540a582ce0d4a050c0a10852160c6bc92bb03ea18ec052994f0e4622744298aa303921854c4b40a58852160c0fa863b014235e41b3957b014a0934391889d10a609842148d790c761c8c44f875111324a6444d8841113a214c40583672af60714aac988316d90716abd81c50c32103c2958571313e144c0d980ad02ce62e2130cbd7183e16e4aac424d8a962a4a052d2bb170a160c0fa8429014a1b1c21183b304c107d605084290d0607d44548aa915621af42d986411b6e302a0fac6831541029605286ab06ce164c95040a58b061bf4363848525760eac17680a50ac625ea052c3672af6251437e86c7090a0eac17585030a02160c05081f5258e041405284a102fe475c1cc95b9055907d624286c70dfa551c97e84d306ce55ec4a283ab05da0bac2c186830142175c21492bb03ea11bc5c2824d094247f40c389511cb2451c84e916d230630a472a424d80521b1c2a0899083eb1bf4363848507560bac1b382ed1bce00c2050c3e101421bf436384850dca0eac17682eb06ce112cabd93b52a8e4bdc2a083970bfa322c8fe943f02ee09340188c91094a0ec2050c6fd0d8e0f8424286e507560bb41758367089655ec34192f70a8217dc0fa80a1010e1404098824c83eb0d9c97b85f707c21b9436384850dfa15041d582ed05d6112c0fa8ac902ee47f20fac24b03e9028637285e1287a16940ff8c9101424b1a1f0c3670d8e112c2a0836ba3fa4aec5cb86c706d610a4341816700a21ea41f08a43148e2924710990c87c30f8442d85d91132103c29597be87c32ac45508a8b152e15dc35e83e08bb32a6450997271525112e94086e704a6112a229c4530e76297c229873d14b61e1c2ec867f175e2ec45d1942d25061c7a33fc6e114aa510c2a28a5d14a2657c430871e8bb32974229873d0d9e188c27b942d0a621d7433f8891174e16e43a88a592f5615ba229c5d914ba114c3ca92f314b22eac27b87908bb317641b9983a8bb31e5425e853b0abe4e82229c7050f0e1e5422985d917762e943aec6bb09ee1d72229c5d90f2a114c3c945d997522ee43ca85d914b21b7c9064795a736294a3c9cbab0a5620923c8c977178511a63219781046a11a23c3ca5d0f0e5f2c52947878d7613dc528875d8a9a4faa3a4c73d2601179629685e48e3f14b435d8d731aae21bc5bc42bd8dc25b3215dc69b2dbd0a1632d8336842f18fc05d856f0ae20af415d84fd09f64b3a03ec21700f908f69188d410509013e027903a812f025c11f823d0e911a2629482a88ce31cf4ad1426586be08ec132454f8a9e4cb4a4b92da8c6b52d449d45ed8d7e1b2cc1745df87e646722eec157098516a632499068b230d6c38e4199829a51c200cc019033115d600c890682db00640b642478032091a066c01901990bbe00c82ee8427006410945538032385a29ec0191c4d148e00c8af889cb0064c21400580320012267c019181d090e00c824283df00640f744cb8032352205bc019016d132600c8b62898700644cc44938032554a247c01911fd122600c890088ef0064600445d8032332222cc019197d105600c8cb2873f006462043458032327217fc01919310b5600c84928557006429142a9803231ea14fc01918f109ae00c8c7684b3006463342538032318a0eac01925a5041600c8c528167006416a408b803227da03ac01910c901ce00c89f280e30064244406f803248d2018c0190061015600c808a80a7014c4348e1280a720fc7b8404f924e44d2011d1730ad645ba010d5812ca1007631d82fe803300844678023003207544fc801d0daa008403989d10d86245a011c021003a1c840274019803a0084390804f09ee00742a786d5003215bc0c188330bda192431d929910ba24cc27289cc8033008c27b801d0a9e008403880192d0201bc03a847700420074390801900aa15748e191a100a60962011c4f7003a153c010807100325a04390852d0a56014401189af0aba123c8e1805313d901461b9957b0e3d008601081d511ed00860108105003201bc03a8477003a02cc028883310624a648ec92db04a619342ee42539392268c296887c80a30074059870500aa014401084e909e624742b741d5803201bc03a825280430064037807508ee0754010801d0e4223dc2b181670a8a00740bd88bd04d60d741a2426b803a0dec13541d58e7e0752129c6c706e64b54a0584788043007439080212a72158a0eac019271e1b1c1b992d51c7d060e9038722820b00640378075274a11c200ec01d0f29014e02a80530ce2617a00ec01d0e7a008a051d0c9061a44a2039c9d108fa26f2027c01900de01d44988470803b006403780750f2a19ec00e88f7003201bc03a98cb08e10076cac805500a6014400e894f0dc21214b2f8d3f0a8a13cc02790e1234e15bc41a883310824a643a7940d00e6028c4d189ab0b22163c68940a38efe1a2434788df11de163c377407380e201bc03980751389013e382891c804333dc00c401d919e00740288fdb00aa469c26484c50ade20cc3a784bd32b2041200ec4bd0032))) (q (ReplayFast.packedGroup 6 0x12f43be813901fa5c6a02dc57b0af20fac02d41c1801250fc02a937701e6069a069c037006a32b462f815101e6015205acd8b075253342b58d98810308240428081022a33f41fe805d1aa200242be857b26ee04c4a1f8ce5004a03f465680b5006e35bc26489e11b3e34ec1f9804b01a61f8464280950e8504561fe805d1aa2002402c857d0af6054c641812901ee0824672941f287e009407e8cad006e02d46b784c913c2367c69d83f30096034c64280df012a47b205accad016a367c1158492816b32b4672859310a21de47af405d8afa15e46c683fd01f202d46b7811519fa054c64182591f0208246cf8d3b00ba36442c9884f0f5607a41848d8280bb0174b8b41159b1a02d46b7800903820f8c65681151b2217741138492822b04546c641c19b1a02d46b783fd00ba364408ac56d1b2a368c21e811480bb03e40ab85dd04b23e0410482271b3e34ec02e8d1a816b08b405a40ebac6e362a02ec0390af215dc0e084431622200a004c31f1a7600240aa805d042208346cf8d5104b2363205ac3fd01f2010202ec00900ba08a4182857d0af20c7c69d81e90f561e5c0758cad016a361c6c683fd1906010467e80f332e2317a02ec3050afa15e418f8d3b03d21eb43d080b51b0e00240aa805d1b2215dc68d8b3504aa07b41f98d8d1b3e09641188d511c4a097462f41ed860a15f42bc831f1a7607a43d687a10aee346c59a800901d61ed441787b3195a00dc05a8d8702aa012c02c875701b213246cf85cd057e0efa075c0b51b0e002418e83191896120a05ac0091b06055418f8d3b00ba3644182857d0af615e42bb83ef016a32b40858595042208346cf8d51077a1fe43f887b30ffa07b414c8c85054e0fec6c583d5097a04ca05ac05d1b220fbc6c1831f1a760c1402c857d0af2125c3fc87fb0f661e040f481ed041a0a2414c8d51190a03ac9eb828a80130c7c69d805d1b220c142be85791ade083c0f487ad0fe600242c18d86801335bc18f8d3b041e0c142be857903d21eb41178cad05ee346c02e8d910f6a20bc2c98d9f0ef24c5c02c95612bca0954017955f083e030c08e8c5f001202d2117c05d1b2235bc182857d0af20c7c69d820f03d21ed441785931b3e1eb498b85951b0e10042558d950ada33f40bf819319ca317c2ec822f045635447d58d1a8bb3320c6c645d7845e07522cac3050afa15e418f8d3b03d21eb43f9805d1b22160e2bd857717a50c7e923831e864315b467e431f80ba364418d8d6f0aee15ec18f83211896160c2418d8707de0ef43fc88170b26367c3f9879902a2016468d82150bae33f42ca80d90369175e02c81970326365462f8c2f01b216564fe8d8c8b070c6c2c145938af215dc376821d07e6173a2c1ccad0b2635ba24bc57b0aee0ef2247c2210115110e26c8d8b009a01640e083ed2d81108e0728d8d1aa201a611084c280bb01746568305189615f42bc806919fa108c251849d092e168c6ca8d6f0b060bdc68d848f03d2110c69d98871b3d123e3d687792cde3394b3685691b31108e0348cfd00ba32b4182857d0af215dc6c38423063634ec24781e90f5a1de43f9971b11e603f422b8d8a884701746568d6f08461a6c35183250b27491c249c2f71a35108e6c384930b060c14625857d0af2108c0ab857b0aee1eb43f988f3077a362c1f884d92312367a2c1c20f042a34ec9238d1a8927044c2689750891f08341dfcd510726368a034c05d195a312c1df8d9f091e1fec0338d870946125c034448f877e367c02e8cad18961e042478ce51a0613442498d87094601a603485a31a360bdc6b74493821e115c6c58d03097a15ec2bc806707d2594a1dfc3bf00ba32b42218d8700ce1fc43fd8781091e1ff467281c11a05123e02c94d088870c14625857d0af2128c24b85a31ade0874211c1e91a760c7c19083aa877f0174656805918961eb43da87790fe620140338d870946125c2d18d6f05ee346c0348d9f0382340c145d4d119c907062bd8579097a13646c583ed07a901a61ff848f2bca5584115802f0382124c3cf955e80cf15ec2bb83bd11e60f9c6c584d929f101761828c4b0afa15ec2bc857700ba01a467e81971b2a019c0c984a51a76317c6c381e9084a1eb43f983be80bb01746b78c4b041e019c69d4069860a0164625857d0af615e42bb84a51b0e019c69d81e90f5a1eac3f98797077a01940da4067863e0c842ca405d9896243202ccc4b00b233f40a2814d029604fc6568d911ade3314486805919fa04fc6628145195a042c0a68d9100d215ec2bc857707c656ec25e84a51b165acc6c3405980b201746b78147028232b4a1f8cc480bb0e546d1405980c2019c2be8579060a01646c881490286053c6568cc51ade05fc18c831b063a339469d81e90f5a4c5c62581970326365462f80912cf6120c6c340598516331409e8cad00c2017402c857d0af6065c0bf81931b2a339462f810301221d0c3b0967b094a361a1f0c17f19c90a2e182805d00b2019c2be857b0af20a2c64283e101fa043c0858ce5195a02540a387451ade1eb418d81e91a750f86182806900ce04ec625857d0af615e4ac88457247e12f46c583d510061ecc0f483e0851701a4033813b189615ec2bc80e90c52564422b923f097a362c1ea88030f660a2c1f0cd3b06360c7c6b78595028e32b2145c57d0af2079c0f48289060a) (q (ReplayFast.packedGroup 6 0x236402590c880d314948ad9397241a158a01bd04b006e01a48b0915b073a65247fb9149011e053475c8095111643d411680f9008233bc144829901164322034d66d00d261bcbef4069acda3fdc8258eb9012a61bc79d814500d2452444590f50426456a034d66d1fee3ae40ab80692291023ea5a866a81170c6c7da4069812a412c894814b19de222c14c90f522b601a4864407da25208540454037a096039c25e84d709c24544069807d011e00dc728408b8116426201bd16107d60134825814d1b4e456c2b69165015e000c01b8eb9083e10f4b63914d01971d943f78066815f412c8b0915b22523cec0a6803f015e08646af8f6f0efa53447fb4037a2523cec01b91611a6e45a4be9821d28e1023e03e912901a63cec01b84d722c213848a883eb009a412c0a684bd01ce456c2b69165088a063c7fb8101092a43d469b97d3103901f6047815501a63cec26b916109c245441f5804d2096039c8ad856d01e645942448445031e45a47fb810100fa00fc10d989a80fb0554079848922d23cec410807d2131023e7288da709c6456c065815501a63cec01b84d722c213848a883eb2096053407393d31ede452418d8eb92192023cb35888b0ee243d4093825922d1034e26b91612096039c6d3811501a6138c25680ea8257068407541158076453425580eb8ada4592073c0e101ba3944a5a8eb881a7054489484d722c213848a883eb009a412c0a6849522b643d412c92cf043a45a2035c06b016b53348ad40af9d72412c894808f015a00fc0a580e5036a33bc3cc8293262e432405782552b661f5204cc1b704b100e609d8141027a01548948f3b045200e2046c09901ce0344a71808d069611ba046c0e73055022e894820f043a4324c439168811358dc8a840859b4e036c8ad85b51d7100e684c8223219208c48b4808900ea00fc01c8209010a05fc0c98ff71ca21f540718db30eca1e8c7d7914d095e022c7dd84a51c764582045cda70216126c2d1813080d70fac1f7915107524532025c04b072200fc3ea88972291019e1d383e90771016e98b885080b3068c5c4402f844e022a004c009198a02d465680ff005e364402d807b0f0a002466280b512ca32b2017c059190a00bc6c38d8d07fa312c2da40598af615f40048cc5016a32b407f8067009203ac62f808f0e8a1e143b78743011a362c6c6805900d621ccb14961507960c1414488eb03be34ecaa88d1b01a608546a882131add01ae0048cc5016a32b407f8067009203ac62f808f01b601aa046c0eb18be002466280b5195a03fc033802f1b0e01242be857b07525a3425e808d190a023c984408d822a00bc6c383a901d6317c6c696731b325a3425e849d1b2a03b4b8e841f011904560758c5f1b1a00bc6c38c4b01b2038407180db2e3a33f46a88c85086a48f4b1c846c811b02d46568009198a21cc3c28569262e33f4b51808c81d700bc6c38dbb1b1902d60178d87094a36440178d870956365419080b518be0f8402d806700123314024857d0af6040c0489782816b00bc6c384ab1b2a15b40c98cfc80cf00bc6c38037006a32b462f819319fa12946c884ab00cd0236b728ce480d715f42bd842680b700bc6c38009198a12f426280ea805f00bc6c885770af6016c5e9405dac9a545405a402f805e32b46c684030012331402e8d6f02c63e1a02ec02f195a016c0048cc50af615dc1de88f3299658fc1f88d8b060a0c3425e8d9f246634ea017c05b0af615dc0178d9f07e20ef2017c05b0af615dc1de806b07d236346c5802f190a03b440f8da2805f057412c8d51080e0024662802f08ee31446b783d71a7500be2be857901e6317c0178d3b05261ac40f3402f81e6317c0048cc500b2167cb568117005e12f4b578ce1060a0a242d6812a80b71fe43f887f30f661db43cc805b19fa01741f3806b00ca0fbc1f883e91b2236346cf8d8b011a3544cb78cad022a03b40798c8518be585414482931a765ab40178ce0822b0024662857d0af2057423b8c511ade655469d408d80ba0fc46cf8d8d07de36443fd87810012331402c825902ba5374656405d80b633f43f887830012331402e8d91022a32b40ae813901ca108c0468d511b1a34ec67282130fae35ba09cc05b19fa1fcc3cc800917f6331208ac7fb0f020024662805929b9034e10c821b1ade5c546cf405d80b633f43fd87810012331402e87f7195902d62628436811b03840c38c5e80bb00ec3f887fb00b633f402e8ce500b633f40c580678ada365202ec7830012331402480590afa15ec0d48103097a131409287431b160c1404680950122321462f80e701a2360c4498d3b054648cc6a88d9f01ca086c036405b8ff61e040048cc500b65b4c656405b8fe200ec0048cc5009215f42bd819302fe317c672809102061d0a004c00900b650fc656405b801201740948ce50202016c6c380590af2521c25e80670ffe10dc6c584d91b2254042c1406780ba016c6c387f30b06019c6c8408188063d8a02eccfd001250fc656805b1b0e15e402e8d9107de15ac24b8d990fe21fec3fe87812cde5c6c67280fd25623f1c25e832b1b150176004943f195a016c6c380590aee4c84a1484d901fa08e46c5405b9b1a0024625805b1b22128c0e3405b87fa01746a8800900b2045467e808101a650fc65681c102aa35bc05a821901ca01341f5805b249e) (ReplayFast.packedGroup 6 0x40c8ad8037080a0fdc8b49151098a017447985b309fd00de0068fbb0286015c75c8067229a0fbc01d8789005e456c07b81590092015401b8209249d00de0178085006d019e8ad8da707fa16d202bc02f00ae036c01b4057812a00347dd81430f121dcc3c28103005e456c07b8159009258d4144805721ea09648b496432132089c02a83fd07ee45348a8803b074e01746e187450b1a43240dd820080af00347dd81430ee600bc8ad80f702b25bec86489fd22d20fcc10d8955006d00f6017817f001a3eec7fb810300ae00f48a684bd005e019c8a8806903263944048916522c200347dd807b0f0a456c98b83f700d70214b3d4069832e00ba033cff7001a015c01e914d074e3eec0819161097a00bc0cb819322ca3944212807b2bea0bf202bc03d229a00bc250850122ca015c269915102fe064c7fb8e510122109404280cb2cf5015e017803f22ce12848b2803d229a12f4017800d1f76064c72884250122040c2849658807b129401e8e5122c212f4017915b007e0ff4017800d1f76050c6d3810300f61e1498b81970b6a459475c8de5247500fe0bf8ff6807b064c017c02f007e45840ae84a5229a456c01e83f107d245a44969150807b00fc8b0815d007a412c8ad80f30806015410484a5229a00ec01780e7001a3eec09f804900da1fec02b841f00ce0ee48a883a52ce5015e01f916122b6100cae3803c8097012c8a8403f807a04ac825403d801a3eec825813f1ca2038403484a1095645848a683ef22b601ac7fb810300fa015c01e89cb22a100f601f96ff007a086c10691690b3e432201ec00d007a3eea02bc07d00d212848ad9161095645341f7904b1ca203840068fbb027e012407c8057098a45441fb95b707ba13942389169074a44a420f821d1de5015e728806b1fee015c825407d9ca201ac7fb904b001a3eec070813f078101ae0c58069a0964594034856d22c101a6252914d22ca456c7288425035a412c070800d1f7604fc7b791091d71015e070800d09e23eea017c02f2095012e182800d1f7612948a683f122d248ccb8a80a2805b039c825400d80d200b4825804b22c200342b591668097456c016904b00d6012c02b406b805a412c0069167028a3cec250806a80af01f426c9151009a134426d84bd00ae00b4825800d22ce369c2b491650942127424f8f3b229a36fc1d580cf0ffe1ff43a68209039e536c84c407d89b24544016904b001a459c1f4914d093a01ae2b4916480af015c034c02d209600348b3856b22b602048b04057805a412c006916700ae15ac8b04057801a459c6d384d922a2116c8ad8a011d71012e6d380e501c2037487a8e511d720234b088439088e0a82017d1670ad215ac8b284a122c100b68ad802d22c200348b3804b032e003407b802f005a047c33d916122ce012e2b39164806f064c728402fa90e340c00691672d12623c5cb402da2b6100c6418037021600b4017839a805b369c01684db006e04441fc914d22b6100c64184d922a208c4114822322d2426486493830b0a163c54f4037806e507a017c22d005e494a01bc0371e76456c2018c83067244a417b9099044e0e6a01bc02d09b2454425e800d22ce05fc0cb9689311e4ae42529165120a39dcb2b914c805b054c0998d031fee00348b3802502163cec01b96a71ca200b475c804b2d3a116c33c404b9ca23ae406d802b0ee21dbc02593172252587c1c88255295a1f5201bc113001a00dc8b3404b8ef603f40a3811c806f340ca149689033614845cb400d8096003426b9647122200ac088899d0ac90036034803702a613746d3800d00ae394406d80e31d72456c87a93750232000c2928dfd0ac5015e01b804b225201a4006819b03263fdc79d810100ae43d42cd82f72131015e79d805700ca306475c8b492d4d00368b08037001a39440c980691fee3cec080804b2252053c0359151009a0fac3ad8219042a43d42cd909880d701a47fb8101006e03bc0259129029e054ca5a806b09be1d6c104821d13a645a2006c03702a600348a896cf005a02d2006c04b225245840a783eb006a013403e924f0efa01a47fb803702a6534479d973d032e12f4006407d809601f2006d16522c20fac02680ad006a44a40a78983001a51c43b2915b229a5f4cb0f80f70132075411587d480d3012c894803702a6340c094966d02fe1384182916118b23cec8a8804d07d6060472896e5030a3ae48b280db22b603dc03483d1001a5f4c9298367229901a6104821d00aa10148b4404b806e054c6d380692192012c8a4406989c61a6c18d822311b2364cc9b802b2d61012e0348eb900963fdc04a8037011e137c0a98299015e03243b8808b060a2444a1f993722c23cec8b4814907e633e2045c0691d72012c7fb8095053200dc04780c90ee21ebc057808b1ca2064c79d80d322d223443bb8f5f03d645847bb9150811f037c04740d38aa6456a057c037041a023e1c890f481170a642cc961504aa1dc43d7895b2b3a4262025c0691d7200dc68181292cda05fc0c084e10636458479d9151219205241f58e5101b6300c1c88339009600fc318825503b501a601b80692b220094b534069806e135c270916122a20e441f58069032e066c79d8c030292022a034c0372dca03a49b88da709c61a6c0a984dd00d1022e01f8e5101c600dc07480d52d4e24ec0138025295a))))) (q (q (q (ReplayFast.packedGroup 6 0x29a2073d17122e615a482740db8a06140403940238046413a069c7410019034611d81d8819f22442a38c10819b16bc35e932c81970de417186d70e290326a7f84b3128a169205cc3bb24fe1faa05ad73d28d6069a057c7db142502ae86790fb05263afa051c365009102660248365011f018455f8611011a28846e68a38811b2cdc59d4039818600e2045c6bf0585022635e91f481031c0c124407d8826553a03dc3eb0bbd01d6327867080cf0ba4015810f19cd01261cd8003073900fe37d81e4807314fc121402582ee00c200ac07500cd000e1cb8049004a5a2403d86ff0dc6005423981b707220f942cb85eb0716515cbec94650bee00e408c86050c0e5cc4001803f0326065c0bf80ab27ca0d141e180b30e9500fe1c880490dfe0094371807b07ca06dc1cb9689002a5b3c26e859707165f64a3281190c0a181c01f8185033602ac1a283b10a7e0f0c23780b32712007a00ac02500920e441cb8717002900fe03d839700920094b4486e3036e1bfc07a8391007e12d46ba84730e2e015203dc39707220e2c012804928ae5f64a3285f70072181c37181b725e60aec01e82211a825f7411e8de310aa066cbdc848b08de46da01cd54700721c6203ac36106ba2b4a034c36115a9019e56c835b16d101261c88049004a0aec38b80f5036e015401f806702fe06146ba40678722009401f8397276a012438b80f5036e01541c5805d06460aec0018067248e1d2c03488d72462215403a853708b101d64718b97091626840cb91c680d31b9c03483270aca03345cb914105e642ca033c397276a0e441c58049004a1c5c02e80670005018e44180a0804b0e5c9da83970716000c012839100c6292c1b08a0924024b841b4817f030a122c03a406d8c2228e41bd8a2080c70e5c1c58003004a292c1ae8a3880bb56bcb738e14809301b403d83970716000c02e8049004a0e4415b82c905ae0204a1f807d12b214a40d782710186018c98785311cb1020616b82c900f60e5c1c5800300ba01241c882b700fa021404099150a6214b41ae8a4f252e3132040c15301660e5c1c58003072244b417a82f31e82427cb9e92470a0200fc01e917707fa638a03ec07d13860204042ca6106ba2aea040c07d322a0d7413d8617111e214cbb08a5080fb44b48c0819705ea3d0203dc153071601241c8806d05920b4c16b80b301ea054c0948d0327c2060403d818502fe01f40bf81bf01721f6400f407d84020f642809247096600cc2eb85a480f706140bf803d064a1ad46ba40759eb20bd489f406d872e0e2c001805d0e9601260a9838b01ea0e44ad780492fce5b9cb4582e51a064f8419282211f025f742e9820080c73d04031912c80d72f241ad8b2280d3121428083d91cad00be6c29184804b01a4012830507160e441cb817f287e00bcad792c7193e0192017c397276a0e5c1c5800300ce0c141cb838b00060e44012943f00ca01ac110819302fe065c0ac80611c465544017918080d70b5c3a54069804a0e2c1cb92f3032e05fcb94947900d100bebb9802f2c4e122a034c305004a50fc1c58391072e000c032920f00cf0b243a540658cba1ae2031c2f7213d0126094804880bb0e5c9da4037970a496a012c02507220e5c01b912c804b0c141c580f507220e5c01b805d00c600340328129283e009408880d106a243147f98eb306820a645114065872e0e441c5803700ba018c6da8fa880c30c140304063860a327c90795af25e601862e1861080bb0e2c1cb800d059200dc030830507220e5c17d908f00ba5c14862802b061e507c7d4403780c20bd401b406180c601841c8839706123cc2031c063072e3c72031c30500ba0e5c1c5800307223cc41798f1480c30e5c7a0405daaa20b24ad940579b56015c78c830d1dd5015e18583091dc5012e3518c1480930d44176941e807f1a8435786b50d5212142ea8326807b1a6c30540398d361a8cbee8324806f0e2c1cb800c805f030c13e8d232f5e0ff4059402d8a5a355a006c03d005a000e01e80d9001a3ae49d58002801b00e48b0800d1f7600dc2629151097a00f40328063005e3cec09e80df22b643d41fb8e192dfe01d4adb865b0b1a53748b497d30ba1000ea5a803d005e369c72881af01c6456c00190f4807b456c0068fbb005e3cec07f813d007a5a54825403d807a45441fb803922c200347dd802f1e7604f40248da701ee3864238862b083e00dc25e84f52c6e0f74b7f922d229a0e9432689e51de60edc02a815f2252086410e925321ea45a41349560807b00e48b0800d1f76131401b4039a2b600e425e80368073100ca7c800d1f7600bc79d80ff027a412c0739694806f00bc79d800d2c7e3eea017c02f007e00347dd8103006e00f401c914c807b00f40068fbb094a4584b268088807300bc0c98e51012200d40cb9165006e00347dd810322b603dc01e81590092109402b876500ba45842018055010a00e41048925024a012c3ac405da2b600bc0c98e51032e459421280f7007a05640068fbb0092050cb2683ef22a20fdc02a808513c9015e212915b007a00347dd967b2d8e01840718eb9024a43d402b91612c9a27ac8a84057a2b600bc0068fbb0806084c24780a2806f456c0178785262e00dc8b08403094a12848a6916503263944048806a806f1e140068fbb0286015c75c8067229a0fbc3c688230fe6) (q (ReplayFast.packedGroup 6 0x1d2a028d00120d23d440a28051034a396c0708f9080a340048348f51035646ec1c6871b0a39011e6ed810b287e5cf422b988f090a128425384a505ce46cc01f848b089e02f40f74045828a2c54b14403f80c60dccc60854100761afc02895472ae600fc035854b0a0e04c43658721017214ac207804501422efc571861f03a234ac51192f70bee011c2b190ae817302845ce4051aa8e55cc01f806b00761b1cabd854100a20d6c3ba8a0d0a56103c50c863b2a6e0d046ae40518172551cab982e1143200ec2a0957b0d8e55cc035803f024e2f7c028848506060eec5e641278a56225205cc0090a821b1c035803b007e1b2c37b863b10ee227444d8899265e21048f886bf05c24c6c23d80b930fe1dd205cc23b31020d22035d573007e00ecaa3812b2af64bdc2a085f70c261afc0358bb715c204ec5da406b827a01ac50a80b915e501ae31d86f700d608ec1ad8bd70012049c5fb413d8d962c1c610835b03a21f045a6804708de424a095d5470a7604f40a192f70416184c0b38a1905c200ec35f823b06b62a840e887cb023604aa0a1c53b2a8e0b8401d803f0d961b1c24385f3041615140b3885b113a226c44c932f108247c4c3f941b142904f6aa3813114b602842a285f2814300ec01f86cb0c76216c44e932f10a604f450a957b17362facaac82b90142288a09ec03f007616fc66695592af62b72098c063007e1c8401d86c702620c4caa383731c024b5452b972716c904c6031803b007e1b1c390954706e6380496a8a430262291a09dc5bf03a218ec2c44139a83e4f441d141318c761afc1564127881a47741dd40458d261a54022403f807610a409396a90262551c1b9813b25ee17f42a0803f142a0d6c32d841f08de04e48aa81670a565a7c611403f824e04c401d84292d52551c1b9813b25ee17fc2fb85410d8e04f401f848515ee18f43f587b9082e218c56883b30fda21049f2987f2b5a14043668adb163a07f420a403fad52551c09e8131007616fc2bb812708520dcc09d85410d8e196c20f8b030d9e13dc29988ab007e24dc586888108f60ecc2f98af50a6a1d4425c8545134a599cc38818728c2320209ec131007610a4b54954706e604ec2a0806b847616fc170835b199a01ac194884502ce046c3de81af015a099a09dcae7178a1afc2df81d10b1218f45d6413984760b841ad806b06922ffc3ef840d0c7a04e2098d1eb2d522ad2095c6c7090e2bd425c816707660d24c07858a824f0dccabd96a914e501ae1708ccd04760d6cc08403ba76a1cec093803b187615dc2148bc92a8e2c8c11d86fb0e7e2ac4603863d025610743ef820b00d6059ca0b412ba76a049c39d83732af62fba093c1272a8e286a093c373024e00ec9da873b0aca17ca093c063024e096c9da873f1562642cc80889d113247c40958a7f10a600ec29d8063276a1cfc558861b0e764cec2d795570b62296432a98650dca558c0fc886707b60aac5cf826b173104ae12d8ab13216640444e88530253186c5198d5514fd049e09380633216297447688e9154628cc92e85a8824f63049da873f1562049c2d794f30391049e30d8129024e2a8a094d55926762f3a093c8630fda517a050c5af0b620a0a01dca99024e4ed42a5873f156218ec01d873b294a0284aa383730a824bdc36398c10bfe184c098812917c22e7c5e7823b025615dc1bc837b25b607d45b88b3f17d2217c97441318c76103c29582f91016214c2178beb026204e412b97e3178104e61ad8009306d04c6429863b0eea5f8c31d85e70cc20a34c4b823515ca42dc566837925d22b5a093c0a1276a1cfc39d8bc92a8e0dccc608b23047630ac5f7852b1562551c591861b08de301cca7863d100e02ec12f854122a900ee9da873b01421cfc558803b1856551c1b998c117de103c5e48b2300d6555c00487df306e18f4603403b81424ed439f8ab10e7600ec0939547276a1cfc558854b320204a41b9812baaf62f844c3898b0ed104a6c608aee80774ed439f8ab10c761864094854b06da03f420789710a56197c416880d00760fc49ef82f9085e143c2b7948f10a602b434980e1029a2fac69282b7043608d412b947123fe248a094d3b50e7e2ac439d8127824e551c584994f30166402093c0a1177104966ab8b2c823b0d8400641198a5a631a007c00f052d045631391de8227037c83f40eda6ea03b42c080d48223317475082911d55043652385bf148503fe30b84110c7a15245bc97613156119422f856f0ae2086c06f83ed033103f6207852b2f460be207ac6e929320c9a079d4651c2103be0ff925124e903a6cbd908b05f6449a040c081048a06041a940e782f60e7a040c2452fde03a4073808101d71d0402440e9848a09f4b8f92a081cf08ccbe49412811f0574039840705b2130c25080db011e306c07385650abe5f64b1381891c220122073c2d902ba130c04784a100061832047c2d902ba130c16d8cd105a201cc06d873d0cda15943328393071a5cf424c84a7094260cc1ff84f305ae000c75e80e701d22e5c0758121011e56bc64f8b8101de061c29185b681df0ffc2e089511cb22dca075c30500ba0c8ca6488570e963fd48238fb71c6257fa074c0e72d0a4e8c9d2810d0136102c30782ff2b5e4e2404781fb01d22f44a878c470502191455d8aa7058e25fa074c95114ca29bc5358a6312ee) (ReplayFast.packedGroup 6 0x183c12892b524ca090c0c785291c060e4c29f95c50479090e1b295af02e600c41218e03072a2e54619816d30c611e2121c17306ca56bc121817f282a14f2121c39917022dd4627968102d908f611c846b1432283450d8b21142d08e627b803b1c5508c6118872d02021b8c36f86e10d560d949df94310092509c08184f71c0645f47eb830f21bd08c695a86df0d560d94a2c93bf029e040c0ac8143097e0652115c16d16e108763138662841308249de83568203087437186df0dc21aaca2c81010456282457f8afb15fa1aec30b85b9045e2b149df835911461c2a117c617121108ae080822b045b00ec558422b8dbe1b84544821d0d76040437186e10d5608ac1168b2b16f60d9431f82b90b720d44942817b0a5a2dda116c10104561b8454586e1097e28a2115c6ab2ff9040635594590dc2284439e8101043b1b840cc421982f212340e5c2ab0396147a10ad2990e9e1792108c4f714c9083ea7c8003138d0836c9992c706a60d44303825105da0b94564420b8aca623a104c24b280d07fe1ed8e5682c7101c0b1805480b70cf41d0403f807e016a0fdc03f181107e601f936481a700fc0694015807e005204cc03f013107d601f875483db00fc62441eb807e3132046c03f011907a601f855883cf00fcc8a41e5807e2d020f1c03f1825077e01f98f483b700fc2d541d9807e240a0eac03f0b4d073e01f874a838f00fc68b41c1807e122a0dfc03f121d06ee01f8c46836f00fcc2d41b5807e4d7a0d7c03f185906a601f88f4833f00fc478419d807e1d020cdc03f16b9066601f8a8e832f00fc5404195807e28d20c9c03f1495061e01f8bc682df00fc54d416b807e2cc20afc03f14bd056601f8aac82ab00fc5b0414f807e2aca0a4c03f1695051e01f8a70828b00fc5674143807e28720a0c03f154904fe01f8b58810b00fc042413d807e1d2c494413b87e63252098cbcb0a3224a2074c0e908a104ae1b08a1e825300fc71a411b917e4a8a089c52d308e223c42988150c2e152492a91d10d2624ba088ce6b054a3b6a065c03f15362a7452a80cb1481042e01f8aba820f089ca6d40ff83c6296207ed17d230a15ac82c40f7b0c603dc61840df8c8a08fc144833f0dea291c71488e111ca0b8c0f186db0d860d74a2d831512ba0a6c3ef87dd028208643df884d28760a749a98767020e037c26383ed2f6d03ae30c80fc81af11f436785790d321332064d8652ac607e4648405b953617ec55d401b80761aec30b805b153a006c384888d10822934055d5ad154d006e2948a4d00761aec30b80ab14e60aa45418a6116d609b431e835d2db6115400d8021111a13cc51b85af04ea1f3432a830102360322055c529149a23f405582a914c20184b6d94331c02031e2318aa6815702ac51b8529149a00ec154943314c238045fc8aa6815714a45268617114e0aa4530405b80b602ac01d8a410626295431d87050916031c1b482c50bda284a063c03b0d76196c0639569111a21043469882818f0d84a198a12815718ec70e803b0d76185c382865b0d1214c46ef93a50a8a02ac0638c0b06b20cbc07540ab8cb616fc086831314ad016e01d86bb0c2e1c2444391d900b638cc2a8981e80b7221c8ec89e3303e15144468841111e214c31d86bb0c2e0d9426582c514824b1cc18817702e62a54c4185af04e62e5a01dc03b156e185c361805b157202ac384888723b2035c52e80ff15324b8cbf4990881ff035c52e803b156e1b0c30b80ab0e12221c945805b1572152c288874702ce5f9c70e40d780b62ae401d8ab70d86185c0558709110e4764ad08a49111e214c3348a8d0c761a2c51980191556642c96d40ab80b600ec55b865b0a5a14c40888a9914de2974243941102ce0d74055836f01a5016e01d8ab70cb6042c52e805b0a5a14c454c8a6f090e50440b383870155016e0858a5d0cb600ec55b86c30c2e23a44768709111e221c448880b102a214c945875102561b8453f9761267603fc10d8a990ab61234a2197f32ff228cc06b812914de11bc50d98292de2480c646836f0aee15e400483f10226016c2e7412b80762adc36188e911da2a3453f81278c2e1c244488751111e214c2a69761267663242b8821b07e613e4c3c410b80762adc36186170222042c38441118a5214b41548a98821700ec55b88e911da223c4438891102a214c945875114fe042c0bd8a990a5a03fa085c36524024b1c0948a1a820700ec55b410186c20d9400640d9832a067425a40d181860dbc0d681af0006048401c40c7ab2a2d0205ec2e10d7e4c6a05cc453144502c645687d10c1102ae5588a1b0c2e0342010c617004102861e2803081230444055406b878a113a031d3cf154101462dd9068808f45cc028806320d2067c72d80e1034640045ca804723763f441c4842d2269018e028906922e640046eb9157068200fc0318e5b01c202443e28fd1287e011c18297e7235a297c0a692410f2e1e643c787e5262e05bc1bf838104c65884058840f273234aa031d00120d2455c8b9834100a206845ca80471fa2040c09f8063226a10b418585bb0f160a24b084063a0d201445ca80471fa246ec80091730726444440980c7060a436411196b480a340048b9805122ae0d047a881a7020200fc031878f02d60254a5a8ece80c741a47a881a722ae1e5ccb780d90e3616ec4148bdd04e2))) (q (ReplayFast.packedGroup 6 0x2df4118ca630a7e0344507972514f108660cb823903965f6453e861714fe1aec06f888f10a6086411e92b314f508660e58a7f04725f6453e85af0b7208c20e5c239032e2a0c3618249144e086453a85652b3629dc24385372fe6072a10cc249144e086411e8a7a849329440cb8a8306ba0b840e980930a8a2e1431193a514c508f611c8a511196065cbf28a0f0fb6118c53c4219950629440cb835d0d8608e436986410f82289c10c92db2b2a226430b86250c46085453e8a0f14c615fc53b42198a8a2e14c478537043108e65288197147a08e45ad8a82847328f45288197043a289c1bb9723327218943118a7d141e298c39e8b12846353cc53d422badd229fc507869f14f1087632b8076841f28c4c0c8a5a8413194c03b4205830e2b92100c52d25321d3cc5d877e83ff41b47ea8b4f1c0a5a5c7aa41d583760c4c00a413b827607520f7c0cf28f5072635e85b30a9d061e456889906ba1a44975834682a7196c0ce413b86c20d6c0c340fbb18653ca03ec0a32d9901de02d873d00c7016c37f822d00c6544c2a2807706ca15d4ad7855f090a08340bb817300622b245608c91277e032403e86a30b5e03ec00081ff2ef6113207dca47029e2a5c536988332be21e203bc063045a01dc523814f14b61b4417180fb2b0a38ac550861d08a904664ec8a1881f708b40a786bb14b629f4a8985450b1a157c54b84bd0a5a104407d8a6d285a4d24caf8623111e221c2f884fb09fa2044419880b25161a4c23f85712406144cc14924102d21e5c67787fd07aa118207dca7d029e14b44728aa10aee1874a06888f12de28c4a198463143101de031822d00ee1aec06f888f111a214c42080fb02322de42d797ad079235cc3464119947a56b453c40fb90a6561407d410d915629e207dc22d01f628f40868b7881f708b46a295ad04722a1a06fc617273e55a4c2383590a5a073c0f583372a7e293a03bc22d032e064c06c807710fd0366ad6814081ab051c0a1853f01a101de42987eb0281018e06a86e12b0a1ce42a28063005b08b40168a47029e29f454b8aa914b630fc16f86bb01be0d7451880fb143201a648a82c906de18d2016c02d14b2236c46e8159152a29ec522835d0c2e14b431e807711121c3cc42879a805b16e4034802d00ef01dcc41402d948200b451e407790fe21e4429874f16f25b6c52840698b7218e42bc815f0326065c0b7841106621afcc4195a727b621fc0ca81dd306e4bbc0a140638a8a08b4031814f0326056419886bf2b4e4f6c0ca81dd04964b7415a93ad00ed018e1b2822d00c603641b481c9023201a451e8a0f1b8a29e2034c6391aae2de4010852d10c61244034411994f6285c31e836100f1036630b86bb0dea0704c23888f111a221c448885310824a2c3a8857103664ab454a8a7b14d61dfc349828680c71bd41168a7d152e2aa46db852d0822018c536942d0c46223c4439781251608d4a17406386d2018c50c40d78e9e1f6c50c40d581aa028c39c85750abd035611680d90d761bd41ef80d5022e291c53e8a9715522a2c52d82e301ad045e08b8a89150a00b453a4117822e28f453d8a770a5a0ac208bc4f70c2e1aec4ca88391529036606c822c80b74bcc39b87330d921b84051855f00b608b406a80d9829e06640cb88c10281035605b8a89151629d451f86431aae16e41178531004228a45328543039d02de27b806514a229f451e861708a9019627b86bb00ca2aa4ab28a9e80cb20e44bb8aa080b71ccc370805b041e0acc97981172852599cb5a87490742081406a8065011e291451e8a3f079e3f34a658f4c80b71cdc399869b0dc2028c2af80b7300614dc0e78bbd0c424fe400683fd0312048c94b807317fa016a05bc73301461aa434d80d90372003405b81ce820b04141d04101a7a662c49e840e9affe001a03dc13b00f646ba003c2e528b21d7c1b297e725964734ad7817301d2001c1c98b75183a2d4444296cf04424f9c10040e985ca0822003c97504a25f9c0b983652b5e00c430792cb239a5fa437f8007030a0e6419d80e909c61374b6784a9076103a6ad782e50146339c225849f0201001e3af97e702e60d94ad792cb239a25d417297e9060a028c0038b5119ce0e5407481c10abe11bc25e90671f9e1dac79040e98abe01ae1288c9103dd001e3af897504a25f9c0b983652b5e00c430792cb239a0b94bf494592cda01ac19c833b072a52b4ca4952509ba5b3cb8483b123c607bc00381c108de09e48d5906721ae1daca5088af029a01ec967406bafce0d9496591cd12ea09440b995af0062183c17297e928b2028c44283992b66054c0c0817f03721374b6783b115be1694bf594f700d60704074410181460b94ad78ce704a200c496591cd04a607fc2af40a384621b8c11e8a090146040436f86e10d561a6c08c84f7171e0d942ba93bf254256bc1a88b831c3e09440b9821d045504663718a0902021b8c355836506a205ec0c98a491482189435d8547023108f6355945881471b84371823d1c06028a121c0cf0fb508f6370813504621b8c39e8a4684631b84355836506a205ec2af86ab06ca0d4495082510c1e1b8cad786df277e081c370943128b21aa434d92b524ca090c0c28231073230745ba85050a7e313c686802284631aac1b283510d361aa437086e3020208c4a2c93bf286256bc36f82072542) (q (ReplayFast.packedGroup 6 0x42c35d8359006e1bcc89d88791c16035a01bcdb706621d8c5224035947e2904504852d048500be01782d1045900be1c692f3056e0d6411697d900fa28cc5248aab05362972015c7f5006a40fa005c38d06b2002c95a96890e6a028c36492f313521c8415b822d021602dc00eca8b0ec62a22005c38d070a000c005802b003a2e240d181a5123e2f5483b900b0b3a3d6a00ec003070a0e34005801d00560d9416882d717aa461404c8061005e055c01b402f9fbe01642c3402b831206445c4966117aa20ea00ec00b17aa00bc005801d071a5cf47ad838522820bdc1b790b3044e5c1447d802b0dce48fc1169751010e4bfc92d402f801600741c68003285204dc03f8b7e803b002c1c68385056e03745ea802f0326291c5268a3f0c2e1b5400e40dd871a000c00580dd17aa41da06ec385071a000c07a805901ba2e245bf8165034a08b412c87c70ad6496a06ec003071a06340018385071a03d402c83230442002c1b781a50b4256cc4ee80f92cb60b7420f970f05122e5c08840598646088402c815d0346037207ac189070a0c8c1c68003001603d41b781910c1a04145cb95b31341041607c93a52cb503d60c88b88806b00d4c4a4037b11e0b5c005938905b20e341c28003006e03740d18203134103765c484c30c1900de5cb90b2801705c41c683850006037401b800b03ea461407a8501020a0d944e140f58a0600de06e838d00062dfc03f80dd070a0e340018b7f04b205c401b822c81bb0e341c2800305ae0b4406e8b8916fe03f40d1811f013201cc09680f481bb0b6416d82d102e212f41c68385000607c40ab927d170a00bc7ef90771db6037479041f18986334493e843b04550636c7c860c82e307c41c6800302e20b442468385031a117429382ef083632e41128216831b05c4168838d000606340c88cb90c1905c61048189034605c2104c20900060e340f881f701664e940398c4f0f91085e7168b7e83ef14040fb4209870a000c0f88e0c83ef36bc27441f1b11e07dc374812d025e0e340c680030836106428d8031171218340f884c283ef623c1c68003032259045c441f591522ad2073c54501ce2e5a0efcf5b1b12532a085c007021505a61af89d8829b040c08581430d96164209ac8532ec2045a070c57502dd03161b295ae817755640a340078282001c08140978b7e0502003c00710a6065c0a787eb022d001e003809702de152408b4097808606642a68116808714dcc0640078086057c2ba804302be065c0a78135032a18fc04b81c106d2001c0ef81930282583c081409782de010c0af882b032e053c09a81950c7e067c0d480c5028e4e2c9ae848108fe059c04b80bb240207d2062c16f0086057c4158135032a0da429f8143046e053408b404381c205a40b78135032e14fc0fb82b703ea03141b780c329ee010a0fbc135032a065c0a7882b022e14fc208823f03ee03440b385170d26098430a814083ef065c0a78135032a08fc37d833f0c7e050c0e78371028105362088135032e053c9c285130d26059c06881df0286186c13040e182d205bc09a8195047e20dc4158197029e18fc0a381c10c32201c9ae80bb0ade15c407082b91b66053498f4169906e065c0b4810330e206642ad93a50a6e11d20b4c117020614a443f8197029e05a40a381f7033222ac0a04169820604d40ca8197029e1ee40a04135832e053c32b8209028e0874371976d0a8a072c0af86fb020605a40cc81350a6605bc08b840d1096085c0ac88372e5625048e7987107521a8c29493f882d3040c0e5815f0df6065c0a78209028e0874bb685450dc6195c144819f03525f5c08b816f038205a414388670af205620b4c63d081a1bec30c882b106e4e2c9ae85710ade1a4c0b484fb09fa33bc2248811101e202442c885f04765d8421098ce842f103430c886708d20562104c117032e053c31e81032866050c35f82ad0281072e32b8197035f03a4031419daf3605620cbc64f2fb201da057c1170cb61594057819915221bd430b8bd125462a149d28a6508de14c46eb8287062d02be08b865b015e4e94237854d0cb6065a057c0af033a1b140a0419d815e045c360819d250e2a9a0cec6171132080454940af8cb6045c0ce81af0db22a7433498cd038222643a780df06d202ba0d7c1af021605bcc66847d0822634444e889b2aba087c29481c102b2059c99780d102860504c8786dd28be0654bcd8192833b045c2a6865b274a11bc0cbc19d2375045e0cb81cb042e08ac53a8117150608642b28669274a14c4531411794fe08ac10b865b021a065c07485750412045a115c217032e08c4115855b14fe4e9453185311642544c53d422b832e085c11885070456006a118c219042e072c0cb8a770a5a611c447884d045628f410e8209144e29ecc118a7e8457085c086822b032d086610b81cb032e29dc2969847110e4764541887714fd085e0cb821714ee14b453f8a7d0396043403e8a83170a1b2c8f0816725ba5f9c5138a3d06fa192439285ed14c660fc50742178aea04320e5c6c3032d04360cb86c30472072cbec8a7d032e037c4468841042e29d40868a7e842f22443a88a510432289c11f81970472072cbec8a7d0c2e232c463834f02ce5f3453b852d047a34cc53f8217046108f611c81cb14a20864513823f032e5f6453e8617069e059cbe68a77111e) (ReplayFast.packedGroup 6 0x9e4469434802b1b8439c86070bee002ca898027002a1804925818f1889005600a85030a020e6413f8229017e0152013c6e10e7208cc019802d004e0b4c0eb402d8dc21ce411982d300661814005802d090a13ac08780352b5e075a01ad3b702f900b637087390466005628185010165002e95a80150046002c31b86570e42042c0118a5b146208fc1ae8721021600b4390810b022e544c5548579111e24fc536970f135a2a5c296853f22c5008e05193c6802b473403b400b8e42042c0118657002a002c19781172a2608b4014c7210216185c44788532676223442086bb18fa16e45448a2f2f9a044c54a4023a39a018a00fc617308e1c2c29681ea802b1c84085861707320adc08b976110c21d3c005c00b0d7608b2005c72101be042a002c00b05a20b6400280db003e00a42e98023006a235c01b949b06a2005201bc0350092199400280030bc6007c15e848505ae0b6c2b18701282214dc42140358046001406d8029003e12141c98e110dd213ac6be83fb07ee382460d969e804700a400f82d7006a0e4c70892a9004500d602486730cca000c2f195ab0052007c00282bd01b60b5c16d8035287e4aa401b81ad172a138420492492d3e158a01bc5370ac604f201ac485034e06ac29f85372ec616dc04f86a50ac60fd42734029803e001406d848505ae0b6416d800300e600d402081510092178c33281a7035614fcbb18029078e027a01ac07305b20b6c01a839300de007c16b8003034e06ac29f9763013a00341a981ce806b00140018800802b000c70895ab000a0af406d82d705a2005200fc2d105b64f5c00182db05b2001406d801f006a0e4c022803709c22ef40c5818f03fd011633a866f0cce0fdcc8d806f0a7e634c7cc403796fe2e2433a866f0cce0fdc29f991a806b001406d82d7000656ac01a817b039e04c201ac005057a158c00195ab000a036c5ca804f0316000c49482bd170a012a00fc2d9000a121406d8003057a007cad58045006a00da022c4e92a3e139a01bc005057a007c33b82d70047073c006401f8006001406d82d705a2007c011818b19422f2c0f181ba8047008c01ac5750ac5007e011800501b60b5c00185630a324e245de8393003d008e00280db090a0b6400184e909ce1a6ca8f8023284a14dc5c280668047000c00280db03162e52002c2d9000a008c16b82d1000600d41828037008e01443d2808f0aca073c5ea804480a3000c16b8005008e00d401b830505b2008c168820b172e158402f808f039e01168238f391f6e09dc022404782ae5984b9e8aeb008d00de16c806d00ba5984954403585b2001401182d705a20b6c00196b5285256ac01b95af0aea039cca19705193e15840478051038600d402983af00ad00d60c98035149100de00182d92d6a56ac01182d705a2073c02c914480471cf4bec96b50091001616b82d905b6000c002853f00461cf499c807f00921a6c354806f008212dcb8381a7104e11c40ff4023800a14dc01b80730246008c5cb8561000656bc03d83930cee019a03dc2d100060b6416d804901fa01042678c9f03be3f7a011c037000a14dc16b82d105b6000c2b0807b2b5619dc267802301f901ee00182d70279008e046811d157d00564948023027606ec0ea85bd0029019e494804f00970bd47a84047826627bc05a4037806e19dc1c980050a6e000c03d8b971252013c17a8f510316011a01bc093006e01247088087000a145429b853f05a20b6400186750cde199c1fb83fd096e012c68f869d0b4a11040d380a900ce04cc033832d2fd605f201bc0491c220c1416b9389000a145429b8003031612ac0d084ad2552024c33a8b970aba02642d18036813337e46e08d311b3a30a4638409380062dfc03dc0050a6e1572002c00300f6048c039800500ff1cf432780f3009101eea7f96cd000901b616c82db07265ad40b18213060e4a0200fd5ab003d0186619921a80bf4ef49cb804680b301840364037839e0b02015d763034d00465308a1f0d8605a2005c059006e0d94008801d05a2002c2a28359005605840aa402b85a20b5c2a2802b159a0dec102402b85a20adc6e6802b16ad016600886cb006e007416882d70016151415b835900b2017c11d98190d960b442a2807b036e1c8a03dc2d1056e22743dd936d027d017e38e814480b3016402f88bf0125017e35d86cb158622fc64340598d761b2c3128c871b9a00ac5a2403786ca004400e800b06b2151416b82d1005f288c3248a0b14ba5ce40af401186ca004400e82d7021607b415b8a61143e2a9c126826480571b04015402da69e2a8200ec01d045900ae0e88264803b00440058365003a2d94094945d00350076005836506de00442a282b7003a042c0a1815f029e186c0a6981f032a22744299295033a0ed200ec011056e0d6435d801d156a185cab48135111d00761ac82b700161514008836f003a1aec365805f00160d941c6838506b2083c16682cf194e473c2708e89243238ac8d8401d8d7600745548ab514321b343209596803b180c30b87632db22aba008c00b0a8a0e341c2800325e600bc1b28197003a5ee49cd801124fa00b490d92ff09be2c6c26b84e1177a44e481f807b034a052c199802a803b0d6415b838d25e600bc390810b070a0dbc0cb8003003a13dc01b8b1b28ae004490d8f63236100de36784f70e42)))) (q (q (ReplayFast.packedGroup 6 0x40c012800709ee00b40b78555099a0f240ac80af0dce01ec0668140805b00b40b38007041500b60cc800700be226494c804702de07ec0164047804a066402f806701061b9c0af889923e2226c420810b02061b2c35f82e11a0a0654a7981fd239e19542d78537075a1bc4377832f09e600f497a80468107020c0ac408785c2073c1a440838206042c0e4814080ef5ba40124067821607e4012805f11324a640cc97e902de00b601695a480bf042c0cc9287022d011e25d8345014e17a2021c551022d00c644e932f090a14fc2588141076609ba016c411022d00960218193005a051c0238067113621043e98103004a001408582df0d7e0cc4c4185af028216cc3178159033200c402f800b03ba021c5f6807706fa0652033c10b0dae4aac0ca824b00e6045cc7b816e808f064c023810b036a4abc44d884101b2040a023c02d2a76051a016c575005a1864085863b083e064c36b81a9033e05bc20781c1036a0be40758047255e060c4058853113e0fbcc4f95590ea2038c1b5402d8216064c04d819506fa019c0a18575083e042c0b781c1036a00b2033c10b0326026c0ca837d0dae5f0c44c929911361f4c44e881506c6091408b810b032a19242a8957f0792019c1aa81670e0e0382033c1950206064c08586ab05d6019c0418158813701dc1b292dd131e4eaa04cc65b070d007632d801c801f0af40074005800a003a049c65b01bd018e32d806281235cbc00740658cb60192047c0f7001d023632d80d2810f03b400740418082003a03fd7f7001d01d603a800e80fb1304007407badae003a03bcc43001d01ce2fc800e80e30304007406fa5f2003a036c65b03b5019e9f1800e80c363a4007405faeca003a02ec2cb001d015ec1f800e80a75f64007405185aa003a027c86b001d012e328800e8067193c00740318c9a003a015c62d001d0096315800e8047196c32c40158e7a003a005c67d001d000e340800e800301f4005800f0006072c074800100a2647a005c00f0006072c074800106ca157c5198025001605240cd816b0b72620c43f88530fd604fa005cc370c2e1aec0058b47168616e429687090e9e1d4c594400b945e355c2dc81d90a5a00841b48361158d00061b295af1bce028c39c84cb0e6a544c011860702e64a8435180010016544c3908a3302161aecc23888d108200ac00a400183b200040b6402b9aae28ba00accf52ddd002e0b58b29024a2cba001c00b002a012c1c68de72b5e000c0078001005606c40d584b3258603c40b994590142026a015c53f002a012c1c6800b0056063c074803128b2041c019806280630054025838d0a7e03a401886a32542181c03140318512005460e804b071a002c01595af00e2003c00080e9056e028c3908703075612dc1a681c70e5e013c085402b80064804015400b80ae0484007804b000200541c695af0006028c39c800b0c0a05dc0c5803100e201845ca4015801e012c00a805d071e56bc02982b90512028c07481b93286015c39c95130996008c1038181030a25240f4827880bb5164900817f030a000496140558a92080495e40158146005402e87390c0e479405187390c0e0b94080805480bb005438183650732138c351835101d24f4a00ac0c5001e014c15c82890e42005402b803b0216045c9de86bb08ba48040898a1280af012c39781ae802b028c007803b00ae1edc00a804b0e5e01da00ac0a30f6e003c02982b90e42024408b810b0a9a152430b80151212355c5208a3f0a52603200ad5131512285c1b1801480af03a41b280ef04460e6202ac3650731014e074804b000e003c02780518e5e018a027c03b0d76185c2659513022e044c52087c31529012ec8f80a30e6a157c05187330c0e25d497997b9001e1c84085822d022e1aec0898a95045e2902024c5570e55011e30c81c48087079408540418e7a61b2016c40f0c921ca444c92990a1e1a4c3478114804b56bcb89820d07b605cc012400f801e141c4d6814f001e011c021802d00822ad446481168083053c007852d0e1a221c945804114b608ac208851302ce480450c86871462522c10e4041829e003c296870d04560124518865711ca053c03180411432118c5504049801e053c4a38aa0808f053c007852d0086012444788872516011c55a8359001e053c55085770c3a012c3038657146208ac208896f0a26029452d404b829e06bc1ae8a5a8093003c0a798bf1541011e1ac814f001e14b494591d90a221c9c96d816706822aa41068a5a80872a2c0238a5b029e003c0218ab0808f2a2c024814f0c46011c1b48a6c8093053c007852d15621b0c0678708808f22fc0a740438a5a0d740f7402d8d86053a007c043005a121ca0c8a5b029e010c016929702ce2ac435d800f05c605a41c38a18805b2ac4016804714d9010e0168c0d1562053c35d800f00860124022c88d108218ba021c14f005a303455886bb001e010c5db83610c5e2c1c43c83690e9e50b45ec404386ba053a016ca970aea003c021830516c9003e0228a97148e053c36197e90a6e296cc06810d156a003c5368387005901160228a968093053c9a78c20808b01145234047829e2a2c3ae8116808b053c55886bb1516045cbf4875d14b629b4170835d252e0e1c0b3811880830dbc0f940378c8e13ba01ac16702d100b60a782e10d864a5c0b381691431) (q (ReplayFast.packedGroup 6 0x21e401298828063002c003821506d20212012c255000a001c296800b0d8623e447e8aa70c3a171c2e2820100aa20cc43c81b3124215bcaf8853f02b5008e12a800700162a742968623285a223c4468887101621049458d4509fa045c5c2920300aa316c383400382a6000a006c8fd018e001a001c00b153a293416f80070d862ae470e800d0256021448c836914e650b444684ed10822a44c4185af0156001403880030272158c04081f72b8d004e32185790d761bd43118531285a10349f5888f111a17d427d84fd101620544208431240655fc9b380e3009a0a3cc72400b800e1c8436180470092002c011801303d62954065870d126a223c515932f2fca53cc50985af28be2a4a009c023008e001c36180310e1a221c8ec8025002624d451986cb007d004e0098a5c804b002c0118031004a001c361870d110e4764447932f022e15443238b870e4600d450d80fb154500d63908e1c804b001c0118025126a1b0c018870d110e47640058047022e15445c3987b14665f9412d402584aa001c3618047004900c602380070d86073c1b0835d004b009452785390069009601880068047011c0038023004a073c1ae802c804b008c00385310016011c012802d16b600dc51d97e5144a6064537403780460094294803581a205d4017d41d2e6a0ff41b780390e620012016c36f007a06fa012c023000e011c0128a0b037e1f6c9d29297111e151452b817502f24cbca2f85af005e002c39080c90ac9009601180070a62002c01288c3141a1f6c2318a68804b0b840038b5b0d864e9494b8545191222fc0b381d3111e10cc0b48853046a17bc5048a0725d201ca011c0070092011c39081eb14aa234c1708b8503a628ac01b8a130fb6118c549400b8092011c00386c300161b4c01181cf005a0094509402d800e012400586d30046011c0e780350a62012c02182e10c821b0c016805102ce05a450693a51436151445f96d880a3001c2988051141a0096312802480870b84a59804314562b2c512404b800e00d40238023039e002c369864100921b0c5058a55037e1894c9793a48087001c36182e1296605a4503402380161b4c0248047000e1b0c390802303d6295417094b3145600dc386888723b22e1496d4037a8660702011c00b0da6011c0038721006a14c41b7802306ba0b84a59802d012228941238060805b001c1ae86d30d8600b2011c701149e5074b9a8247286610fc0118060806b002c023800700864b6c44c874f286a50341ae8a568017010c0238a5905c2012454a80070d86061c005853114d6121c0259411006a285a005c047000e29640c382af06ba0b840e988db11ba012454a86c30e1a223c44888530ea200dc50b82c90016185c08b986116f25d841f9857104360394ae64037800e011c52c835d00ae00dc08b40578d962aaa024c0470092045a025c2af286629aa024c00711924a8c1ae861d14ad011e00387210aea011c08b8b850236191c0038a130c4a0d84b6c8a98808f011cb7485751482045c003852d2dd24a7c94780571475011e2ba80070d861c8436b8117170a191c39188990e9e4e7c1b481c1281a29a201fc721022e52f4c10403d848e0a140304031852e045a016c617004b321c08b40198172288c26a8a4e800f042c081800700270eec08b4007800e057c01281030216004c0a1889925322274997802d2fd25f9c4ba817302de06d40b3824f0e0e051c03581412fda0562009c00700ee057a003c89923e2042c08186cb067e001c009816f0092042c00981b511324a640b780070e0e051c01f889b10822274429884d004a00b408186cb00320564036979103ba1afcbc586ef065e13cc01e80308033011c01680252fca006430d8142807f004c0b78007067e22648f8810b02061b2c01f8049832a079c68286970092045a01fc04b000e0cfc44c91f1010e009444e884d021600fc081404b913a21340858103004a08fc11d8195028600febf2805d02b20774bf881408027001c19f889923e2042c1708d05032a004c002800b028608ec043400b8482002a009c89923e2042c003802505c234140ca833f113a214c009808728665f940a3815900da14ba009c025008e00b408585e7047600640a1806d286602ea005c701009601bc015807d001652d44a595e500fd001e0818013012e001c08b810b0206004c2d78167113a20540238025005a1ba494b81470aa255fc1e4807b007d001e08586f702061b2c44d805f017a00b4242889d102a05bc285850d000d00fe0ac85b30281001e003803f022e011c012802d0dd2042c08186cb0ac6117c1e495870305004e009805f8aee0502009c10b00be056444e884d02ce21ec0ee8013032a019c44e8853008e4a5c0a38117319e609c02e81428027042c44e884d00be0564438887b02ce205444d8047005a12f408186cb0dee06a40cf81e1022e0f340338507252e051c20680bd0aa2119408480950025019e44e884d005a121444d8841008e00943748103000e1afc2b1958880bf017c0858167113a045c0339297028e2c140a0406780be045c0858167113a1bdc0b784110282643c58280d480bf00940ca8117239e0f240b3889d102a011c085805f252e62440a3405f822e227440a8047000e05bc01f9576808f011c085402d821600b4023c647022d00b60858199022e4a1c44d88411032) (ReplayFast.packedGroup 5 0x3e00d80150006014c08b863d001e00ec0038617000200640108a5906ba5b6c1a7807902ce00a4be686eb00ca2a22010c00300a6045c31e800f007600040038d570b7200b41ae8020803300040038019145e0d74389401b80d2003a00ac00300a6045c007803b000e5f94a89836f002a156c04c81bd2d7a008c1ae801b22a613dc51440238006544c00a855b022e003c003805300761aec00088bb1172294c01681268037185c1ae96db0012454c44398290421005600195130a8a003cbf28053022e18f4003803b0d76185c000801f111e2054429976116f216bcbd683c91ae6119c5158a55052a64e2007c117000e000c029803b0d76185c00081cf0e1622443a888872412223c429830500165d845bc85af0b9617242dc800f05125db4a79854514b2236c46e8a1705c2555c15f83830fce1d6419a84fd0d660f4c2b9400f8006014c01d80070d76185c00081cf0e16223c4298b790b7216bcbb0863d102a003c5038a0b142e64e4a8997ad052a1514a44400f8006014c01d8007111e214c5bc85b90b5e185cbb0863d110e482440a86bb00020c1400582b9057e288c51782e102d2555ca8997ad070615141e487e90d6e119a001c003001e00ec00a803300b5003e003801b000600040078a39116a28243ed84631485003e001801b000e00040e7802b0046288c012800f00c608bcc9440238046001c1bb88b1140e1f6c2318a2c805708740014025800e1aec0124023843a008a012ca0b14a601143ed402386620b7c00386bb00460d0c45680b10fba21e43e68d450c5e1a14180402386620b7c3688001000e288c50587db111a1f4c2ed80ff0621006e001836f004600140208075011e006cc154023800e1b0c001803b004a223c44688530046210401d95ad000e185c0008a57114e08745164025800e00040494023822e1fac521401b8c66030c6fa4017a52e29ca001c00b0006287c003812b00461f6a001c00325c2002c526800306de006c0038a61010a005c5399433018628dc02c9939009d005e00386c30016188c298939f002e223c51b880b10a60b243d3827d005602b45538b270856161429b90968037045c0058a4d00060dbc01281cd000e1b0c0188689006e1c24447880b00061a24283800b000e006c03880ad240600d201bc0070c4600d614f8a728063002c51b800714c201641368b0e804b073400580070d864b8ca19808514e64e7c44687cd01162ae2001c00306de001c0058a9d0a5a287ca23800306b2008e44687cd0016293455c8375154d000e003800b153a14b452682df00062ae470e826d0046287c4b48aa68047002c0118a73153a045c5c285630062))) (q (ReplayFast.packedGroup 4 0x1c441b28a1f025628dc00486ac800b000400580032fd202140088015000a007404640118002002c00197e914c20b84003816702ea004c008802f002f188c53940158002002c00197e9010a29840078aaf022e001cb4f840b0c1e5d3c51b864b047e25fc55340138002002c170833f001e2abc001800700220d3cbf28a36801f001c000800b0032021455c801f286a2234420800f152213dc0448aa6801f00040058ab9022e0054321801b001e123400186e90002002c00c8085000e007ca1a888d1082223c4268ab90d9a298417085790d8621d427995892f0a15141e48d7d025e004c50f8011304e059c00b40138a6e001436680010016001c1b7802f21e2004c539401f8002002c00c8a6105c2003c003853114e64a5c0b38175005e004200dc00b00022ae400c8085000e18e438940198aea003e000800b0006001c54e852d1572003cb748a1f32da2a9a00ac5b3154d003e003800b00022a742968085286a003c23e8a9108f62ae43618aa70b662234420888f109a000c3748001022e158c3219588801f002c0008ab90d9a001c54e852d0af21bd40078a61010a02f4013400f8002002c54e8003000e5ba450f812b0c4a556c08b4001800e000c029803b0d76185c0008117002a006c007801f111e214c5bc85b914b22a54517835d05e1) (q (ReplayFast.packedGroup 2 0x2c0008005153a14b40018b850d86045c20880091056223c289870d02ce0d649548084801300040028563022e001c0058a9d0a5a003c5578003170a00245308085286a221c945877f0d260034bf2836f146e458c4b7853f002d00360058001001a287a004c00b0002001454e8411001e2abc00180072dd2) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39355 : (runProg 6 (evenMask 217) (s39355,get4 s39355 0) p39355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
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
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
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
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h40 h48 h64 h78 h79 h90 h95 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39355 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R Z7385 u40 40),(R u1 Z5 1)⟩,⟨Z966,Z4729,Z966,Z966⟩,⟨(R u68 Z1860 68),(R Z5746 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),Z6716,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3863,(R Z7506 u40 40),(R u68 Z169 68)⟩,⟨Z1125,(R (R (R Z5010 u15 15) u79 79) u103 103),Z1125,Z1125⟩,⟨(R u57 Z2102 57),Z6054,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2910,(R Z6916 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u1 Z392 1),Z4122,(R Z7661 u40 40),(R u1 Z392 1)⟩,⟨(R u26 Z1311 26),Z5163,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u106 Z2270 106),(R Z6314 u95 95),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7071,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4496,(R (R Z7793 u64 64) u95 95),(R u78 Z680 78)⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z5482 u114 114),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6530 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3420,Z7204,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3729,Z7412,(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R (R Z4922 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1931,(R Z5824 u114 114),Z1931,Z1931⟩,⟨(R u53 Z2760 53),Z6777,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3886,(R Z7540 u40 40),(R u65 Z212 65)⟩,⟨Z1158,(R (R (R Z5043 u15 15) u79 79) u114 114),Z1158,Z1158⟩,⟨(R u106 Z2175 106),Z6106,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2933 121),Z6968,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4178 u124 124),(R Z7686 u64 64),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1387,(R Z5190 u124 124),Z1387,Z1387⟩,⟨Z2344,Z6370,Z2344,Z2344⟩,⟨Z3211,(R Z7109 u95 95),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z696 78),(R Z4534 u103 103),Z7824,(R u78 Z696 78)⟩,⟨(R u96 (R Z1657 u95 95) 96),Z5530,(R u96 (R Z1657 u95 95) 96),(R u96 (R Z1657 u95 95) 96)⟩,⟨Z2658,Z6562,Z2658,Z2658⟩,⟨Z3489,(R Z7237 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3778,(R Z7447 u40 40),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z4958 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1963,Z5864,Z1963,Z1963⟩,⟨(R u53 Z2817 53),Z6824,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4074 u15 15) u79 79),(R Z7582 u40 40),(R u78 Z269 78)⟩,⟨(R Z1203 u32 32),Z5061,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2194,Z6182,Z2194,Z2194⟩,⟨(R u57 Z2951 57),(R (R Z7008 u64 64) u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4246,(R Z7731 u64 64),(R u4 Z554 4)⟩,⟨Z1450,Z5256,Z1450,Z1450⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6422,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R (R Z3311 u112 112) u124 124),(R (R Z7144 u64 64) u95 95),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z843 65),Z4620,(R Z7845 u64 64),(R u65 Z843 65)⟩,⟨(R Z1738 u42 42),(R (R Z5574 u114 114) u124 124),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2678,Z6620,Z2678,Z2678⟩,⟨Z3545,(R Z7263 u95 95),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3827,(R Z7468 u40 40),(R u4 Z152 4)⟩,⟨Z1093,(R (R Z4978 u15 15) u79 79),Z1093,Z1093⟩,⟨(R Z1999 u40 40),Z5990,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2883 u40 40) u64 64),Z6874,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4105 u15 15) u79 79),(R Z7629 u64 64),(R u4 Z345 4)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5107,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2233,Z6246,Z2233,Z2233⟩,⟨(R u121 Z3037 121),Z7038,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4388,(R Z7762 u64 64),(R u68 Z590 68)⟩,⟨(R u26 Z1518 26),(R Z5310 u124 124),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6478,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3372,(R Z7182 u40 40),Z3372,Z3372⟩⟩,⟨⟨Z930,(R (R Z4682 u114 114) u124 124),Z930,Z930⟩,⟨Z1815,(R (R Z5695 u114 114) u124 124),Z1815,Z1815⟩,⟨(R (R Z2718 u114 114) u124 124),(R (R Z6670 u40 40) u64 64),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3595,(R Z7292 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,Z7392,(R u1 Z12 1)⟩,⟨Z970,(R (R Z4906 u15 15) u79 79),Z970,Z970⟩,⟨Z1865,(R Z5752 u103 103),Z1865,Z1865⟩,⟨(R u117 Z2747 117),Z6733,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3874,(R Z7516 u40 40),(R u68 Z173 68)⟩,⟨Z1129,(R (R Z5024 u15 15) u79 79),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6066 u95 95),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2917 57),Z6933,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4146 u103 103),Z7671,(R u1 Z405 1)⟩,⟨Z1346,(R Z5169 u124 124),Z1346,Z1346⟩,⟨Z2299,Z6330,Z2299,Z2299⟩,⟨(R Z3179 u64 64),Z7080,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4502 u124 124),(R Z7797 u40 40),(R u78 Z684 78)⟩,⟨(R u96 Z1645 96),(R (R Z5496 u114 114) u124 124),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2582,Z6538,Z2582,Z2582⟩,⟨Z3427,Z7213,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,Z7423,(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R (R Z4928 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1945 u40 40),(R Z5835 u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2781 117),Z6789,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4049 u15 15) u79 79),(R Z7555 u40 40),(R u65 Z219 65)⟩,⟨Z1174,(R (R Z5047 u15 15) u79 79),Z1174,Z1174⟩,⟨(R u106 Z2179 106),Z6122,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2937 121),Z6978,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z517,Z4187,(R Z7696 u64 64),Z517⟩,⟨Z1391,(R Z5211 u103 103),Z1391,Z1391⟩,⟨Z2348,(R Z6379 u40 40),Z2348,Z2348⟩,⟨(R Z3235 u64 64),(R Z7119 u95 95),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4542 u103 103) u124 124),(R Z7832 u64 64),(R u78 Z700 78)⟩,⟨(R u65 Z1689 65),(R (R Z5539 u103 103) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2662,(R Z6570 u95 95),Z2662,Z2662⟩,⟨Z3496,(R Z7247 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3786,Z7451,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4963 u15 15) u79 79) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1968,(R Z5872 u124 124),Z1968,Z1968⟩,⟨(R u53 Z2821 53),(R Z6838 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R (R Z4078 u15 15) u79 79) u103 103),(R Z7596 u64 64),(R Z302 u15 15)⟩,⟨(R u96 Z1210 96),Z5068,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2207,Z6196,Z2207,Z2207⟩,⟨Z2999,(R Z7021 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z561 4),Z4322,(R (R Z7740 u64 64) u95 95),(R u4 Z561 4)⟩,⟨Z1472,(R Z5264 u103 103),Z1472,Z1472⟩,⟨(R u48 Z2403 48),Z6438,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3323,(R Z7152 u40 40),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z854 65),Z4632,(R Z7852 u64 64),(R u65 Z854 65)⟩,⟨Z1765,(R Z5585 u124 124),Z1765,Z1765⟩,⟨Z2683,Z6634,Z2683,Z2683⟩,⟨Z3550,(R Z7272 u40 40),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3831,(R Z7476 u40 40),(R u4 Z156 4)⟩,⟨Z1103,(R (R (R Z4996 u15 15) u79 79) u114 114),Z1103,Z1103⟩,⟨Z2003,(R Z6006 u40 40),Z2003,Z2003⟩,⟨Z2897,(R Z6880 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4109 u15 15) u79 79) u124 124),Z7641,(R u68 Z365 68)⟩,⟨(R u121 Z1277 121),Z5130,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2237,(R Z6270 u40 40),Z2237,Z2237⟩,⟨(R u121 Z3041 121),Z7043,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z619,Z4406,(R Z7768 u64 64),Z619⟩,⟨(R u78 Z1534 78),Z5429,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u48 Z2458 48),(R Z6490 u64 64),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3378,Z7189,Z3378,Z3378⟩⟩,⟨⟨Z941,(R Z4700 u124 124),Z941,Z941⟩,⟨(R u4 Z1822 4),(R Z5699 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),Z6682,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3610,(R Z7326 u40 40),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3682,Z7400,(R u1 Z16 1)⟩,⟨(R u4 Z980 4),(R (R Z4912 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),Z5794,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2752 117),(R Z6742 u40 40),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3878,Z7523,(R u1 Z180 1)⟩,⟨Z1134,(R (R Z5028 u15 15) u79 79),Z1134,Z1134⟩,⟨(R u121 Z2126 121),Z6082,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),Z6944,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4165 u114 114),(R Z7675 u40 40),(R u65 Z427 65)⟩,⟨Z1363,(R (R Z5180 u114 114) u124 124),Z1363,Z1363⟩,⟨Z2318,(R Z6346 u64 64),Z2318,Z2318⟩,⟨Z3183,Z7091,Z3183,Z3183⟩⟩,⟨⟨(R u78 Z688 78),Z4508,(R (R Z7807 u40 40) u64 64),(R u78 Z688 78)⟩,⟨(R u96 Z1649 96),Z5502,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2633,Z6549,Z2633,Z2633⟩,⟨Z3443,Z7224,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,Z7431,(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R (R Z4933 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1949,(R Z5855 u114 114),Z1949,Z1949⟩,⟨(R u117 Z2788 117),Z6794,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4055 u15 15) u79 79),(R Z7563 u64 64),(R Z250 u14 14)⟩,⟨(R Z1179 u95 95),(R (R (R Z5051 u15 15) u79 79) u124 124),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2183 106),Z6138,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2942 121),(R Z6986 u40 40),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4222,(R Z7718 u40 40),(R Z540 u79 79)⟩,⟨(R u26 Z1398 26),Z5220,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u48 Z2362 48),Z6392,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3258,(R Z7127 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u78 Z704 78),(R Z4552 u103 103),(R (R Z7836 u40 40) u64 64),(R u78 Z704 78)⟩,⟨Z1706,(R Z5556 u124 124),Z1706,Z1706⟩,⟨Z2667,(R Z6582 u95 95),Z2667,Z2667⟩,⟨Z3503,(R Z7251 u40 40),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3794,(R Z7456 u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4968 u15 15) u79 79) u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1973,Z5962,Z1973,Z1973⟩,⟨(R u117 Z2836 117),(R Z6847 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4090 u15 15) u79 79),(R (R Z7604 u64 64) u95 95),(R Z328 u79 79)⟩,⟨(R u96 Z1217 96),Z5072,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2219,Z6214,Z2219,Z2219⟩,⟨(R u57 Z3003 57),(R Z7025 u40 40),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4361,(R Z7753 u64 64),(R u68 Z574 68)⟩,⟨(R Z1496 u95 95),Z5290,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u48 Z2409 48),Z6453,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3337,(R Z7160 u40 40),Z3337,Z3337⟩⟩,⟨⟨(R u26 Z882 26),(R Z4640 u124 124),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1787,(R Z5677 u124 124),Z1787,Z1787⟩,⟨Z2691,(R Z6650 u64 64),Z2691,Z2691⟩,⟨Z3574,(R Z7280 u40 40),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3839,Z7483,(R u68 Z161 68)⟩,⟨Z1114,(R (R Z5000 u15 15) u79 79),Z1114,Z1114⟩,⟨(R (R Z2078 u103 103) u112 112),Z6020,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z2902,(R Z6895 u40 40),Z2902,Z2902⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4113 u15 15) u79 79),Z7648,(R u68 Z372 68)⟩,⟨(R u26 Z1290 26),Z5136,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2241,(R Z6290 u64 64),Z2241,Z2241⟩,⟨(R Z3074 u64 64),Z7048,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4470 u103 103),(R (R Z7783 u40 40) u95 95),(R (R Z623 u14 14) u15 15)⟩,⟨(R u96 Z1541 96),(R Z5451 u124 124),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R u48 (R Z2478 u40 40) 48) u64 64),Z6494,(R (R u48 (R Z2478 u40 40) 48) u64 64),(R (R u48 (R Z2478 u40 40) 48) u64 64)⟩,⟨Z3385,(R Z7193 u95 95),Z3385,Z3385⟩⟩,⟨⟨Z945,Z4708,Z945,Z945⟩,⟨(R u4 Z1834 4),(R Z5717 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2731 53),Z6694,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3632,(R Z7347 u40 40),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,Z7408,(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R (R Z4917 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),(R Z5814 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2756 53),(R Z6758 u40 40),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3882,(R Z7530 u64 64),(R u65 Z202 65)⟩,⟨Z1146,(R (R (R Z5033 u15 15) u79 79) u124 124),Z1146,Z1146⟩,⟨(R u106 Z2166 106),(R Z6098 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2929 57),(R Z6958 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z436,Z4171,Z7679,Z436⟩,⟨Z1370,(R Z5184 u124 124),Z1370,Z1370⟩,⟨Z2325,Z6358,Z2325,Z2325⟩,⟨Z3206,(R Z7098 u95 95),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z692 78),(R Z4522 u103 103),(R Z7819 u40 40),(R u78 Z692 78)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5508,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2639,Z6557,Z2639,Z2639⟩,⟨Z3470,Z7228,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3762,(R Z7435 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1030 53),(R (R Z4952 u15 15) u79 79),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1954,(R (R Z5860 u114 114) u124 124),Z1954,Z1954⟩,⟨(R u53 Z2807 53),Z6801,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z256 78),(R (R Z4065 u15 15) u79 79),Z7574,(R u78 Z256 78)⟩,⟨Z1186,(R (R (R Z5055 u15 15) u79 79) u124 124),Z1186,Z1186⟩,⟨(R u106 Z2187 106),Z6162,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2946,(R Z7000 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z545 u79 79),Z4236,(R (R Z7722 u40 40) u64 64),(R Z545 u79 79)⟩,⟨(R u96 Z1425 96),Z5234,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u78 Z2383 78),Z6406,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3263 u95 95),Z7134,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4604,(R Z7840 u40 40),(R u96 (R u78 Z798 78) 96)⟩,⟨(R Z1734 u42 42),(R Z5563 u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2671,(R Z6606 u40 40),Z2671,Z2671⟩,⟨Z3530,Z7255,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3803,(R (R Z7460 u64 64) u95 95),(R u4 Z145 4)⟩,⟨Z1082,(R (R Z4974 u15 15) u79 79),Z1082,Z1082⟩,⟨Z1990,Z5978,Z1990,Z1990⟩,⟨(R Z2857 u103 103),(R Z6863 u40 40),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z334,(R (R (R Z4100 u15 15) u79 79) u114 114),(R Z7620 u40 40),Z334⟩,⟨(R u96 Z1226 96),Z5100,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2224,Z6226,Z2224,Z2224⟩,⟨(R u57 Z3013 57),(R Z7033 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4368,(R Z7757 u40 40),(R u68 Z583 68)⟩,⟨Z1500,(R Z5301 u114 114),Z1500,Z1500⟩,⟨Z2418,(R Z6469 u40 40),Z2418,Z2418⟩,⟨Z3353,(R Z7169 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z4674 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1799,Z5683,Z1799,Z1799⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6662 u40 40),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3589,Z7287,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3859,(R Z7488 u64 64),(R u68 Z165 68)⟩,⟨Z1121,(R (R (R (R Z5006 u15 15) u79 79) u103 103) u114 114),Z1121,Z1121⟩,⟨(R Z2082 u112 112),Z6034,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2906,Z6907,Z2906,Z2906⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4117 u15 15) u79 79),(R Z7656 u95 95),(R u68 Z379 68)⟩,⟨(R u26 Z1303 26),Z5157,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u48 Z2249 48),Z6304,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7062 u40 40),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4484,(R Z7787 u95 95),(R u78 Z634 78)⟩,⟨Z1566,Z5476,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6514,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3413,Z7200,Z3413,Z3413⟩⟩,⟨⟨Z956,(R Z4724 u124 124),Z956,Z956⟩,⟨(R u68 Z1853 68),(R Z5728 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),Z6704,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3639,(R Z7363 u95 95),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R Z7386 u40 40),(R u1 Z8 1)⟩,⟨Z967,Z4731,Z967,Z967⟩,⟨(R u68 Z1862 68),(R Z5748 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2743 117),Z6719,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3866,Z7507,(R u68 Z170 68)⟩,⟨Z1126,(R (R (R Z5011 u15 15) u79 79) u103 103),Z1126,Z1126⟩,⟨(R Z2105 u42 42),Z6058,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2911,(R Z6926 u40 40),Z2911,Z2911⟩⟩,⟨⟨(R u1 Z398 1),Z4132,Z7665,(R u1 Z398 1)⟩,⟨(R u26 Z1313 26),Z5164,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u106 Z2272 106),Z6318,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7072,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4498,(R Z7794 u95 95),(R u78 Z681 78)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5485 u124 124),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6533 u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3422,Z7205,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3732,(R Z7414 u95 95),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),(R (R Z4923 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1933,(R Z5827 u114 114),Z1933,Z1933⟩,⟨(R u53 Z2761 53),Z6781,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3907,(R Z7546 u40 40),(R u65 Z213 65)⟩,⟨Z1161,(R (R (R (R Z5044 u15 15) u79 79) u114 114) u124 124),Z1161,Z1161⟩,⟨(R u106 Z2176 106),Z6110,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2934 121),(R Z6970 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4179 u124 124),(R Z7687 u64 64),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1388 u95 95),(R Z5191 u124 124),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2345,Z6374,Z2345,Z2345⟩,⟨(R Z3232 u64 64),(R Z7112 u40 40),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4536 u103 103),(R Z7826 u64 64),(R u78 Z697 78)⟩,⟨(R u96 Z1658 96),(R Z5533 u103 103),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2659,(R Z6565 u64 64),Z2659,Z2659⟩,⟨Z3491,Z7238,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3780,Z7448,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z4960 u15 15) u79 79) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1964,(R Z5866 u124 124),Z1964,Z1964⟩,⟨(R u53 Z2818 53),Z6827,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4075 u15 15) u79 79),Z7586,(R u78 Z274 78)⟩,⟨Z1205,(R Z5062 u103 103),Z1205,Z1205⟩,⟨Z2196,Z6190,Z2196,Z2196⟩,⟨(R u57 (R u26 Z2953 26) 57),(R Z7010 u40 40),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4250,(R Z7732 u64 64),(R u4 Z555 4)⟩,⟨Z1469,(R Z5260 u103 103),Z1469,Z1469⟩,⟨(R u78 Z2394 78),(R Z6426 u40 40),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3317,(R Z7146 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z845 65),(R Z4626 u114 114),(R Z7847 u64 64),(R u65 Z845 65)⟩,⟨(R u106 Z1740 106),(R Z5575 u114 114),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2679,Z6622,Z2679,Z2679⟩,⟨Z3546,(R (R Z7264 u64 64) u95 95),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3828,Z7472,(R u4 Z153 4)⟩,⟨Z1096,(R (R (R Z4991 u15 15) u79 79) u103 103),Z1096,Z1096⟩,⟨(R Z2000 u40 40),(R Z5994 u95 95),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2893,Z6875,Z2893,Z2893⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4106 u15 15) u79 79),(R Z7631 u64 64),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),Z5111,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2234,Z6250,Z2234,Z2234⟩,⟨(R u121 Z3038 121),Z7040,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4390,Z7763,(R u68 Z592 68)⟩,⟨(R u96 Z1528 96),(R Z5311 u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6482,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3373,Z7185,Z3373,Z3373⟩⟩,⟨⟨Z935,(R (R Z4683 u114 114) u124 124),Z935,Z935⟩,⟨(R Z1816 u103 103),(R Z5696 u114 114),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2721 53),(R (R Z6671 u40 40) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3596,(R Z7301 u40 40),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R Z7396 u64 64),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),(R (R Z4907 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,(R Z5790 u114 114),Z1871,Z1871⟩,⟨(R u117 Z2748 117),Z6734,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3875,Z7518,(R u68 Z174 68)⟩,⟨Z1130,(R (R Z5025 u15 15) u79 79),Z1130,Z1130⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6074,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2918 57),Z6934,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4148 u103 103),(R Z7672 u64 64),(R u65 Z415 65)⟩,⟨Z1347,Z5170,Z1347,Z1347⟩,⟨Z2302,Z6334,Z2302,Z2302⟩,⟨(R Z3180 u64 64),Z7084,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4503 u124 124),(R Z7804 u40 40),(R u78 Z685 78)⟩,⟨(R u96 Z1646 96),(R Z5497 u114 114),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2585,Z6541,Z2585,Z2585⟩,⟨Z3428,Z7217,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,Z7426,(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R (R Z4929 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1946 u40 40),(R Z5836 u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u117 Z2782 117),Z6790,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z225,(R (R Z4050 u15 15) u79 79),(R (R Z7556 u40 40) u64 64),Z225⟩,⟨(R Z1176 u95 95),(R (R (R Z5048 u15 15) u79 79) u124 124),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2180 106),Z6126,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2938 121),Z6979,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4198,(R (R Z7699 u40 40) u95 95),(R Z518 u15 15)⟩,⟨(R Z1392 u95 95),Z5213,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u48 Z2350 48),Z6382,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3237,(R Z7122 u40 40),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4544 u103 103) u124 124),(R Z7833 u40 40),(R u78 Z701 78)⟩,⟨(R u65 Z1692 65),(R Z5540 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,(R Z6574 u95 95),Z2663,Z2663⟩,⟨Z3498,(R Z7248 u95 95),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3787,(R Z7452 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4964 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1969,Z5914,Z1969,Z1969⟩,⟨(R u53 Z2822 53),(R Z6842 u40 40),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4079 u15 15) u79 79) u103 103),(R (R Z7599 u40 40) u95 95),(R Z303 u15 15)⟩,⟨Z1212,Z5069,Z1212,Z1212⟩,⟨Z2209,Z6202,Z2209,Z2209⟩,⟨(R u57 Z3000 57),(R Z7022 u40 40),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4326 u103 103),(R Z7742 u40 40),(R u4 Z563 4)⟩,⟨Z1473,(R Z5266 u103 103),Z1473,Z1473⟩,⟨(R u48 Z2404 48),Z6442,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3325,Z7156,Z3325,Z3325⟩⟩,⟨⟨Z859,Z4634,Z859,Z859⟩,⟨Z1770,Z5586,Z1770,Z1770⟩,⟨Z2684,Z6638,Z2684,Z2684⟩,⟨Z3563,Z7275,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3833,(R Z7477 u40 40),(R u4 Z157 4)⟩,⟨Z1105,(R (R Z4997 u15 15) u79 79),Z1105,Z1105⟩,⟨Z2068,Z6010,Z2068,Z2068⟩,⟨Z2899,(R Z6882 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4110 u15 15) u79 79) u124 124),(R Z7642 u64 64),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),(R Z5132 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2238,Z6274,Z2238,Z2238⟩,⟨Z3061,(R Z7044 u95 95),Z3061,Z3061⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4408,(R (R Z7770 u40 40) u95 95),(R (R Z620 u14 14) u15 15)⟩,⟨Z1535,Z5430,Z1535,Z1535⟩,⟨(R u48 Z2461 48),(R Z6491 u64 64),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3380,Z7190,Z3380,Z3380⟩⟩,⟨⟨Z942,Z4702,Z942,Z942⟩,⟨(R u4 Z1827 4),Z5703,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2727 53),(R Z6685 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3611,Z7335,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3683,Z7401,(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R (R Z4913 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),Z5795,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,(R Z6747 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z181 1),Z3879,(R Z7525 u40 40),(R u1 Z181 1)⟩,⟨Z1135,(R (R (R Z5030 u15 15) u79 79) u114 114),Z1135,Z1135⟩,⟨(R u121 Z2128 121),Z6086,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2926 57),(R Z6945 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4166 u114 114),(R Z7676 u40 40),(R u65 Z428 65)⟩,⟨Z1364,(R Z5181 u114 114),Z1364,Z1364⟩,⟨Z2319,(R Z6348 u64 64),Z2319,Z2319⟩,⟨Z3195,Z7093,Z3195,Z3195⟩⟩,⟨⟨(R u78 Z689 78),Z4512,Z7812,(R u78 Z689 78)⟩,⟨(R u96 Z1650 96),Z5505,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2634,Z6550,Z2634,Z2634⟩,⟨Z3445,Z7225,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z7432,Z35⟩,⟨Z1018,(R (R (R Z4934 u15 15) u79 79) u124 124),Z1018,Z1018⟩,⟨(R Z1950 u40 40),(R Z5856 u114 114),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u117 Z2789 117),Z6796,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z251,(R (R Z4056 u15 15) u79 79),(R Z7565 u64 64),Z251⟩,⟨(R Z1180 u95 95),(R (R Z5052 u15 15) u79 79),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2184 106),Z6142,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2943 121),(R Z6991 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4224,(R Z7719 u40 40),(R Z541 u79 79)⟩,⟨(R u26 Z1409 26),Z5221,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u106 Z2379 106),Z6394,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3259 u95 95),(R Z7131 u40 40),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨Z758,Z4590,(R Z7837 u40 40),Z758⟩,⟨Z1712,Z5558,Z1712,Z1712⟩,⟨Z2668,(R Z6594 u95 95),Z2668,Z2668⟩,⟨Z3505,Z7252,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3799,(R Z7457 u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1070,(R (R Z4970 u15 15) u79 79),Z1070,Z1070⟩,⟨Z1974,Z5966,Z1974,Z1974⟩,⟨(R u117 Z2843 117),(R (R Z6850 u40 40) u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4091 u15 15) u79 79),(R Z7606 u40 40),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1219 96),Z5088,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2220,Z6218,Z2220,Z2220⟩,⟨(R u57 Z3010 57),(R (R Z7026 u40 40) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4362,(R Z7754 u40 40),(R u68 Z577 68)⟩,⟨(R Z1497 u95 95),Z5291,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2412,Z6454,Z2412,Z2412⟩,⟨Z3341,(R Z7161 u40 40),Z3341,Z3341⟩⟩,⟨⟨Z887,Z4642,Z887,Z887⟩,⟨Z1788,Z5678,Z1788,Z1788⟩,⟨Z2698,(R Z6654 u40 40),Z2698,Z2698⟩,⟨Z3575,(R Z7281 u40 40),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3840,Z7484,(R u68 Z162 68)⟩,⟨Z1116,(R (R Z5001 u15 15) u79 79),Z1116,Z1116⟩,⟨(R Z2079 u103 103),Z6022,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2903,(R Z6900 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4114 u15 15) u79 79),Z7650,(R u68 Z373 68)⟩,⟨(R u26 Z1299 26),(R Z5140 u103 103),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2242,Z6294,Z2242,Z2242⟩,⟨(R Z3075 u64 64),Z7050,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4472 u103 103),(R (R Z7784 u40 40) u95 95),(R u78 Z631 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5453,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R (R u48 (R Z2479 u40 40) 48) u64 64),(R Z6498 u95 95),(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R u48 (R Z2479 u40 40) 48) u64 64)⟩,⟨Z3386,(R Z7196 u40 40),Z3386,Z3386⟩⟩,⟨⟨Z948,Z4714,Z948,Z948⟩,⟨(R u4 Z1838 4),(R Z5723 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),(R Z6698 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3633,(R Z7352 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,Z7409,(R u65 Z23 65)⟩,⟨(R u4 Z989 4),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),(R Z5815 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2757 53),Z6761,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3883,(R (R Z7533 u40 40) u95 95),(R u65 Z206 65)⟩,⟨Z1151,(R (R Z5034 u15 15) u79 79),Z1151,Z1151⟩,⟨(R u106 Z2171 106),(R Z6099 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2930 121),Z6964,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z440,Z4172,(R Z7681 u64 64),Z440⟩,⟨Z1375,Z5185,Z1375,Z1375⟩,⟨Z2330,Z6361,Z2330,Z2330⟩,⟨Z3207,(R Z7101 u40 40),Z3207,Z3207⟩⟩,⟨⟨(R u78 Z693 78),(R Z4524 u103 103),(R Z7820 u40 40),(R u78 Z693 78)⟩,⟨(R u96 (R Z1654 u95 95) 96),(R Z5526 u114 114),(R u96 (R Z1654 u95 95) 96),(R u96 (R Z1654 u95 95) 96)⟩,⟨Z2645,Z6558,Z2645,Z2645⟩,⟨Z3471,(R Z7232 u40 40),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3763,(R Z7438 u40 40),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z4954 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1957,(R (R Z5861 u114 114) u124 124),Z1957,Z1957⟩,⟨(R u53 Z2808 53),(R Z6805 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4067 u15 15) u79 79),Z7575,(R u78 Z262 78)⟩,⟨Z1189,(R (R Z5056 u15 15) u79 79),Z1189,Z1189⟩,⟨(R u106 Z2188 106),(R Z6166 u64 64),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2947 57),(R (R Z7003 u40 40) u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z546,Z4238,(R Z7726 u64 64),Z546⟩,⟨(R u96 Z1426 96),Z5250,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u78 Z2384 78),Z6409,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u96 Z3294 96),(R Z7136 u64 64),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨Z811,Z4608,(R (R Z7841 u40 40) u64 64),Z811⟩,⟨Z1735,Z5564,Z1735,Z1735⟩,⟨Z2672,Z6610,Z2672,Z2672⟩,⟨Z3531,(R Z7256 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3806,Z7461,(R u4 Z146 4)⟩,⟨Z1087,(R (R Z4975 u15 15) u79 79),Z1087,Z1087⟩,⟨Z1995,Z5982,Z1995,Z1995⟩,⟨Z2859,(R Z6871 u40 40),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4101 u15 15) u79 79),(R Z7621 u40 40),(R u4 Z335 4)⟩,⟨(R u96 Z1228 96),Z5101,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2225,(R Z6230 u64 64),Z2225,Z2225⟩,⟨(R u57 Z3014 57),(R Z7035 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4374,(R (R Z7758 u40 40) u64 64),(R u68 Z586 68)⟩,⟨(R u26 Z1505 26),(R Z5302 u114 114),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2439,(R Z6470 u40 40),Z2439,Z2439⟩,⟨Z3355,(R Z7171 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R Z4676 u114 114),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1805,(R Z5684 u124 124),Z1805,Z1805⟩,⟨(R Z2715 u114 114),(R Z6664 u40 40),(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3591,(R Z7289 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3860,(R Z7495 u40 40),(R u68 Z166 68)⟩,⟨Z1122,(R (R (R Z5007 u15 15) u79 79) u103 103),Z1122,Z1122⟩,⟨Z2083,Z6042,Z2083,Z2083⟩,⟨Z2907,Z6910,Z2907,Z2907⟩⟩,⟨⟨Z384,(R (R Z4118 u15 15) u79 79),(R Z7657 u95 95),Z384⟩,⟨(R u26 Z1305 26),Z5160,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u48 Z2259 48),Z6306,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7066,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4490 u114 114),(R Z7788 u95 95),(R u78 Z635 78)⟩,⟨Z1568,Z5477,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6518,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3415,(R Z7201 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z958,(R Z4725 u124 124),Z958,Z958⟩,⟨(R u68 Z1854 68),(R Z5730 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2739 117),(R Z6706 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3641,(R (R Z7364 u40 40) u95 95),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R (R Z7387 u40 40) u64 64),(R u1 Z9 1)⟩,⟨Z968,Z4732,Z968,Z968⟩,⟨(R u68 Z1863 68),(R (R Z5750 u103 103) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2744 117),(R Z6725 u40 40),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3868,Z7510,(R u68 Z171 68)⟩,⟨Z1127,(R (R Z5021 u15 15) u79 79),Z1127,Z1127⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6061,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2914 57),(R Z6931 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4134,(R Z7666 u64 64),(R u1 Z401 1)⟩,⟨Z1341,(R Z5166 u114 114),Z1341,Z1341⟩,⟨(R (R Z2293 u112 112) u124 124),Z6322,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3158,(R Z7076 u40 40),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z682 78),Z4500,(R (R Z7795 u64 64) u95 95),(R u78 Z682 78)⟩,⟨(R u96 Z1643 96),Z5487,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2576,(R Z6534 u95 95),Z2576,Z2576⟩,⟨Z3424,(R Z7209 u40 40),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R Z7417 u40 40),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R (R Z4925 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1942,Z5831,Z1942,Z1942⟩,⟨(R u53 Z2762 53),Z6785,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3938,(R Z7553 u40 40),(R u65 Z214 65)⟩,⟨Z1165,(R (R (R Z5045 u15 15) u79 79) u114 114),Z1165,Z1165⟩,⟨(R u106 Z2177 106),Z6114,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2935 121),Z6974,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4182,(R Z7691 u40 40),(R Z514 u15 15)⟩,⟨(R Z1389 u95 95),Z5192,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2346,(R Z6377 u40 40),Z2346,Z2346⟩,⟨(R Z3233 u64 64),Z7116,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4538 u103 103),Z7827,(R u78 Z698 78)⟩,⟨Z1659,(R Z5534 u103 103),Z1659,Z1659⟩,⟨Z2660,(R Z6566 u64 64),Z2660,Z2660⟩,⟨Z3493,(R Z7242 u40 40),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3783,Z7449,Z88⟩,⟨(R u117 Z1058 117),(R (R Z4961 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1965,(R Z5867 u124 124),Z1965,Z1965⟩,⟨(R u53 Z2819 53),(R Z6828 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z277,(R (R Z4076 u15 15) u79 79),(R Z7587 u64 64),Z277⟩,⟨(R Z1207 u32 32),Z5064,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2198,Z6193,Z2198,Z2198⟩,⟨(R u57 (R u26 Z2955 26) 57),(R Z7015 u64 64),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4252,(R (R Z7735 u40 40) u95 95),(R u4 Z557 4)⟩,⟨Z1470,(R (R Z5262 u103 103) u114 114),Z1470,Z1470⟩,⟨Z2401,Z6430,Z2401,Z2401⟩,⟨Z3319,Z7150,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z849 65),(R Z4628 u114 114),Z7849,(R u65 Z849 65)⟩,⟨(R u106 Z1743 106),(R Z5576 u114 114),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2680,(R Z6626 u64 64),Z2680,Z2680⟩,⟨Z3547,(R Z7266 u40 40),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3829,(R Z7474 u40 40),(R u4 Z154 4)⟩,⟨Z1098,(R (R Z4993 u15 15) u79 79),Z1098,Z1098⟩,⟨(R Z2001 u40 40),Z5998,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2894,(R Z6877 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4107 u15 15) u79 79),(R Z7632 u64 64),(R u4 Z351 4)⟩,⟨(R u121 Z1274 121),(R Z5112 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2235,Z6253,Z2235,Z2235⟩,⟨(R u121 Z3039 121),Z7041,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z595,(R Z4398 u114 114),(R Z7765 u64 64),Z595⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5312,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z6486,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3375,Z7186,Z3375,Z3375⟩⟩,⟨⟨Z938,(R Z4686 u114 114),Z938,Z938⟩,⟨(R Z1817 u103 103),(R Z5697 u114 114),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2724 53),Z6674,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3606,Z7305,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,Z7398,(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R (R Z4909 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),Z5792,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2749 117),Z6738,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z175,Z3876,Z7520,Z175⟩,⟨Z1131,(R (R (R Z5026 u15 15) u79 79) u124 124),Z1131,Z1131⟩,⟨(R u121 Z2121 121),(R Z6077 u40 40),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2920 57),Z6938,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4156,(R Z7673 u40 40),(R u65 Z418 65)⟩,⟨Z1349,Z5171,Z1349,Z1349⟩,⟨Z2313,Z6338,Z2313,Z2313⟩,⟨(R Z3181 u64 64),Z7087,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4504 u124 124),(R Z7805 u40 40),(R u78 Z686 78)⟩,⟨(R u96 Z1647 96),(R Z5498 u114 114),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2613,(R Z6545 u40 40),Z2613,Z2613⟩,⟨Z3430,Z7220,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R Z7428 u40 40),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4931 u15 15) u79 79) u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1947 u40 40),Z5837,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u117 Z2783 117),Z6791,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z228,(R (R Z4052 u15 15) u79 79),Z7558,Z228⟩,⟨(R Z1177 u95 95),(R (R Z5049 u15 15) u79 79),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2181 106),Z6129,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2939 121),Z6980,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z529,Z4206,(R (R Z7704 u64 64) u95 95),Z529⟩,⟨(R Z1393 u95 95),Z5217,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u48 Z2351 48),Z6386,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3243,Z7124,Z3243,Z3243⟩⟩,⟨⟨(R u78 Z702 78),(R Z4546 u103 103),(R Z7834 u40 40),(R u78 Z702 78)⟩,⟨(R u65 Z1698 65),(R Z5541 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R (R Z6577 u40 40) u95 95),Z2665,Z2665⟩,⟨Z3500,Z7249,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3789,(R Z7453 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z4965 u15 15) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1971,Z5954,Z1971,Z1971⟩,⟨(R u117 Z2833 117),Z6843,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z304,(R (R (R Z4080 u15 15) u79 79) u103 103),(R Z7601 u95 95),Z304⟩,⟨(R u96 Z1213 96),(R Z5070 u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2210,Z6206,Z2210,Z2210⟩,⟨(R u57 Z3001 57),(R Z7023 u40 40),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4352,(R Z7747 u64 64),(R u4 Z564 4)⟩,⟨Z1490,Z5288,Z1490,Z1490⟩,⟨(R u48 Z2406 48),(R Z6446 u64 64),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3327,(R Z7157 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z864,Z4636,Z864,Z864⟩,⟨Z1777,(R Z5659 u103 103),Z1777,Z1777⟩,⟨Z2689,Z6642,Z2689,Z2689⟩,⟨Z3566,(R Z7277 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3835,(R (R Z7478 u40 40) u64 64),(R u4 Z158 4)⟩,⟨Z1108,(R (R Z4998 u15 15) u79 79),Z1108,Z1108⟩,⟨Z2072,Z6014,Z2072,Z2072⟩,⟨Z2900,(R Z6883 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4111 u15 15) u79 79) u124 124),(R Z7646 u40 40),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),Z5134,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,Z6278,Z2239,Z2239⟩,⟨Z3072,Z7046,Z3072,Z3072⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4412 u124 124),(R Z7773 u95 95),(R (R Z621 u14 14) u15 15)⟩,⟨(R u78 Z1536 78),(R Z5448 u114 114),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 Z2467 48),(R Z6492 u64 64),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3382,Z7191,Z3382,Z3382⟩⟩,⟨⟨Z943,Z4704,Z943,Z943⟩,⟨(R u4 Z1828 4),(R Z5705 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),(R Z6686 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3613,(R Z7337 u40 40),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R Z7402 u95 95),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R (R (R Z4915 u15 15) u79 79) u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1905 117),(R Z5802 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2754 53),Z6749,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3880,Z7526,(R u1 Z186 1)⟩,⟨Z1137,(R (R Z5031 u15 15) u79 79),Z1137,Z1137⟩,⟨(R u106 Z2163 106),Z6094,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2927 57),Z6947,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4167 u114 114),(R (R Z7677 u40 40) u64 64),(R u65 Z430 65)⟩,⟨Z1367,(R Z5182 u114 114),Z1367,Z1367⟩,⟨Z2320,Z6350,Z2320,Z2320⟩,⟨Z3200,(R Z7094 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z690 78),(R Z4518 u103 103),(R Z7816 u64 64),(R u78 Z690 78)⟩,⟨(R u96 Z1651 96),(R Z5506 u124 124),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2635,Z6553,Z2635,Z2635⟩,⟨Z3446,(R Z7226 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3760,(R Z7433 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R (R Z4935 u15 15) u79 79),Z1023,Z1023⟩,⟨Z1951,(R Z5858 u114 114),Z1951,Z1951⟩,⟨(R Z2805 u114 114),Z6798,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4063 u15 15) u79 79),(R Z7566 u64 64),(R Z253 u14 14)⟩,⟨(R Z1181 u95 95),(R (R Z5053 u15 15) u79 79),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2185 106),(R Z6146 u40 40),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2944 121),(R Z6995 u40 40),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z543,(R Z4230 u114 114),(R Z7720 u40 40),Z543⟩,⟨(R u26 Z1410 26),(R Z5229 u114 114),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u106 Z2380 106),(R Z6398 u64 64),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3260 u95 95),Z7132,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4592,(R Z7838 u40 40),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1718,(R Z5560 u114 114),Z1718,Z1718⟩,⟨Z2669,(R (R Z6598 u64 64) u95 95),Z2669,Z2669⟩,⟨Z3506,Z7253,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3800,(R Z7458 u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,(R (R Z4971 u15 15) u79 79),Z1076,Z1076⟩,⟨Z1975,Z5970,Z1975,Z1975⟩,⟨(R u117 Z2845 117),(R Z6853 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z4092 u15 15) u79 79),(R Z7618 u40 40),(R (R Z332 u79 79) u103 103)⟩,⟨(R u96 Z1222 96),Z5094,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2221,Z6222,Z2221,Z2221⟩,⟨(R u57 Z3011 57),(R Z7030 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4365,(R Z7755 u40 40),(R u68 Z580 68)⟩,⟨Z1498,(R Z5298 u114 114),Z1498,Z1498⟩,⟨Z2413,(R Z6458 u95 95),Z2413,Z2413⟩,⟨Z3351,(R (R Z7162 u40 40) u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z911 u90 90),Z4644,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1789,Z5679,Z1789,Z1789⟩,⟨Z2699,(R Z6658 u40 40),Z2699,Z2699⟩,⟨Z3585,(R (R Z7282 u40 40) u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3854,(R Z7485 u64 64),(R u68 Z163 68)⟩,⟨Z1118,(R (R (R Z5003 u15 15) u79 79) u103 103),Z1118,Z1118⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6026 u64 64),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨Z2904,Z6902,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4115 u15 15) u79 79),(R Z7651 u64 64),(R u68 Z377 68)⟩,⟨(R u26 Z1300 26),(R Z5146 u103 103),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u48 Z2247 48),Z6298,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7051,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4478,(R (R Z7785 u40 40) u95 95),(R u78 Z632 78)⟩,⟨(R u78 Z1546 78),(R Z5463 u103 103),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R u48 (R Z2480 u40 40) 48) u64 64),Z6502,(R (R u48 (R Z2480 u40 40) 48) u64 64),(R (R u48 (R Z2480 u40 40) 48) u64 64)⟩,⟨Z3388,Z7197,Z3388,Z3388⟩⟩,⟨⟨Z950,Z4716,Z950,Z950⟩,⟨(R u68 Z1848 68),(R Z5724 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),(R Z6700 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3635,Z7359,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,(R Z7410 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R (R Z4919 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1919 u103 103),Z5816,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2758 53),Z6762,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3884,(R Z7536 u95 95),(R u65 Z207 65)⟩,⟨Z1155,(R (R Z5035 u15 15) u79 79),Z1155,Z1155⟩,⟨(R u106 Z2173 106),(R Z6100 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2931 121),(R Z6965 u40 40),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4174,Z7682,(R (R Z462 u14 14) u42 42)⟩,⟨Z1377,Z5186,Z1377,Z1377⟩,⟨Z2336,Z6362,Z2336,Z2336⟩,⟨Z3208,(R Z7106 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4530 u103 103) u114 114),(R Z7821 u40 40),(R u78 Z694 78)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5528,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2647,Z6560,Z2647,Z2647⟩,⟨Z3472,Z7235,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3775,Z7442,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1036 53),(R (R (R Z4955 u15 15) u79 79) u103 103),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1961,(R Z5862 u114 114),Z1961,Z1961⟩,⟨(R u53 Z2809 53),Z6821,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4068 u15 15) u79 79),Z7576,(R u78 Z263 78)⟩,⟨Z1192,Z5058,Z1192,Z1192⟩,⟨Z2189,Z6174,Z2189,Z2189⟩,⟨(R u57 Z2948 57),(R Z7005 u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4240,Z7727,(R u4 Z548 4)⟩,⟨(R (R Z1444 u90 90) u124 124),(R Z5252 u114 114),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨(R u106 Z2391 106),(R Z6414 u95 95),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u96 Z3299 96),(R (R Z7139 u40 40) u95 95),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4612 u124 124),(R (R Z7842 u40 40) u64 64),(R u1 Z814 1)⟩,⟨(R Z1736 u42 42),Z5565,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2673,Z6614,Z2673,Z2673⟩,⟨Z3534,(R (R Z7259 u40 40) u95 95),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3823,(R Z7462 u40 40),(R u4 Z149 4)⟩,⟨Z1088,(R (R (R Z4976 u15 15) u79 79) u124 124),Z1088,Z1088⟩,⟨Z1996,Z5986,Z1996,Z1996⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z6872 u40 40),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4103 u15 15) u79 79),(R (R Z7622 u40 40) u64 64),(R u4 Z339 4)⟩,⟨Z1231,Z5103,Z1231,Z1231⟩,⟨Z2228,Z6234,Z2228,Z2228⟩,⟨(R u57 Z3015 57),(R Z7036 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4378 u103 103),Z7759,(R u68 Z587 68)⟩,⟨(R u26 Z1507 26),Z5305,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6471 u40 40),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3357,(R Z7172 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z917,(R Z4678 u114 114),Z917,Z917⟩,⟨(R Z1813 u103 103),(R Z5693 u114 114),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z6666 u40 40),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3593,Z7290,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3861,Z7501,(R u68 Z167 68)⟩,⟨Z1123,(R (R (R Z5008 u15 15) u79 79) u103 103),Z1123,Z1123⟩,⟨(R u57 Z2095 57),Z6046,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2908,(R Z6911 u40 40),Z2908,Z2908⟩⟩,⟨⟨Z387,(R (R Z4119 u15 15) u79 79),(R (R Z7659 u64 64) u95 95),Z387⟩,⟨(R u26 Z1308 26),Z5161,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u48 Z2261 48),Z6309,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7068,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4492 u114 114),(R (R Z7790 u64 64) u95 95),(R Z651 u79 79)⟩,⟨Z1571,(R Z5478 u124 124),Z1571,Z1571⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6522,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3417,Z7202,Z3417,Z3417⟩⟩,⟨⟨Z961,(R Z4726 u124 124),Z961,Z961⟩,⟨(R u68 Z1857 68),(R Z5731 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),(R Z6708 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3642,(R Z7368 u95 95),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3671,(R Z7391 u64 64),(R u1 Z11 1)⟩,⟨Z969,(R (R Z4904 u15 15) u79 79),Z969,Z969⟩,⟨(R u68 Z1864 68),(R (R Z5751 u103 103) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2745 117),(R Z6730 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3873,(R Z7511 u64 64),(R u68 Z172 68)⟩,⟨Z1128,(R (R (R Z5023 u15 15) u79 79) u114 114),Z1128,Z1128⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6062,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2916 57),Z6932,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4142,(R Z7667 u40 40),(R u1 Z402 1)⟩,⟨Z1343,Z5168,Z1343,Z1343⟩,⟨Z2295,(R Z6326 u40 40),Z2295,Z2295⟩,⟨Z3175,Z7077,Z3175,Z3175⟩⟩,⟨⟨(R u78 Z683 78),(R Z4501 u124 124),(R (R Z7796 u64 64) u95 95),(R u78 Z683 78)⟩,⟨(R u96 Z1644 96),(R Z5494 u114 114),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2581,Z6537,Z2581,Z2581⟩,⟨Z3425,Z7212,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,Z7421,(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z4926 u15 15) u79 79) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1944,Z5834,Z1944,Z1944⟩,⟨(R u53 Z2763 53),(R Z6787 u40 40),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3967,(R Z7554 u40 40),(R u65 Z218 65)⟩,⟨Z1167,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1167,Z1167⟩,⟨(R u106 Z2178 106),Z6118,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2936 121),(R Z6976 u40 40),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4183,Z7693,(R Z515 u15 15)⟩,⟨(R Z1390 u95 95),Z5208,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2347,(R Z6378 u40 40),Z2347,Z2347⟩,⟨(R Z3234 u64 64),(R Z7117 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4540 u103 103),(R Z7829 u64 64),(R u78 Z699 78)⟩,⟨(R u1 Z1663 1),(R Z5538 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,(R Z6568 u64 64),Z2661,Z2661⟩,⟨Z3495,Z7246,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3784,Z7450,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z4962 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1966,Z5868,Z1966,Z1966⟩,⟨(R u53 Z2820 53),(R Z6833 u40 40),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z281,(R (R (R Z4077 u15 15) u79 79) u103 103),(R Z7591 u40 40),Z281⟩,⟨(R Z1208 u32 32),Z5065,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2204,Z6194,Z2204,Z2204⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7016 u40 40),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4313,(R Z7738 u95 95),(R u4 Z560 4)⟩,⟨Z1471,(R Z5263 u103 103),Z1471,Z1471⟩,⟨(R u48 Z2402 48),Z6434,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3321,(R Z7151 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z851 65),Z4630,(R Z7850 u64 64),(R u65 Z851 65)⟩,⟨(R Z1761 u114 114),(R Z5584 u124 124),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2681,(R Z6630 u40 40),Z2681,Z2681⟩,⟨Z3548,Z7269,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3830,(R Z7475 u40 40),(R u4 Z155 4)⟩,⟨Z1101,(R (R Z4994 u15 15) u79 79),Z1101,Z1101⟩,⟨(R Z2002 u40 40),Z6002,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2895,Z6878,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4108 u15 15) u79 79),(R Z7637 u40 40),(R u68 Z361 68)⟩,⟨(R u121 Z1276 121),Z5114,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2236,Z6262,Z2236,Z2236⟩,⟨(R u121 Z3040 121),Z7042,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z599,Z4404,(R Z7767 u64 64),Z599⟩,⟨(R u96 Z1530 96),(R Z5425 u114 114),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u48 Z2455 48),(R Z6489 u64 64),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3376,Z7188,Z3376,Z3376⟩⟩,⟨⟨Z940,Z4696,Z940,Z940⟩,⟨Z1818,Z5698,Z1818,Z1818⟩,⟨(R u53 Z2725 53),Z6678,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3609,(R Z7314 u40 40),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3680,Z7399,(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R (R (R Z4910 u15 15) u79 79) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),(R Z5793 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2751 117),Z6740,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3877,(R Z7521 u64 64),(R u1 Z176 1)⟩,⟨Z1132,(R (R Z5027 u15 15) u79 79),Z1132,Z1132⟩,⟨(R u121 Z2125 121),(R Z6078 u40 40),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),(R Z6940 u40 40),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4158,(R Z7674 u40 40),(R u65 Z424 65)⟩,⟨Z1358,(R Z5179 u114 114),Z1358,Z1358⟩,⟨Z2316,Z6342,Z2316,Z2316⟩,⟨(R Z3182 u64 64),(R Z7089 u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4506,(R Z7806 u40 40),(R u78 Z687 78)⟩,⟨(R u96 Z1648 96),(R Z5500 u124 124),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2623,(R Z6546 u40 40),Z2623,Z2623⟩,⟨Z3441,(R Z7221 u40 40),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,Z7430,(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R (R Z4932 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1948 u40 40),(R (R Z5854 u114 114) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2787 117),(R Z6792 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4053 u15 15) u79 79),Z7561,(R Z249 u14 14)⟩,⟨Z1178,(R (R Z5050 u15 15) u79 79),Z1178,Z1178⟩,⟨(R u106 Z2182 106),Z6130,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2940 121),(R Z6981 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z535,(R Z4210 u103 103),(R Z7706 u40 40),Z535⟩,⟨Z1394,(R Z5219 u124 124),Z1394,Z1394⟩,⟨Z2356,Z6390,Z2356,Z2356⟩,⟨Z3245,Z7126,Z3245,Z3245⟩⟩,⟨⟨(R u78 Z703 78),(R Z4548 u103 103),(R Z7835 u40 40),(R u78 Z703 78)⟩,⟨(R u65 Z1700 65),Z5551,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,(R (R Z6578 u40 40) u95 95),Z2666,Z2666⟩,⟨Z3501,Z7250,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3793,(R (R Z7455 u40 40) u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4967 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1972,Z5958,Z1972,Z1972⟩,⟨(R u117 Z2834 117),Z6845,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z310,(R (R Z4088 u15 15) u79 79),(R Z7602 u95 95),Z310⟩,⟨(R u96 Z1216 96),Z5071,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2216,(R Z6210 u40 40),Z2216,Z2216⟩,⟨(R u57 Z3002 57),(R Z7024 u40 40),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4354,(R Z7748 u40 40),(R u4 Z566 4)⟩,⟨(R Z1495 u95 95),(R Z5289 u124 124),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u48 Z2407 48),Z6450,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3331,(R Z7159 u40 40),Z3331,Z3331⟩⟩,⟨⟨(R u26 Z879 26),(R Z4638 u124 124),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1782,(R (R Z5660 u103 103) u124 124),Z1782,Z1782⟩,⟨Z2690,Z6646,Z2690,Z2690⟩,⟨Z3568,(R Z7279 u40 40),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3837,(R Z7482 u64 64),(R u68 Z160 68)⟩,⟨Z1113,(R (R (R Z4999 u15 15) u79 79) u124 124),Z1113,Z1113⟩,⟨(R (R Z2077 u103 103) u112 112),Z6018,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2901,Z6893,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4112 u15 15) u79 79) u124 124),Z7647,(R u68 Z371 68)⟩,⟨(R Z1282 u90 90),(R Z5135 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2240,Z6286,Z2240,Z2240⟩,⟨(R Z3073 u64 64),(R Z7047 u40 40),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4414,(R (R Z7782 u40 40) u95 95),(R (R Z622 u14 14) u15 15)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5450,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R (R u48 (R Z2475 u40 40) 48) u64 64),Z6493,(R (R u48 (R Z2475 u40 40) 48) u64 64),(R (R u48 (R Z2475 u40 40) 48) u64 64)⟩,⟨Z3384,Z7192,Z3384,Z3384⟩⟩,⟨⟨Z944,Z4706,Z944,Z944⟩,⟨(R u4 Z1833 4),(R Z5706 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),Z6690,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3620,(R Z7342 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3706,(R Z7405 u40 40),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R (R Z4916 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),(R Z5806 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),Z6754,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3881,Z7527,(R u1 Z192 1)⟩,⟨Z1143,(R (R Z5032 u15 15) u79 79),Z1143,Z1143⟩,⟨(R u106 Z2164 106),(R Z6097 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2928 57),(R Z6953 u40 40),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4170,Z7678,(R u65 Z431 65)⟩,⟨Z1369,Z5183,Z1369,Z1369⟩,⟨Z2321,Z6354,Z2321,Z2321⟩,⟨Z3205,Z7096,Z3205,Z3205⟩⟩,⟨⟨(R u78 Z691 78),(R Z4520 u103 103),(R Z7818 u40 40),(R u78 Z691 78)⟩,⟨(R u96 Z1652 96),(R Z5507 u124 124),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2637,Z6554,Z2637,Z2637⟩,⟨Z3469,Z7227,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3761,Z7434,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4936 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1952,(R Z5859 u114 114),Z1952,Z1952⟩,⟨Z2806,(R Z6800 u40 40),Z2806,Z2806⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4064 u15 15) u79 79),Z7567,(R Z254 u14 14)⟩,⟨Z1182,(R (R (R Z5054 u15 15) u79 79) u124 124),Z1182,Z1182⟩,⟨(R u106 Z2186 106),Z6158,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2945 121),Z6998,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4234,(R Z7721 u40 40),(R Z544 u79 79)⟩,⟨(R Z1419 u32 32),Z5233,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6402,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R Z3261 u95 95),Z7133,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4600 u114 114),(R (R Z7839 u40 40) u64 64),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1724,Z5562,Z1724,Z1724⟩,⟨Z2670,Z6602,Z2670,Z2670⟩,⟨Z3527,Z7254,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3801,(R Z7459 u95 95),(R u4 Z144 4)⟩,⟨Z1079,(R (R (R Z4973 u15 15) u79 79) u114 114),Z1079,Z1079⟩,⟨Z1976,Z5974,Z1976,Z1976⟩,⟨(R u117 Z2847 117),(R Z6857 u40 40),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R (R Z4098 u15 15) u79 79) u114 114),(R Z7619 u40 40),(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1223 96),(R Z5099 u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2222,Z6224,Z2222,Z2222⟩,⟨(R u57 Z3012 57),Z7031,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4367,(R Z7756 u40 40),(R u68 Z581 68)⟩,⟨(R Z1499 u95 95),(R (R Z5300 u114 114) u124 124),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2415,Z6462,Z2415,Z2415⟩,⟨Z3352,Z7167,Z3352,Z3352⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z4648,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1790,(R Z5681 u114 114),Z1790,Z1790⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z6661 u40 40),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3586,(R Z7286 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3858,(R Z7487 u64 64),(R u68 Z164 68)⟩,⟨Z1119,(R (R (R Z5004 u15 15) u79 79) u103 103),Z1119,Z1119⟩,⟨(R (R Z2081 u103 103) u112 112),Z6030,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨Z2905,Z6904,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4116 u15 15) u79 79),(R (R Z7654 u40 40) u95 95),(R u68 Z378 68)⟩,⟨(R u26 Z1302 26),(R Z5147 u103 103),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u48 Z2248 48),Z6302,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7056,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4482,(R (R (R Z7786 u40 40) u64 64) u95 95),(R u78 Z633 78)⟩,⟨Z1564,Z5473,Z1564,Z1564⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6510 u40 40),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3412,Z7199,Z3412,Z3412⟩⟩,⟨⟨Z954,(R Z4722 u124 124),Z954,Z954⟩,⟨(R u68 Z1851 68),(R (R Z5726 u103 103) u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),Z6702,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3637,(R Z7361 u64 64),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3727,Z7411,(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R (R Z4920 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,(R Z5823 u114 114),Z1924,Z1924⟩,⟨(R u53 Z2759 53),(R Z6763 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3885,(R (R Z7538 u64 64) u95 95),(R u65 Z208 65)⟩,⟨Z1156,(R (R (R Z5042 u15 15) u79 79) u114 114),Z1156,Z1156⟩,⟨(R u106 Z2174 106),Z6102,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2932 121),Z6967,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4175,(R Z7684 u64 64),(R u78 Z467 78)⟩,⟨Z1381,Z5188,Z1381,Z1381⟩,⟨Z2342,(R Z6366 u95 95),Z2342,Z2342⟩,⟨Z3209,Z7107,Z3209,Z3209⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4532 u103 103) u114 114),(R (R Z7822 u40 40) u64 64),(R u78 Z695 78)⟩,⟨(R u96 (R Z1656 u95 95) 96),(R Z5529 u124 124),(R u96 (R Z1656 u95 95) 96),(R u96 (R Z1656 u95 95) 96)⟩,⟨Z2649,Z6561,Z2649,Z2649⟩,⟨Z3488,Z7236,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3776,(R Z7443 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4957 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1962,(R Z5863 u124 124),Z1962,Z1962⟩,⟨(R u53 Z2810 53),(R Z6823 u40 40),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4073 u15 15) u79 79),(R Z7577 u64 64),(R u78 Z268 78)⟩,⟨Z1198,Z5059,Z1198,Z1198⟩,⟨Z2191,Z6178,Z2191,Z2191⟩,⟨(R u57 (R u26 Z2950 26) 57),(R Z7006 u95 95),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4242 u124 124),(R Z7729 u64 64),(R u4 Z551 4)⟩,⟨Z1447,(R Z5255 u124 124),Z1447,Z1447⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6418,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R u96 Z3305 96),(R Z7143 u95 95),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u65 Z840 65),Z4616,Z7843,(R u65 Z840 65)⟩,⟨(R Z1737 u42 42),(R Z5573 u114 114),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2677,Z6618,Z2677,Z2677⟩,⟨Z3540,(R Z7262 u95 95),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3826,Z7466,(R u4 Z150 4)⟩,⟨Z1090,(R (R Z4977 u15 15) u79 79),Z1090,Z1090⟩,⟨(R Z1998 u40 40),Z5989,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2881 u64 64),(R (R Z6873 u40 40) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4104 u15 15) u79 79),(R Z7626 u64 64),(R u4 Z340 4)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5106,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2230,Z6238,Z2230,Z2230⟩,⟨(R u121 Z3036 121),Z7037,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4380 u103 103),Z7760,(R u68 Z589 68)⟩,⟨Z1509,Z5306,Z1509,Z1509⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6474,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3359,Z7178,Z3359,Z3359⟩⟩,⟨⟨Z922,(R Z4680 u114 114),Z922,Z922⟩,⟨(R Z1814 u103 103),(R Z5694 u114 114),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2717 u124 124),(R (R Z6669 u40 40) u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3594,(R Z7291 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3862,Z7502,(R u68 Z168 68)⟩,⟨Z1124,(R (R (R (R Z5009 u15 15) u79 79) u103 103) u124 124),Z1124,Z1124⟩,⟨(R u57 Z2100 57),Z6050,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2909,Z6914,Z2909,Z2909⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4120 u15 15) u79 79),Z7660,(R u1 Z389 1)⟩,⟨(R u26 Z1310 26),(R Z5162 u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2266 u42 42),Z6310,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7070,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4494,(R Z7791 u95 95),(R u78 Z679 78)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5480,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6526,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3418,Z7203,Z3418,Z3418⟩⟩,⟨⟨Z964,(R Z4727 u124 124),Z964,Z964⟩,⟨(R u68 Z1859 68),(R (R Z5742 u103 103) u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),(R Z6710 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3644,(R Z7384 u40 40),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39355 ok39355)
