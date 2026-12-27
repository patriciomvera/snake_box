import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s38086 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359067) (lf 1153022670414479392) (lf 90119)) (node (lf 3825541159) (lf 8412553062806469427246) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 137999446966292) (lf 7047028807) (lf 7047028807)) (node (lf 1958115) (lf 999877188910809102) (lf 1958115) (lf 1958115))) (node (node (lf 1646745) (lf 3383707) (lf 8560118003799113007142) (lf 1646745)) (node (lf 105015240155307) (lf 98963563397172) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728707) (lf 124808529952830) (lf 1728707) (lf 1728707)) (node (lf 2056403) (lf 1044939574134423572) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 1106006) (lf 999900278654992440) (lf 12013756563)) (node (lf 34638441930791) (lf 136353133035596) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332690001999) (lf 1153018271025725452) (lf 53332690001999) (lf 53332690001999)) (node (lf 14020088513050675347548) (lf 7231916392896497319958) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6375563279) (lf 1026940570868416602) (lf 6375563279) (lf 6375563279)) (node (lf 1532085) (lf 1035953265466703950) (lf 1532085) (lf 1532085)) (node (lf 130307497435301) (lf 8559982882616152113166) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195173) (lf 6789194537325686030362) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335431) (lf 3391845) (lf 8560181050895361425440) (lf 1335431)) (node (lf 15637815465) (lf 8265060175009817395246) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 124808529625110) (lf 6107537483) (lf 6107537483)) (node (lf 7315693613) (lf 1044917583901540372) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476885643) (lf 11678048302) (lf 828759094633889840) (lf 11476885643)) (node (lf 8781505959783715618958) (lf 102266795671606) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232641372183) (lf 5534662810227242549260) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147447) (lf 17181573140) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797335) (lf 1089648) (lf 999903577189875774) (lf 2214797335)) (node (lf 135802102669463) (lf 917590) (lf 135802102669463) (lf 135802102669463)) (node (lf 140202833862875) (lf 8560172032700990390284) (lf 140202833862875) (lf 140202833862875)) (node (lf 140203773386943) (lf 7305766419586253045782) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2885984291) (lf 1135033558995271782) (lf 2885984291) (lf 2885984291)) (node (lf 8523341883) (lf 138546787516502) (lf 8523341883) (lf 8523341883)) (node (lf 135805189808295) (lf 936838891976294414) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211569) (lf 8191210137324945391642) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1613957) (lf 3441003) (lf 6494001601647080685604) (lf 1613957)) (node (lf 12550758539) (lf 9298140893534214635566) (lf 12550758539) (lf 12550758539)) (node (lf 12249124504285601103884) (lf 140752723378208) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8523735143) (lf 114359946969108) (lf 8523735143) (lf 8523735143))) (node (node (lf 1171471) (lf 1026919680013271092) (lf 1153030368069730352) (lf 1171471)) (node (lf 1466419) (lf 8412724203990356328502) (lf 1466419) (lf 1466419)) (node (lf 16711885001) (lf 76971988123660) (lf 16711885001) (lf 16711885001)) (node (lf 66528305946681) (lf 693636812161368086) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1269787) (lf 112159112216652) (lf 1153040265150922822) (lf 1269787)) (node (lf 94300641405253634983526424) (lf 139653010145376) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 141302345490649) (lf 738668406630416398) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227907) (lf 1153030366324899862) (lf 3227907) (lf 3227907))) (node (node (lf 99517145063587) (lf 9297996777246626889772) (lf 99517145063587) (lf 99517145063587)) (node (lf 13356277955) (lf 9298276032309361573990) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642313) (lf 8191147080333092323342) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326265) (lf 6789140497428692369440) (lf 3326265) (lf 3326265)))) (node (node (node (lf 598033) (lf 3375481) (lf 936857585150640164) (lf 598033)) (node (lf 15906250925) (lf 12080234548) (lf 15906250925) (lf 15906250925)) (node (lf 12322920488879339945998) (lf 140754334040102) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657386792662138928) (lf 855780690384781332) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10805715087) (lf 12483338298) (lf 8560145035292481929272) (lf 10805715087)) (node (lf 31339638579237) (lf 102262098280506) (lf 31339638579237) (lf 31339638579237)) (node (lf 1126021967331868826) (lf 6789122472035066576908) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153058410315055288) (lf 1153009475603660822) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1319053) (lf 136348368306254) (lf 140753058463836) (lf 1319053)) (node (lf 1531963) (lf 112157702864972) (lf 1531963) (lf 1531963)) (node (lf 811075) (lf 7010438366023221690382) (lf 811075) (lf 811075)) (node (lf 3162383) (lf 6789122479731647971354) (lf 3162383) (lf 3162383))) (node (node (lf 88859811120682653817520134) (lf 8486421102795223040044) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369576645) (lf 140754333827084) (lf 15369576645) (lf 15369576645)) (node (lf 1007725) (lf 936856484162600974) (lf 1007725) (lf 1007725)) (node (lf 3391821) (lf 7231916398394055458848) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155659) (lf 3490139) (lf 7969849211738563002400) (lf 155659)) (node (lf 7046766629) (lf 11677581358) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 124806918242324) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 1153043559927758862) (lf 1859755) (lf 1859755))) (node (node (lf 1006739467) (lf 3506559) (lf 8560145025396877279270) (lf 1006739467)) (node (lf 105015240155279) (lf 8486511179185817124916) (lf 105015240155279) (lf 105015240155279)) (node (lf 14564352197) (lf 124809469624414) (lf 14564352197) (lf 14564352197)) (node (lf 1728691) (lf 1044942872669356052) (lf 1728691) (lf 1728691))) (node (node (lf 10182836929063844724740) (lf 14630838362) (lf 1153043562746331192) (lf 10182836929063844724740)) (node (lf 34638307581975) (lf 14630469710) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338127) (lf 936849886958518284) (lf 6510338127) (lf 6510338127)) (node (lf 14093884496544902529118) (lf 8191147084731138834454) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375858199) (lf 1135026961925505114) (lf 6375858199) (lf 6375858199)) (node (lf 2072763) (lf 1117019159478976590) (lf 2072763) (lf 2072763)) (node (lf 1044961022799544484) (lf 6493974567954688507918) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3162407) (lf 792718202986954778) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3539301) (lf 999913477223727136) (lf 1597579)) (node (lf 3154485291) (lf 981880382318821422) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 124808529657882) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 855768595756695572) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887652990688889487364) (lf 1008901983103090734) (lf 7231979457584931782704) (lf 9887652990688889487364)) (node (lf 62125695688721) (lf 112162400469046) (lf 62125695688721) (lf 62125695688721)) (node (lf 103367511432038939215052822) (lf 936826797213990924) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798679) (lf 140751984590868) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410069) (lf 16644087928) (lf 936857587298123844) (lf 3825410069)) (node (lf 135802505322647) (lf 123159932829786) (lf 135802505322647) (lf 135802505322647)) (node (lf 139653010940122) (lf 972891878117277708) (lf 139653010940122) (lf 139653010940122)) (node (lf 9445881521099197104318) (lf 8560145016600784257046) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11476983971) (lf 1135043454599921784) (lf 11476983971) (lf 11476983971)) (node (lf 8523341871) (lf 8486529214475047567450) (lf 8523341871) (lf 8523341871)) (node (lf 9076843046387410583718) (lf 6494001589552452780046) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424565) (lf 1153030366593335322) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3375473) (lf 936845490522554404) (lf 319495)) (node (lf 26941055131661) (lf 1135002771931398190) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 114360215953444) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 1044923081459761172) (lf 8523735087) (lf 8523735087))) (node (node (lf 783705509597364358) (lf 12214902838) (lf 1044949474571255856) (lf 783705509597364358)) (node (lf 3959873587) (lf 12482887738) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454455960) (lf 6493929530858903093260) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 13872496543863466033208) (lf 6051252714582900473878) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 50031738707987) (lf 112159112429644) (lf 999917878491463768) (lf 50031738707987)) (node (lf 101717107974297) (lf 138553766936676) (lf 101717107974297) (lf 101717107974297)) (node (lf 141302345490593) (lf 882783596853755918) (lf 141302345490593) (lf 141302345490593)) (node (lf 3547567) (lf 1044949472826425366) (lf 3547567) (lf 3547567))) (node (node (lf 125905692598437) (lf 119858310889516) (lf 125905692598437) (lf 125905692598437)) (node (lf 14161600707) (lf 1022399588180606988) (lf 14161600707) (lf 14161600707)) (node (lf 136904835915977) (lf 7305739393590442262542) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473723) (lf 936838893184253984) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1187975) (lf 3473785) (lf 114360215896100) (lf 1187975)) (node (lf 8707655931444491223180) (lf 125356405981236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556881) (lf 140752723509296) (lf 123709085556881) (lf 123709085556881)) (node (lf 958547) (lf 972874282441244692) (lf 958547) (lf 958547))) (node (node (lf 11879456909) (lf 1008908580038639674) (lf 1153029269094957112) (lf 11879456909)) (node (lf 64325255864341) (lf 1026922977138868282) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555817037) (lf 936836692818788364) (lf 53332555817037) (lf 53332555817037)) (node (lf 1040507) (lf 738672808435154966) (lf 1040507) (lf 1040507))) (node (node (lf 4228128795) (lf 139647037456462) (lf 4228128795) (lf 4228128795)) (node (lf 11585104751532957843482) (lf 119852807929934) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1859779) (lf 675618015605342222) (lf 1859779) (lf 1859779)) (node (lf 3195157) (lf 720660608948895770) (lf 3195157) (lf 3195157))) (node (node (lf 100617059360931) (lf 9150620983040286703660) (lf 100617059360931) (lf 100617059360931)) (node (lf 47834058006599) (lf 1022407284896333838) (lf 47834058006599) (lf 47834058006599)) (node (lf 909387) (lf 936857583674245134) (lf 909387) (lf 909387)) (node (lf 3408207) (lf 792721501521838112) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 548883) (lf 3342685) (lf 1153025968949411872) (lf 548883)) (node (lf 11342766245) (lf 125356003328046) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 16846028820) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023323630321834) (lf 792716001010696212) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812062219) (lf 11543085061) (lf 999913477626380326) (lf 1812062219)) (node (lf 96218744414351) (lf 1026919678603984948) (lf 96218744414351) (lf 96218744414351)) (node (lf 1720516) (lf 999917871176597592) (lf 1720516) (lf 1720516)) (node (lf 8121131061) (lf 108857825738772) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838921751) (lf 15033491552) (lf 972891881472720958) (lf 5838921751)) (node (lf 93696104730988573316399126) (lf 917582) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6376087639) (lf 8560117989505461846028) (lf 6376087639) (lf 6376087639)) (node (lf 115457101795695841518534718) (lf 7231952421693516349462) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1318945) (lf 1144037459715145824) (lf 1318945) (lf 1318945)) (node (lf 2072749) (lf 119854284357718) (lf 2072749) (lf 2072749)) (node (lf 108203214782563847118798918) (lf 936836692953006094) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375405) (lf 936849887898042394) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 8560262115688654241824) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 95665028448302) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 1022413883174158368) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 140747823333396) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731940491) (lf 12080021509) (lf 1153025970023153712) (lf 9731940491)) (node (lf 11216124826914660876304) (lf 123157516910646) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 66526426882073) (lf 720652908340871180) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 140752387293204) (lf 16712130791) (lf 16712130791))) (node (node (lf 5973155865) (lf 16912523388) (lf 1044949475913433156) (lf 5973155865)) (node (lf 9076653869361651925142) (lf 136354072559706) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690051161) (lf 8560262104693537964044) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304358969569) (lf 882787996511272982) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1351717) (lf 9150368781461153497132) (lf 1351717) (lf 1351717)) (node (lf 140200551833775) (lf 8486529217773582450784) (lf 140200551833775) (lf 140200551833775)) (node (lf 66527500755045) (lf 936839991487938574) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424567) (lf 140751448260634) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3482023) (lf 8560081973902582349860) (lf 1368199)) (node (lf 11068532857727317475340) (lf 8412535051706494795828) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062963875027697860) (lf 140754334023716) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114718383) (lf 114360215437332) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 100064484311094) (lf 8560262124484747264048) (lf 1187857)) (node (lf 12148170899) (lf 125356808634426) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825608357357961290) (lf 936831195260567564) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775456441) (lf 7010483406417541988374) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627467) (lf 9060401230) (lf 127557308317788) (lf 12550627467)) (node (lf 136901614280873) (lf 138553901154406) (lf 136901614280873) (lf 136901614280873)) (node (lf 141302345375905) (lf 999877188910219278) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260681) (lf 1153040261929697302) (lf 3260681) (lf 3260681))) (node (node (lf 8412490009117514285188) (lf 11543642156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953832472922519257092) (lf 1022408384273760268) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1117020816129425608) (lf 8560117990604973473806) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3547567) (lf 6789149504627947126816) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187973) (lf 3375485) (lf 8560289139485441769508) (lf 1187973)) (node (lf 26941189349391) (lf 138550545711156) (lf 26941189349391) (lf 26941189349391)) (node (lf 123159329734800) (lf 124808529903672) (lf 123159329734800) (lf 123159329734800)) (node (lf 974899) (lf 140749299908628) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 13691297868) (lf 972891881070067768) (lf 14027202705)) (node (lf 11363716797751741415444) (lf 9372080998813587701818) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1567305453124927564) (lf 1153009474932572172) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 2089211) (lf 6789149499130388987926) (lf 2089211) (lf 2089211))) (node (node (lf 6375612439) (lf 125353251864662) (lf 6375612439) (lf 6375612439)) (node (lf 12819325099) (lf 139646433149006) (lf 12819325099) (lf 12819325099)) (node (lf 57731139018789) (lf 5903651735997144842254) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326229) (lf 6493992588950267789338) (lf 3326229) (lf 3326229))) (node (node (lf 6715398561535624495238) (lf 8264952088618760306734) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 109964519030918) (lf 1044959917650018318) (lf 109964519030918) (lf 109964519030918)) (node (lf 1007659) (lf 972891878251495438) (lf 1007659) (lf 1007659)) (node (lf 3408215) (lf 7010591498306157215776) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 8560172043696106668064) (lf 1335429)) (node (lf 11879653541) (lf 138550143057966) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 17181728788) (lf 15638077641) (lf 15638077641)) (node (lf 7584194637) (lf 114359275798548) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624254603) (lf 94566926172204) (lf 1153043561538371622) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 9150620987438333214772) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232775721031) (lf 140752387334238) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 118761215164436) (lf 2023543) (lf 2023543))) (node (node (lf 100065759912070) (lf 15435874309) (lf 140751448555582) (lf 100065759912070)) (node (lf 105015777091751) (lf 14630469718) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364418639) (lf 7305793435686459179020) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304358887647) (lf 828744800982728726) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15100813457) (lf 1144039658604183652) (lf 15100813457) (lf 15100813457)) (node (lf 4228341815) (lf 123152819290198) (lf 4228341815) (lf 4228341815)) (node (lf 131407277777063) (lf 8560009904213916385294) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522861) (lf 1153022670011826202) (lf 3522861) (lf 3522861)))) (node (node (node (lf 303109) (lf 3309929) (lf 140748226527264) (lf 303109)) (node (lf 11745452195) (lf 1008901980485763118) (lf 11745452195) (lf 11745452195)) (node (lf 12249052438445024641036) (lf 1022425977802244128) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584211047) (lf 828750296124751892) (lf 7584211047) (lf 7584211047))) (node (node (lf 11611021453) (lf 98965106835508) (lf 1153029268558086192) (lf 11611021453)) (node (lf 97318457409704) (lf 136351656640566) (lf 97318457409704) (lf 97318457409704)) (node (lf 12691900407449987383320) (lf 882782497342128140) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16577781943) (lf 6789095455934860443670) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458905) (lf 17046741118) (lf 114362497597510) (lf 12416458905)) (node (lf 1515577) (lf 126458870415456) (lf 1515577) (lf 1515577)) (node (lf 1585320401457348696) (lf 1153049057351761932) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304291885280) (lf 936857584211116054) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 88255274414891845003001860) (lf 8043600165833586163756) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139650796044462) (lf 9298194966416557129828) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454243881) (lf 7010555459613533536270) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211577) (lf 1153043560733065242) (lf 3211577) (lf 3211577)))) (node (node (node (lf 598023) (lf 3424627) (lf 855774095328395300) (lf 598023)) (node (lf 11611234445) (lf 102266661453876) (lf 11611234445) (lf 11611234445)) (node (lf 1062963875027648652) (lf 114360350171174) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1657386792662171752) (lf 114360349671444) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2214731789) (lf 1035927978913873974) (lf 140749300269104) (lf 2214731789)) (node (lf 12550824099) (lf 138550948364346) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825607806998102042) (lf 7231817308207136849932) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141303956054201) (lf 7969714098252183502870) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 120409073868939) (lf 126452763508814) (lf 140753059315816) (lf 120409073868939)) (node (lf 1116994424628740248) (lf 17046683760) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1153045214564843680) (lf 5903633721598635327502) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3195149) (lf 8560289131788860375062) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 918828887218683948) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 124808529543180) (lf 125907840311491) (lf 125907840311491)) (node (lf 1117020816129196200) (lf 7969849201842958352398) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3293509) (lf 936839992695898144) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1253521) (lf 3473789) (lf 8191147093527231856678) (lf 1253521)) (node (lf 34637770711055) (lf 1035926877187457076) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107619411) (lf 140749837197368) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 101161244229652) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812111379) (lf 1089614) (lf 140751448506424) (lf 1812111379)) (node (lf 12416622757) (lf 123158993305676) (lf 12416622757) (lf 12416622757)) (node (lf 53332690034775) (lf 8560027917512914272268) (lf 53332690034775) (lf 53332690034775)) (node (lf 14020088513050675347548) (lf 8191102048734865047574) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1812127759) (lf 139646903238742) (lf 1812127759) (lf 1812127759)) (node (lf 105015911276699) (lf 1144034160575987790) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076771388835266596) (lf 936833394418073614) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211553) (lf 1153011674895384602) (lf 3211553) (lf 3211553))) (node (node (lf 8486322024707295297670) (lf 9371756733043346669614) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 126457193447558) (lf 140754333843470) (lf 126457193447558) (lf 126457193447558)) (node (lf 1941731) (lf 140751448162318) (lf 1941731) (lf 1941731)) (node (lf 3211609) (lf 7969822190140798730272) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155655) (lf 3391835) (lf 7231979448788838760480) (lf 155655)) (node (lf 7046766631) (lf 837765195719196718) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 124805575901204) (lf 5973286981) (lf 5973286981)) (node (lf 1958091) (lf 1044913185855602702) (lf 1958091) (lf 1958091))) (node (node (lf 1646761) (lf 3408255) (lf 1153022670817132582) (lf 1646761)) (node (lf 97318524510351) (lf 1144013269855027252) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728659) (lf 140754334236734) (lf 1728659) (lf 1728659)) (node (lf 2056371) (lf 140750239547412) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 14630469637) (lf 1044936275599786040) (lf 14161240211)) (node (lf 34638441930775) (lf 138552156323916) (lf 34638441930775) (lf 34638441930775)) (node (lf 69825498701911) (lf 7010591487311040937996) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249050861) (lf 936845489583030294) (lf 17249050861) (lf 17249050861))) (node (node (lf 6375858203) (lf 1035947769988956250) (lf 6375858203) (lf 6375858203)) (node (lf 16980074677) (lf 125351842578510) (lf 16980074677) (lf 16980074677)) (node (lf 1062977070778040516) (lf 1153006176531857422) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3227941) (lf 7010555466210603302938) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3424613) (lf 1153030366995988512) (lf 1597575)) (node (lf 15637881001) (lf 8486421103894734667822) (lf 15637881001) (lf 15637881001)) (node (lf 6107553867) (lf 1044959918186889238) (lf 6107553867) (lf 6107553867)) (node (lf 8389501005) (lf 140747554865172) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624369291) (lf 95666571952174) (lf 8191183127821809025072) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 837769591484006454) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426780905495) (lf 5903597691702104670220) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800679) (lf 118753430536212) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410071) (lf 917511) (lf 140750239793214) (lf 3825410071)) (node (lf 105015642841255) (lf 16643981398) (lf 105015642841255) (lf 105015642841255)) (node (lf 139653010940122) (lf 7969885229540465754124) (lf 139653010940122) (lf 139653010940122)) (node (lf 9445881521099734106334) (lf 936853186164539414) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11208532131) (lf 138547391594608) (lf 11208532131) (lf 11208532131)) (node (lf 4228309039) (lf 139646433362006) (lf 4228309039) (lf 4228309039)) (node (lf 9076870068535266394310) (lf 8191093037137563779086) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260721) (lf 8560145018799807512602) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1105927) (lf 3457387) (lf 6789194542823244169252) (lf 1105927)) (node (lf 6862972516324592599178) (lf 8486511175887282241582) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082885) (lf 140754333990944) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927759) (lf 972865486348091412) (lf 7449927759) (lf 7449927759))) (node (node (lf 5301985295) (lf 1026919677798285319) (lf 972891880533196848) (lf 5301985295)) (node (lf 3691421747) (lf 8486529194683838267446) (lf 3691421747) (lf 3691421747)) (node (lf 16711884953) (lf 1044912086343385100) (lf 16711884953) (lf 16711884953)) (node (lf 66527500640313) (lf 8191048005539336503318) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6107127827) (lf 981896877879017548) (lf 1153043563685855302) (lf 6107127827)) (node (lf 11511308765289750265880) (lf 126459138850916) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123710025179297) (lf 792711602964168718) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260675) (lf 972891878788366358) (lf 3260675) (lf 3260675))) (node (node (lf 99517413499043) (lf 112161729380396) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624713411) (lf 1135043453861691504) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642281) (lf 8560081961807954444302) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359035) (lf 7010501426313609642016) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598041) (lf 3408249) (lf 7969885242734605287460) (lf 598041)) (node (lf 11611185293) (lf 12080300084) (lf 11611185293) (lf 11611185293)) (node (lf 12322920488879339913230) (lf 1022418282294476848) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792527921200) (lf 882802288551657492) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 11879456911) (lf 12482723847) (lf 1153025970560024632) (lf 11879456911)) (node (lf 31339638579221) (lf 981886980865081402) (lf 31339638579221) (lf 31339638579221)) (node (lf 1126021967331803290) (lf 7010483400919983849484) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1121531562716496056) (lf 6493992586751244533782) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10738679948) (lf 136348502523982) (lf 1153049062854688862) (lf 10738679948)) (node (lf 32439015923739) (lf 9298140910026889052236) (lf 32439015923739) (lf 32439015923739)) (node (lf 811043) (lf 7231799294908138962958) (lf 811043) (lf 811043)) (node (lf 3211535) (lf 7010483408616565243930) (lf 3211535) (lf 3211535))) (node (node (lf 100616656707747) (lf 918828889500385324) (lf 100616656707747) (lf 100616656707747)) (node (lf 15369609413) (lf 124804099375118) (lf 15369609413) (lf 15369609413)) (node (lf 893003) (lf 8191237152325639897102) (lf 893003) (lf 893003)) (node (lf 3457357) (lf 7305703374689027883040) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286731) (lf 3539291) (lf 855771896305139744) (lf 286731)) (node (lf 3825606697) (lf 11677646894) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 124807857881108) (lf 14027399367) (lf 14027399367)) (node (lf 2056395) (lf 1153049057485979662) (lf 2056395) (lf 2056395))) (node (node (lf 1812045835) (lf 3539327) (lf 1153025969352065062) (lf 1812045835)) (node (lf 131404458762415) (lf 9298167918430513791028) (lf 131404458762415) (lf 131404458762415)) (node (lf 14497235140) (lf 127558584238184) (lf 14497235140) (lf 14497235140)) (node (lf 1126035161941164210) (lf 140750642249748) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1243022085866012676) (lf 15033171973) (lf 1153049060304551992) (lf 1243022085866012676)) (node (lf 93696104730989123407855654) (lf 15033172046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523620447) (lf 7969822179145682452492) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902529086) (lf 8560081966206000955414) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375858191) (lf 1026943869269082208) (lf 6375858191) (lf 6375858191)) (node (lf 1482925) (lf 138546787516494) (lf 1482925) (lf 1482925)) (node (lf 1062975421309026468) (lf 6789122473134578204686) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211559) (lf 8191147086930162090010) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3359079) (lf 1044949473497514016) (lf 1335443)) (node (lf 3959791659) (lf 1008901980485697582) (lf 3959791659) (lf 3959791659)) (node (lf 14698504387) (lf 1044959918455324698) (lf 14698504387) (lf 14698504387)) (node (lf 15906676941) (lf 114359544266772) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887797105876965343236) (lf 1035923580867362862) (lf 7305766433879904206896) (lf 9887797105876965343236)) (node (lf 62125695672337) (lf 12214452278) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038389123694614) (lf 8190993956846249820172) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798647) (lf 127550328897556) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893717) (lf 16643981319) (lf 1153030369411907652) (lf 5972893717)) (node (lf 135801968320663) (lf 125358956118106) (lf 135801968320663) (lf 135801968320663)) (node (lf 17047486687) (lf 114358605283340) (lf 17047486687) (lf 17047486687)) (node (lf 9408965512754617893054) (lf 1153025968278323222) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12013854883) (lf 1144052852877934716) (lf 12013854883) (lf 12013854883)) (node (lf 105015911309487) (lf 1035947768579670106) (lf 105015911309487) (lf 105015911309487)) (node (lf 9076870067985174806694) (lf 6789149494732342476814) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473717) (lf 114359544807450) (lf 3473717) (lf 3473717)))) (node (node (node (lf 581639) (lf 3408241) (lf 7969786163542802956324) (lf 581639)) (node (lf 26941055082509) (lf 9372080992216517935150) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 124808529739812) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449731119) (lf 140748226035732) (lf 7449731119) (lf 7449731119))) (node (node (lf 79174434898054) (lf 12214919222) (lf 140751448440880) (lf 79174434898054)) (node (lf 12282405043) (lf 12482953274) (lf 12282405043) (lf 12282405043)) (node (lf 1794139) (lf 6789077436038792790028) (lf 1794139) (lf 1794139)) (node (lf 113643491687329514818043960) (lf 6125039690877872898070) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10404369013426299748362) (lf 1117004866700378188) (lf 1044953874765250648) (lf 10404369013426299748362)) (node (lf 136901614297269) (lf 139653278580836) (lf 136901614297269) (lf 136901614297269)) (node (lf 141302345441489) (lf 891790796242714638) (lf 141302345441489) (lf 141302345441489)) (node (lf 3383707) (lf 140751448227862) (lf 3383707) (lf 3383707))) (node (node (lf 125906229469349) (lf 123156845821996) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 1022401787203895308) (lf 1613893) (lf 1613893)) (node (lf 136904835915945) (lf 936849887092736014) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506491) (lf 8191093047033168429088) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253511) (lf 3506553) (lf 1044949473765949476) (lf 1253511)) (node (lf 1433647) (lf 126455917625396) (lf 1433647) (lf 1433647)) (node (lf 123159329734856) (lf 140754334122032) (lf 123159329734856) (lf 123159329734856)) (node (lf 958515) (lf 96763197653012) (lf 958515) (lf 958515))) (node (node (lf 14026940557) (lf 102263507779642) (lf 936857586492817464) (lf 14026940557)) (node (lf 11363716797751741530148) (lf 9150611983537613340730) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725987057755) (lf 7969714092754625363980) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007707) (lf 8560027923010472411158) (lf 1007707) (lf 1007707))) (node (node (lf 6375612443) (lf 119855693643862) (lf 6375612443) (lf 6375612443)) (node (lf 11585104749883086422042) (lf 123151745466446) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859747) (lf 8191029986742780477454) (lf 1859747) (lf 1859747)) (node (lf 3227925) (lf 8191075029336124031002) (lf 3227925) (lf 3227925))) (node (node (lf 127005338427555) (lf 98967723868206) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687899719) (lf 1022425976594284558) (lf 56630687899719) (lf 56630687899719)) (node (lf 909355) (lf 8191246159524894654478) (lf 909355) (lf 909355)) (node (lf 3440975) (lf 8191147090228696973344) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 7305793446681575456800) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 126455514972206) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 122052435230740) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 828744798566531092) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 11543814188) (lf 140751448358950) (lf 9597722763)) (node (lf 105015105904783) (lf 9150611980239078457396) (lf 105015105904783) (lf 105015105904783)) (node (lf 1769668) (lf 140754334449752) (lf 1769668) (lf 1769668)) (node (lf 8389566565) (lf 999907975236206612) (lf 8389566565) (lf 8389566565))) (node (node (lf 84023517546404981246148614) (lf 15301640197) (lf 114361960726590) (lf 84023517546404981246148614)) (node (lf 105015777091763) (lf 16643981390) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825364451407) (lf 1153022669072302092) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304358953199) (lf 7305739397988488773654) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 6509830169) (lf 125353251962980) (lf 6509830169) (lf 6509830169)) (node (lf 138550948823212) (lf 1135026961187029078) (lf 138550948823212) (lf 138550948823212)) (node (lf 108203214782563847118798886) (lf 7969714093854136991758) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391789) (lf 828747000005984282) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1089541) (lf 3506535) (lf 1153040262600785952) (lf 1089541)) (node (lf 11611234467) (lf 1135002771931119662) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 1022418281220735008) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 738678302235164692) (lf 15906480301) (lf 15906480301))) (node (node (lf 11610988683) (lf 12080685108) (lf 7305793455477668479024) (lf 11610988683)) (node (lf 97318524526761) (lf 125356540198966) (lf 97318524526761) (lf 97318524526761)) (node (lf 12691792317210438467608) (lf 738667307118788620) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16712130743) (lf 140753058463764) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805780631) (lf 16912449543) (lf 140751448604740) (lf 10805780631)) (node (lf 9076626847213796245654) (lf 138553095848026) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690051105) (lf 1153040261258608652) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224751841) (lf 8191237156723686408214) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 55528894341157) (lf 9297942734051098345516) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015844192430) (lf 1026943867859796064) (lf 105015844192430) (lf 105015844192430)) (node (lf 57731273498697) (lf 8191102044336818536462) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473719) (lf 8191327230915257237530) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1630343) (lf 3539313) (lf 1153018272636338212) (lf 1630343)) (node (lf 11068532859376786243596) (lf 8486322028001467220020) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 936861435992506508) (lf 1022413883576811558) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139654017630382) (lf 1044925280483049492) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1140973581) (lf 981884783251111990) (lf 1153040263674527792) (lf 1140973581)) (node (lf 12550856883) (lf 126456320278586) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357961242) (lf 8191029985643268849676) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775325369) (lf 7231844335302459260950) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698111115) (lf 119855693643854) (lf 17181573212) (lf 14698111115)) (node (lf 136901614280857) (lf 139653412798566) (lf 136901614280857) (lf 136901614280857)) (node (lf 1153045214564909264) (lf 1044913185855012878) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3293449) (lf 999881586957320214) (lf 3293449) (lf 3293449))) (node (node (lf 8412526037914533249156) (lf 136350985551916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940559313576148996) (lf 1022413881831981068) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117020816129425576) (lf 1153022669206519822) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3195205) (lf 7010510433512864399392) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253509) (lf 3391869) (lf 1153043561404153892) (lf 1253509)) (node (lf 34637904994343) (lf 139650057355316) (lf 34637904994343) (lf 34637904994343)) (node (lf 123159329702032) (lf 138002669436984) (lf 123159329702032) (lf 123159329702032)) (node (lf 811091) (lf 882806686598234132) (lf 811091) (lf 811091))) (node (node (lf 7674638256168252850316) (lf 13690830855) (lf 114361558073400) (lf 7674638256168252850316)) (node (lf 12416622771) (lf 13690847308) (lf 12416622771) (lf 12416622771)) (node (lf 1567320846489067610) (lf 6493992581253686394892) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2056411) (lf 7231871356900223533078) (lf 2056411) (lf 2056411))) (node (node (lf 4228128783) (lf 126452763508822) (lf 4228128783) (lf 4228128783)) (node (lf 12819325083) (lf 1008926169741606990) (lf 12819325083) (lf 12819325083)) (node (lf 107598678076773038304280644) (lf 6493947546356924235790) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162391) (lf 7305649328194964455450) (lf 3162391) (lf 3162391))) (node (node (lf 8486285992611741450374) (lf 8412526041208705155118) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035937878814244998) (lf 140747018625038) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 614443) (lf 114358739501070) (lf 614443) (lf 614443)) (node (lf 3424599) (lf 7231952427191074488352) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1153029267484344352) (lf 1597573)) (node (lf 12416524453) (lf 139649654702126) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 17181925396) (lf 15638143177) (lf 15638143177)) (node (lf 7584194605) (lf 972859988789870612) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403045515) (lf 1026915281966759980) (lf 1153049059096592422) (lf 10403045515)) (node (lf 8781505959783715651750) (lf 9298194940028278063156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775720983) (lf 140754334498910) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523817079) (lf 13959397396) (lf 8523817079) (lf 8523817079))) (node (node (lf 100065692762246) (lf 15436128358) (lf 8191327250706466537534) (lf 100065692762246)) (node (lf 105015777091735) (lf 15033172054) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376054863) (lf 936856484028383244) (lf 6376054863) (lf 6376054863)) (node (lf 141304358887615) (lf 8191183113528157863958) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123156108083344) (lf 1144039658738401380) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216705591) (lf 1135030259721961558) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805324288199) (lf 1153009475066789902) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457327) (lf 936853186432974874) (lf 3457327) (lf 3457327)))) (node (node (node (lf 565253) (lf 3342697) (lf 8560289137286418513952) (lf 565253)) (node (lf 12550791339) (lf 1135002771931185198) (lf 12550791339) (lf 12550791339)) (node (lf 12249124496039062568972) (lf 124808529707040) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523751535) (lf 855771894291628052) (lf 8523751535) (lf 8523751535))) (node (node (lf 13758505101) (lf 98964972683316) (lf 936857585955946544) (lf 13758505101)) (node (lf 97318457409680) (lf 138550679928886) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101272265) (lf 891789696731086860) (lf 15101272265) (lf 15101272265)) (node (lf 2039929) (lf 7010456384819777716246) (lf 2039929) (lf 2039929))) (node (node (lf 14563942553) (lf 17046683655) (lf 999913479773864006) (lf 14563942553)) (node (lf 66524279136309) (lf 15033303136) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585320401457348640) (lf 675618010907705358) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 141304291852512) (lf 7969885235038023893014) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 88255274414894044026257412) (lf 102266124582956) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139650796011694) (lf 1135032458745348196) (lf 139650796011694) (lf 139650796011694)) (node (lf 66528037642341) (lf 936845489046159374) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227961) (lf 1153049058291286042) (lf 3227961) (lf 3227961)))) (node (node (node (lf 598021) (lf 3473779) (lf 8560145024297365651492) (lf 598021)) (node (lf 11879686309) (lf 8412553066105004310580) (lf 11879686309) (lf 11879686309)) (node (lf 52232104501263) (lf 124808529756198) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510992432) (lf 1044926379994693652) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473613) (lf 100064484524086) (lf 1153043562209460272) (lf 3288473613)) (node (lf 12550824083) (lf 139650460008506) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 936833394283855884) (lf 122610245066907) (lf 122610245066907)) (node (lf 136904835801273) (lf 720658409925640214) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 981886983751221386) (lf 126452897726542) (lf 1153043564893814872) (lf 981886983751221386)) (node (lf 9150418326558640242840) (lf 138555109113976) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1153045214162190496) (lf 6051207674188580175886) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3244301) (lf 1153043560464629782) (lf 3244301) (lf 3244301))) (node (node (lf 56628540203047) (lf 918828887755554860) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369543875) (lf 1044912086344032268) (lf 15369543875) (lf 15369543875)) (node (lf 1117020815994978472) (lf 855762000700489742) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3342661) (lf 8560036935707285307424) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1384593) (lf 3506557) (lf 8560081975002093977638) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 1116991671688085556) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5839151171) (lf 140752723574840) (lf 5839151171) (lf 5839151171)) (node (lf 2023651) (lf 1044936275599491092) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 1105998) (lf 8191327247407931654200) (lf 10403111059)) (node (lf 101167217918116) (lf 125358016593996) (lf 101167217918116) (lf 101167217918116)) (node (lf 53332690034767) (lf 8560036924712169029644) (lf 53332690034767) (lf 53332690034767)) (node (lf 1711436586065756268) (lf 1153012774138593302) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 4228079639) (lf 139647037456470) (lf 4228079639) (lf 4228079639)) (node (lf 105015911211163) (lf 123152819290190) (lf 105015911211163) (lf 105015911211163)) (node (lf 130307766132933) (lf 7969687072256372719630) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244321) (lf 6494001596149522546714) (lf 3244321) (lf 3244321))) (node (node (lf 1384489) (lf 100067235512366) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 124804636262420) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 8191327224318187470862) (lf 2056429) (lf 2056429)) (node (lf 3277145) (lf 828750298540867616) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 286727) (lf 3440987) (lf 7305766425083811184672) (lf 286727)) (node (lf 3288670245) (lf 9297996778346138517550) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 124805710135316) (lf 7047028805) (lf 7047028805)) (node (lf 1958059) (lf 140747018567694) (lf 1958059) (lf 1958059))) (node (node (lf 7379454317793767374980) (lf 3441023) (lf 936853187238281254) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 8265123228703135580212) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698569923) (lf 124808530018374) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 114362363183124) (lf 1859795) (lf 1859795))) (node (node (lf 945853788618670227) (lf 14630821978) (lf 140749837140024) (lf 945853788618670227)) (node (lf 31339772698647) (lf 139651667968076) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338135) (lf 7231952416195958210572) (lf 6510338135) (lf 6510338135)) (node (lf 140754468946156) (lf 7969786155846221561878) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 4228046863) (lf 119855693824090) (lf 4228046863) (lf 4228046863)) (node (lf 1532077) (lf 1117018059967332430) (lf 1532077) (lf 1532077)) (node (lf 1062977070778040484) (lf 6051252710184853962766) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3260709) (lf 936845489851465754) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204363) (lf 3457381) (lf 972891879459455008) (lf 1204363)) (node (lf 8560118009301034123428) (lf 9298077843139431333934) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980291) (lf 140752723296278) (lf 13758980291) (lf 13758980291)) (node (lf 8389500973) (lf 720660604922314772) (lf 8389500973) (lf 8389500973))) (node (node (lf 7453250302387237781643) (lf 95666572017710) (lf 8560118009296671146032) (lf 7453250302387237781643)) (node (lf 1450033) (lf 8264979114614571089974) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 6493893502061884063756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800663) (lf 999917870841004052) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893719) (lf 1106032) (lf 1153043563148984382) (lf 5972893719)) (node (lf 100617327796375) (lf 16912449622) (lf 100617327796375) (lf 100617327796375)) (node (lf 15034212570) (lf 8560181039900245147660) (lf 15034212570) (lf 15034212570)) (node (lf 9445881521099734106302) (lf 855766398747000854) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11476967587) (lf 138547525812336) (lf 11476967587) (lf 11476967587)) (node (lf 69823216672815) (lf 1008926170815397978) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870068535266394278) (lf 8560027918612425900046) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309873) (lf 1153025968546758682) (lf 3309873) (lf 3309873)))) (node (node (node (lf 122887) (lf 3506539) (lf 7010555471708161441828) (lf 122887)) (node (lf 1417261) (lf 9298167915131978907694) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1022408385884373028) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 87967104499732) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370723237347941498886) (lf 98964972896308) (lf 114361021202480) (lf 81605370723237347941498886)) (node (lf 3959857203) (lf 9298185933928534933558) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930377) (lf 140746883760140) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543863466164312) (lf 8559982887014198624278) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6107127819) (lf 1008918475643289676) (lf 1153049061244076102) (lf 6107127819)) (node (lf 11511308765289616048152) (lf 15301738596) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 141302345490641) (lf 828740400520003598) (lf 141302345490641) (lf 141302345490641)) (node (lf 3416479) (lf 114359276371990) (lf 3416479) (lf 3416479))) (node (node (lf 125905692565667) (lf 11543363628) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161584323) (lf 1022395190134030348) (lf 14161584323) (lf 14161584323)) (node (lf 108807751456828358694338600) (lf 1153018271159943182) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391803) (lf 7231862355198526914592) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598057) (lf 3424633) (lf 1153030367264423972) (lf 598057)) (node (lf 15906218149) (lf 119858847760436) (lf 15906218149) (lf 15906218149)) (node (lf 100949364644899552838074382) (lf 124808529838128) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974965) (lf 891809487940616212) (lf 974965) (lf 974965))) (node (node (lf 14026940559) (lf 12483354682) (lf 936856486981173304) (lf 14026940559)) (node (lf 29140480991253) (lf 9298140900131284402234) (lf 29140480991253) (lf 29140480991253)) (node (lf 1126020317460381850) (lf 7231844329804901122060) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153058409375531192) (lf 7231862349700968775702) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 2214813719) (lf 138547525812302) (lf 2214813719) (lf 2214813719)) (node (lf 11585104751532957909034) (lf 1008918474234003532) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876195) (lf 7305586271203111387150) (lf 1876195) (lf 1876195)) (node (lf 3244303) (lf 936836693758312474) (lf 3244303) (lf 3244303))) (node (node (lf 127005338443943) (lf 94565516886060) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412634141899923931268) (lf 720654012348891150) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 892971) (lf 8560172033800502018062) (lf 892971) (lf 892971)) (node (lf 3490125) (lf 936845490254118944) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548875) (lf 3195229) (lf 8191210140623480274976) (lf 548875)) (node (lf 7046832169) (lf 119858445107246) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 13959454740) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 693636807732150292) (lf 2056363) (lf 2056363))) (node (node (lf 2885787659) (lf 100064618266629) (lf 936856485773213734) (lf 2885787659)) (node (lf 131403519221903) (lf 9371954894725486215220) (lf 131403519221903) (lf 131403519221903)) (node (lf 1769682) (lf 17181573219) (lf 1769682) (lf 1769682)) (node (lf 8389599349) (lf 114362497417236) (lf 8389599349) (lf 8389599349))) (node (node (lf 1243022086067363844) (lf 15033475168) (lf 936856487383826494) (lf 1243022086067363844)) (node (lf 93696104730989123407855638) (lf 15301640270) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232909938767) (lf 828739303424589836) (lf 52232909938767) (lf 52232909938767)) (node (lf 14093884496544902398014) (lf 1153018271696814102) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960982613844508686) (lf 1035951068658057312) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 16980025517) (lf 1008926169741606998) (lf 16980025517) (lf 16980025517)) (node (lf 1892455) (lf 7010483402019495477262) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 1153018271965249562) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3408231) (lf 140751448309792) (lf 1597587)) (node (lf 3959808043) (lf 1026916379263615022) (lf 3959808043) (lf 3959808043)) (node (lf 14698504331) (lf 140752723329050) (lf 14698504331) (lf 14698504331)) (node (lf 15906676909) (lf 999883785980035092) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 95666572230702) (lf 936853187909369904) (lf 81000834017446539126980612)) (node (lf 11215841098488869093392) (lf 12214517814) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 1152999579327774732) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 17180622868) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825475609) (lf 16644104312) (lf 114362363379780) (lf 3825475609)) (node (lf 7010591510958326464662) (lf 126458467762266) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17047478490) (lf 1044949472155336716) (lf 17047478490) (lf 17047478490)) (node (lf 141304359002361) (lf 7305793441184017317910) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 12013887651) (lf 95669054717996) (lf 12013887651) (lf 12013887651)) (node (lf 140200551866551) (lf 1135026961187209306) (lf 140200551866551) (lf 140200551866551)) (node (lf 1908841) (lf 7010510423617259749390) (lf 1908841) (lf 1908841)) (node (lf 3522869) (lf 999913476821073946) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1171591) (lf 3441009) (lf 792723700545093668) (lf 1171591)) (node (lf 11068262641749675245580) (lf 100067638165556) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130306155323533) (lf 1044959919126413348) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 792723697592205332) (lf 17114718439) (lf 17114718439))) (node (node (lf 95667176464518) (lf 918834388467810358) (lf 972874282710007856) (lf 95667176464518)) (node (lf 12550840499) (lf 119859250413626) (lf 12550840499) (lf 12550840499)) (node (lf 52233044189211) (lf 7010438364923710062604) (lf 52233044189211) (lf 52233044189211)) (node (lf 141303956299993) (lf 6493974572352735019030) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12550627475) (lf 1135019265209892940) (lf 140751985573976) (lf 12550627475)) (node (lf 136901614297257) (lf 15435956326) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709622460577) (lf 114358738911246) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211529) (lf 8191327228716233981974) (lf 3211529) (lf 3211529))) (node (node (lf 125906229502117) (lf 125355869110316) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530236715075) (lf 1022405085738827788) (lf 55530236715075) (lf 55530236715075)) (node (lf 136904835899593) (lf 828740402936217614) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522875) (lf 8560027928508030550048) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384583) (lf 3187075) (lf 140751448342564) (lf 1384583)) (node (lf 26941189349415) (lf 12080513076) (lf 26941189349415) (lf 26941189349415)) (node (lf 1008921229187940496) (lf 855785090914435128) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974947) (lf 999895880608120852) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 1135009369739460666) (lf 7969885253729721565240) (lf 11879587985)) (node (lf 11363716797751741530132) (lf 1135009369001164858) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725718605901) (lf 8191075021639542636556) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007675) (lf 1153011674626949142) (lf 1007675) (lf 1007675))) (node (node (lf 2214780943) (lf 123154228576342) (lf 2214780943) (lf 2214780943)) (node (lf 94905178124557991190806554) (lf 7516897358) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876069) (lf 8559964868217642598414) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 8560009910810986151962) (lf 3277077) (lf 3277077))) (node (node (lf 127005875298467) (lf 810743595673223214) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687948871) (lf 114358739558414) (lf 56630687948871) (lf 56630687948871)) (node (lf 811083) (lf 8560181040999756775438) (lf 811083) (lf 811083)) (node (lf 3457359) (lf 8560081971703559094304) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 936856485370560544) (lf 1138821)) (node (lf 12416524455) (lf 11677859886) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 127558583386132) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 855766396733407252) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403029131) (lf 11543085063) (lf 1153040263003439142) (lf 10403029131)) (node (lf 105015105872015) (lf 9298185932829023305780) (lf 105015105872015) (lf 105015105872015)) (node (lf 48934106587207) (lf 122052435230812) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566517) (lf 1044943972181000212) (lf 8389566517) (lf 8389566517))) (node (node (lf 819738705199775878) (lf 15301910628) (lf 999913479236993086) (lf 819738705199775878)) (node (lf 101717107957927) (lf 16912449614) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087631) (lf 8560145011103226118156) (lf 6376087631) (lf 6376087631)) (node (lf 141304358953183) (lf 936849887629606934) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1297089471455625232) (lf 1117018060839911524) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1564735) (lf 1144034160575987798) (lf 1564735) (lf 1564735)) (node (lf 108203214782563297027211302) (lf 720654011879129102) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440941) (lf 8191183115727181119514) (lf 3440941) (lf 3440941)))) (node (node (node (lf 106501) (lf 3539303) (lf 999887084515459104) (lf 106501)) (node (lf 12550774955) (lf 1144009971320078382) (lf 12550774955) (lf 12550774955)) (node (lf 51132458639373) (lf 1022421579755667488) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135037413527748780) (lf 747685501624123412) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 13758472331) (lf 12080701492) (lf 936856486444302384) (lf 13758472331)) (node (lf 97318524526737) (lf 126456051843126) (lf 97318524526737) (lf 97318524526737)) (node (lf 12691900403601495359512) (lf 792710503452540940) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114783975) (lf 5903651740395191353366) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393367) (lf 16912539772) (lf 1153043563551637572) (lf 12416393367)) (node (lf 9076653869361651826838) (lf 139652607492186) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690018337) (lf 140746884349964) (lf 53332690018337) (lf 53332690018337)) (node (lf 1157564759124410592) (lf 8560172038198548529174) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 88253503491431971867082756) (lf 98967589650476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1144019321196298414) (lf 1135030259722092640) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 66528037642343) (lf 1153012773601722382) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522871) (lf 140747823874074) (lf 3522871) (lf 3522871)))) (node (node (node (lf 204807) (lf 3359091) (lf 936849888569131044) (lf 204807)) (node (lf 11879686315) (lf 9297978767246163886132) (lf 11879686315) (lf 11879686315)) (node (lf 1062963875027697804) (lf 1022418281623388198) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129856913457) (lf 140748494503956) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214731791) (lf 1008906381015384118) (lf 999895880608481328) (lf 2214731791)) (node (lf 12282388643) (lf 12483166266) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357895706) (lf 8559964867118130970636) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956185305) (lf 7305631311597431685142) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14698373275) (lf 123154228576334) (lf 1044957173300133982) (lf 14698373275)) (node (lf 833265998702641304) (lf 16643981424) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1013431976446263456) (lf 140747017977870) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326217) (lf 1044917583902113814) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113556504708) (lf 138550008840236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940561512599404548) (lf 1022418279878557708) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1049465172316979368) (lf 7305766415188206534670) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3227973) (lf 7231871362397781671968) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384581) (lf 3416479) (lf 1153049058962374692) (lf 1384581)) (node (lf 26941189316623) (lf 918833287546896436) (lf 26941189316623) (lf 26941189316623)) (node (lf 1008921229187940496) (lf 1044959920468590648) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 811059) (lf 114361557778452) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 13691314252) (lf 999913478834339896) (lf 1204243)) (node (lf 101716973740197) (lf 13690912844) (lf 101716973740197) (lf 101716973740197)) (node (lf 1567320846489067596) (lf 7231862344203410636812) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 2056379) (lf 7305658333195195957270) (lf 2056379) (lf 2056379))) (node (node (lf 6375612431) (lf 136348368306262) (lf 6375612431) (lf 6375612431)) (node (lf 12550824091) (lf 119854284357710) (lf 12550824091) (lf 12550824091)) (node (lf 107598678076773038304280612) (lf 6789095451536813932558) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162395) (lf 8191093043734633545754) (lf 3162395) (lf 3162395))) (node (node (lf 8486322021408760414342) (lf 8486313017503677579310) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035937878814244998) (lf 140752723230734) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 109412288176133264657432618) (lf 999913476015767566) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473751) (lf 7305739403486046912544) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 936857584882204704) (lf 1138823)) (node (lf 15637749925) (lf 918829986730311726) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 1022405086409916438) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 82469546278932) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476787339) (lf 94566926385196) (lf 7010591507102250238000) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 1116991671688364084) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106488855) (lf 140753059471464) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 122059750096916) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 15436144742) (lf 8560262132181328658494) (lf 1253401)) (node (lf 135802505339063) (lf 15301640278) (lf 135802505339063) (lf 135802505339063)) (node (lf 8523604055) (lf 882782498953134092) (lf 8523604055) (lf 8523604055)) (node (lf 141304358756543) (lf 8560117995003019984918) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1335331) (lf 126452763590758) (lf 1335331) (lf 1335331)) (node (lf 4228341807) (lf 1144037459110920278) (lf 4228341807) (lf 4228341807)) (node (lf 128108608413863) (lf 6493992582353198022670) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506479) (lf 7969849208440028119066) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1155205) (lf 3359083) (lf 1153043561135718432) (lf 1155205)) (node (lf 11745452171) (lf 8265123225404600696878) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601153036) (lf 1044923081460310048) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584211023) (lf 882793492458504212) (lf 7584211023) (lf 7584211023))) (node (node (lf 13758734477) (lf 981883683739484212) (lf 7969885249331675054128) (lf 13758734477)) (node (lf 97318457376912) (lf 139650191573046) (lf 97318457376912) (lf 97318457376912)) (node (lf 16711950553) (lf 114358604693516) (lf 16711950553) (lf 16711950553)) (node (lf 66528440295481) (lf 7305604289999667413014) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14564139161) (lf 17046757502) (lf 1044949476047650886) (lf 14564139161)) (node (lf 66524279119897) (lf 136354475212896) (lf 66524279119897) (lf 66524279119897)) (node (lf 1585320401457315872) (lf 693632409685622798) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 141304157634784) (lf 891795195766030358) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 88255274414894044227608580) (lf 7527109346167288709164) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1597507) (lf 9298276031209849946212) (lf 1597507) (lf 1597507)) (node (lf 62129454227529) (lf 7969786151448175050766) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277113) (lf 6125057710773940551712) (lf 3277113) (lf 3277113)))) (node (node (node (lf 204817) (lf 3539315) (lf 1153025969217847332) (lf 204817)) (node (lf 97318390243469) (lf 9297996781644673400884) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920488879339946054) (lf 1022435873809694758) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13577312605488510992432) (lf 140748628738068) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288604689) (lf 1135007170716205110) (lf 1153049059767681072) (lf 3288604689)) (node (lf 6863008549520194945170) (lf 9298077849736501100602) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610245001371) (lf 8559982881516640485388) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153058410315186392) (lf 8191075027137100775446) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1319067) (lf 8926396494) (lf 1153049062452035672) (lf 1319067)) (node (lf 1116994424628641944) (lf 139654620758136) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 827491) (lf 6493929531958414721038) (lf 827491) (lf 827491)) (node (lf 3260685) (lf 1153049058022850582) (lf 3260685) (lf 3260685))) (node (node (lf 88858040197222780681601030) (lf 8043699245025388494892) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758963909) (lf 1044959917515800588) (lf 13758963909) (lf 13758963909)) (node (lf 909421) (lf 8191210130727875624974) (lf 909421) (lf 909421)) (node (lf 3342663) (lf 6789194540624220913696) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646737) (lf 3539325) (lf 1153018272770555942) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 981883680853770292) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839151123) (lf 140754334187576) (lf 5839151123) (lf 5839151123)) (node (lf 2023635) (lf 140749836845076) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 704517) (lf 8560262128882793775160) (lf 12013723795)) (node (lf 1499191) (lf 126457528238156) (lf 1499191) (lf 1499191)) (node (lf 69825498701915) (lf 6789194529629104635916) (lf 69825498701915) (lf 69825498701915)) (node (lf 1711436586065756252) (lf 6789194535126662774806) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 6375563287) (lf 1008926172224684122) (lf 6375563287) (lf 6375563287)) (node (lf 9224227823600260169882) (lf 1135030259721961550) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 130307766132901) (lf 693632414114856974) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277089) (lf 7305658335394219212826) (lf 3277089) (lf 3277089))) (node (node (lf 2751782949) (lf 9297978763947629002798) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 124804904730644) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 8560262105793049591822) (lf 1941707) (lf 1941707)) (node (lf 3293529) (lf 8191183119025716002848) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 548871) (lf 3473755) (lf 936853186835628064) (lf 548871)) (node (lf 3825541157) (lf 112161863598126) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 124806381305876) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 8560289127390813863950) (lf 1859787) (lf 1859787))) (node (node (lf 1138699) (lf 3473791) (lf 8191210143922015158310) (lf 1138699)) (node (lf 97318524477583) (lf 9371927873127721943092) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569875) (lf 124809066971224) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 107758314094612) (lf 1859763) (lf 1859763))) (node (node (lf 1243006692703223812) (lf 14630469639) (lf 8560289150480558047288) (lf 1243006692703223812)) (node (lf 65424767508503) (lf 704590) (lf 65424767508503) (lf 65424767508503)) (node (lf 69825498701903) (lf 7305739392490930634764) (lf 69825498701903) (lf 69825498701903)) (node (lf 2089087) (lf 792716003963699222) (lf 2089087) (lf 2089087))) (node (node (lf 6375530511) (lf 1117012563281772634) (lf 6375530511) (lf 6375530511)) (node (lf 16980074669) (lf 126451354222670) (lf 16980074669) (lf 16980074669)) (node (lf 8707908163813707907236) (lf 6125039686479826386958) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309861) (lf 7969786158045244817434) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3506533) (lf 114359947460640) (lf 1335435)) (node (lf 1400875) (lf 95663283617838) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 1022425977399590938) (lf 14698520779) (lf 14698520779)) (node (lf 7315497005) (lf 792718200033984532) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155085) (lf 981880385338818606) (lf 1153022671488221232) (lf 1155085)) (node (lf 62125695688749) (lf 9297996782744185028662) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151126) (lf 7010402336126691033100) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800631) (lf 1044953867785797652) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214797333) (lf 16643981317) (lf 1153049060707205182) (lf 2214797333)) (node (lf 105015642742935) (lf 17046683734) (lf 105015642742935) (lf 105015642742935)) (node (lf 139653010940122) (lf 1153030365653811212) (lf 139653010940122) (lf 139653010940122)) (node (lf 9445881521099733975230) (lf 8191210135125922136086) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12013838499) (lf 1135043454465704056) (lf 12013838499) (lf 12013838499)) (node (lf 8523341879) (lf 9371954915616207143002) (lf 8523341879) (lf 8523341879)) (node (lf 8781695141208057757862) (lf 1153011674090078222) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375413) (lf 8191246166121964421146) (lf 3375413) (lf 3375413)))) (node (node (node (lf 188423) (lf 3285391) (lf 7231916400593078714404) (lf 188423)) (node (lf 26941055131685) (lf 9298194936729743179822) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 1022413883442593828) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735119) (lf 999887084514967572) (lf 8523735119) (lf 8523735119))) (node (node (lf 96216999387275) (lf 1116991671687872519) (lf 999913478297468976) (lf 96216999387275)) (node (lf 3557187619) (lf 112162668904506) (lf 3557187619) (lf 3557187619)) (node (lf 136904298930329) (lf 5903633720499123699724) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872496543863466164280) (lf 1153006177068728342) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6107389979) (lf 1026932874152804428) (lf 118761215197272) (lf 6107389979)) (node (lf 101717107974313) (lf 136354743648356) (lf 101717107974313) (lf 101717107974313)) (node (lf 123710025113761) (lf 855761998686879758) (lf 123710025113761) (lf 123710025113761)) (node (lf 3514795) (lf 999913476552638486) (lf 3514795) (lf 3514795))) (node (node (lf 125906229436579) (lf 11543429164) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624729795) (lf 124803965157388) (lf 13624729795) (lf 13624729795)) (node (lf 136904835916005) (lf 7010591488410552565774) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440955) (lf 7305649331493499338784) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760605869320014184452) (lf 3449251) (lf 972891879727890468) (lf 79791760605869320014184452)) (node (lf 15906218125) (lf 123157382692916) (lf 15906218125) (lf 15906218125)) (node (lf 123709085556937) (lf 1044959919931719728) (lf 123709085556937) (lf 123709085556937)) (node (lf 958563) (lf 114361020842004) (lf 958563) (lf 958563))) (node (node (lf 10805715085) (lf 918836587491065914) (lf 8560172056890246201400) (lf 10805715085)) (node (lf 31339638464533) (lf 8412724206189379584058) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956382669815962) (lf 7305631306099873546252) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1024123) (lf 936838892513165334) (lf 1024123) (lf 1024123))) (node (node (lf 2214813711) (lf 139646903238734) (lf 2214813711) (lf 2214813711)) (node (lf 11585104751532957909018) (lf 1135019264605814860) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892579) (lf 936831195394785294) (lf 1892579) (lf 1892579)) (node (lf 3178773) (lf 7969714100451206758426) (lf 3178773) (lf 3178773))) (node (node (lf 127005875314855) (lf 8486484153190006341676) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630279) (lf 1022405085873045518) (lf 1630279) (lf 1630279)) (node (lf 909411) (lf 1153029266276384782) (lf 909411) (lf 909411)) (node (lf 3359055) (lf 7969786161343779700768) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 286739) (lf 3244381) (lf 8560145022098342395936) (lf 286739)) (node (lf 7046897705) (lf 123156980039726) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 15235416084) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 720658405899026452) (lf 1663147) (lf 1663147))) (node (node (lf 5033271307) (lf 1105925) (lf 1153030367398641702) (lf 5033271307)) (node (lf 105015105904807) (lf 8486529193584326639668) (lf 105015105904807) (lf 105015105904807)) (node (lf 14497235140) (lf 17181728976) (lf 14497235140) (lf 14497235140)) (node (lf 8121131109) (lf 972886377069330452) (lf 8121131109) (lf 8121131109))) (node (node (lf 1237015) (lf 15033171975) (lf 1153030369009254462) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 15435874382) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 69825364451415) (lf 8191183108030599725068) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544365527102) (lf 7010591492808599076886) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613441822734) (lf 123154228707424) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 2072757) (lf 1026940568519524438) (lf 2072757) (lf 2072757)) (node (lf 57731273252903) (lf 7231844330904412749838) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309863) (lf 7010591495007622332442) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3424615) (lf 8191327234213792120864) (lf 1597603)) (node (lf 3959775267) (lf 1035923578652573742) (lf 3959775267) (lf 3959775267)) (node (lf 981896882577490058) (lf 1022408385615937568) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16980484301) (lf 1044919782924828692) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887797121270329483268) (lf 1116988374160179246) (lf 8191210149419573297200) (lf 9887797121270329483268)) (node (lf 11216124826914795094032) (lf 119858981978166) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526963769431) (lf 675616911396077580) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114800375) (lf 1044957166320730132) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972959257) (lf 16912449541) (lf 999913479639646276) (lf 5972959257)) (node (lf 9076653869361651925158) (lf 14630649946) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 140751448145932) (lf 1843297) (lf 1843297)) (node (lf 141304359002337) (lf 936856484699471894) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8338730055520019054755) (lf 8043564137036567134252) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551866543) (lf 9372081016405773746266) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243941) (lf 7305658328797149446158) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408183) (lf 1044949473094860826) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1237127) (lf 3457393) (lf 8191147092427720228900) (lf 1237127)) (node (lf 11068532859376786292772) (lf 8264961099116549947444) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130305886822541) (lf 140752723410980) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 882795691481792532) (lf 16040911023) (lf 16040911023))) (node (node (lf 95667109314694) (lf 100064618463286) (lf 8191327243009885143088) (lf 95667109314694)) (node (lf 12148170915) (lf 123157785346106) (lf 12148170915) (lf 12148170915)) (node (lf 51133398212635) (lf 7231799293808627335180) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775456473) (lf 6789122477532624715798) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14698111123) (lf 8926183502) (lf 122059750096988) (lf 14698111123)) (node (lf 136901614297241) (lf 136354877866086) (lf 136901614297241) (lf 136901614297241)) (node (lf 141302345441441) (lf 972855590743343118) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227913) (lf 8560262110191096102934) (lf 3227913) (lf 3227913))) (node (node (lf 6641602578041397330052) (lf 126455380754476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55530505183301) (lf 1022407284762116108) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835899561) (lf 8191183109130111352846) (lf 136904835899561) (lf 136904835899561)) (node (lf 3350935) (lf 1153011675298037792) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646727) (lf 3219847) (lf 1153040262869221412) (lf 1646727)) (node (lf 34637904994347) (lf 136351522422836) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912656949392) (lf 114361558130744) (lf 114912656949392) (lf 114912656949392)) (node (lf 974931) (lf 1044931877552914452) (lf 974931) (lf 974931))) (node (node (lf 14027071633) (lf 13690830853) (lf 8191246182614638837816) (lf 14027071633)) (node (lf 11363716796102272647188) (lf 1144016568390123578) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 68725987057741) (lf 8560009903114404757516) (lf 68725987057741) (lf 68725987057741)) (node (lf 2072827) (lf 6494001593950499291158) (lf 2072827) (lf 2072827))) (node (node (lf 4228128791) (lf 123154362794070) (lf 4228128791) (lf 4228128791)) (node (lf 12819325107) (lf 138546787303502) (lf 12819325107) (lf 12819325107)) (node (lf 64328477483045) (lf 1153003977508569102) (lf 64328477483045) (lf 64328477483045)) (node (lf 3293461) (lf 1153009475872096282) (lf 3293461) (lf 3293461))) (node (node (lf 127005875364007) (lf 8043591159733843034158) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 124808529559566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811051) (lf 1153030365788028942) (lf 811051) (lf 811051)) (node (lf 3490127) (lf 1153018272367902752) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 8191237162221244547104) (lf 1204357)) (node (lf 15637749927) (lf 136351119769646) (lf 15637749927) (lf 15637749927)) (node (lf 14564335817) (lf 138004279394324) (lf 14564335817) (lf 14564335817)) (node (lf 8389533805) (lf 882787994900283412) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476770955) (lf 11543830572) (lf 8560289140584953397286) (lf 11476770955)) (node (lf 131403384938639) (lf 1035926877858742324) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106587159) (lf 17181925468) (lf 48934106587159) (lf 48934106587159)) (node (lf 7852564533) (lf 140750776483860) (lf 7852564533) (lf 7852564533))) (node (node (lf 83573018345606) (lf 15301927012) (lf 1044949475510779966) (lf 83573018345606)) (node (lf 101717107957911) (lf 17046683726) (lf 101717107957911) (lf 101717107957911)) (node (lf 8523604059) (lf 1153025967607234572) (lf 8523604059) (lf 8523604059)) (node (lf 141304358953151) (lf 7969822184643240591382) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 15100813465) (lf 1117018059967332359) (lf 15100813465) (lf 15100813465)) (node (lf 34638576148527) (lf 1026943867054456918) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407277777095) (lf 8191075022739054264334) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457325) (lf 8560117997202043240474) (lf 3457325) (lf 3457325)))) (node (node (node (lf 172037) (lf 3260777) (lf 1044923081460252704) (lf 172037)) (node (lf 11611234443) (lf 981880382318886958) (lf 11611234443) (lf 11611234443)) (node (lf 12249124504285601153092) (lf 1130507970812559392) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1957999) (lf 792721498568917012) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835723) (lf 918833288956182580) (lf 8560172052492199690288) (lf 112711552835723)) (node (lf 797232803100295312) (lf 12214730806) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 103972048137830297584074776) (lf 828739301008375820) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114783927) (lf 6493947550754970746902) (lf 17114783927) (lf 17114783927))) (node (node (lf 14563877015) (lf 17046683653) (lf 972891882009591878) (lf 14563877015)) (node (lf 9076653868811560468630) (lf 125359358771296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555800609) (lf 1153043559793541132) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304291885304) (lf 1153029266813255702) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 88255274378863047984037892) (lf 100067101294636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650796044470) (lf 9150621013826612281444) (lf 139650796044470) (lf 139650796044470)) (node (lf 62129454243913) (lf 6789194530728616263694) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178809) (lf 8560289133987883630618) (lf 3178809) (lf 3178809)))) (node (node (node (lf 335879) (lf 3391859) (lf 8560118002699601379364) (lf 335879)) (node (lf 11611234469) (lf 9371765743541136310324) (lf 11611234469) (lf 11611234469)) (node (lf 1062962225558880396) (lf 1022425978204897318) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129722695729) (lf 792724797103849492) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288473615) (lf 1008906381149601846) (lf 1044931877553274928) (lf 3288473615)) (node (lf 12282388627) (lf 136351925076026) (lf 12282388627) (lf 12282388627)) (node (lf 104576584816600607743361050) (lf 1153003977374351372) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141303956185273) (lf 936836693489877014) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120409073868947) (lf 125353251864654) (lf 140752388227166) (lf 120409073868947)) (node (lf 1116994424628740264) (lf 16912449648) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1153045214564909216) (lf 5682272792713718054926) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178765) (lf 140747555438614) (lf 3178765) (lf 3178765))) (node (node (lf 8412526040113757855876) (lf 139649520484396) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13758931139) (lf 1022425976460066828) (lf 13758931139) (lf 13758931139)) (node (lf 9150634525732254580904) (lf 936853185627668494) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3260741) (lf 7305658338692754096160) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1646725) (lf 3441021) (lf 6789194543922755797030) (lf 1646725)) (node (lf 34637904994319) (lf 1026919677798498356) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728595) (lf 1130531062167699512) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 972878680487821332) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 638981) (lf 1044949475108126776) (lf 1543675923)) (node (lf 12148170917) (lf 119860458373196) (lf 12148170917) (lf 12148170917)) (node (lf 1826911) (lf 936838891842076684) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 936839992024809494) (lf 2072701) (lf 2072701))) (node (node (lf 6375858209) (lf 138547525812310) (lf 6375858209) (lf 6375858209)) (node (lf 12550758555) (lf 1135026961187029070) (lf 12550758555) (lf 12550758555)) (node (lf 107598382910851810972958756) (lf 7010456380421731205134) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3408159) (lf 8560027925209495666714) (lf 3408159) (lf 3408159))) (node (node (lf 8486322024707362447494) (lf 9297969756748374245422) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 126457260597382) (lf 140747018821646) (lf 126457260597382) (lf 126457260597382)) (node (lf 1958125) (lf 1044949472289554446) (lf 1958125) (lf 1958125)) (node (lf 3490135) (lf 936849888300695584) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 7969885240535582031904) (lf 1204359)) (node (lf 12416589993) (lf 8043699246124900122670) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 1022425977131155478) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 999881586956746772) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624270987) (lf 11678031918) (lf 936849889374437424) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 1135006070466281524) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 47834326425623) (lf 140754334580840) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 127557308317716) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910037) (lf 917509) (lf 1153040264614051902) (lf 1677910037)) (node (lf 101717107859607) (lf 15435874390) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523604047) (lf 8191237151226128269324) (lf 8523604047) (lf 8523604047)) (node (lf 140204310257855) (lf 1153022669743390742) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2617548835) (lf 1117019160351539302) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 1035953265466703958) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407143297191) (lf 7231862345302922264590) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522863) (lf 855768597770256410) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1351813) (lf 3391851) (lf 1153049058693939232) (lf 1351813)) (node (lf 12550758563) (lf 981880383795314734) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939107644646129676) (lf 1044959918857977888) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584210991) (lf 891800691847462932) (lf 7584210991) (lf 7584210991))) (node (node (lf 7527046280383705464964) (lf 1008905281503756340) (lf 8560181059691454447664) (lf 7527046280383705464964)) (node (lf 97318323159184) (lf 1035927976699150390) (lf 97318323159184) (lf 97318323159184)) (node (lf 15101272217) (lf 972854491231715340) (lf 15101272217) (lf 15101272217)) (node (lf 66528306077753) (lf 936833394954944534) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 972878685320454294) (lf 112159112151116) (lf 140751448621126) (lf 972878685320454294)) (node (lf 11511025036863824265240) (lf 138553498501216) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123710025179345) (lf 720654007852498958) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162371) (lf 8191246163922941165590) (lf 3162371) (lf 3162371))) (node (node (lf 95119098552483) (lf 8043618180232095678508) (lf 95119098552483) (lf 95119098552483)) (node (lf 4765294659) (lf 1135033558256975974) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227497) (lf 792711605917188110) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309881) (lf 6493992592248802672672) (lf 3309881) (lf 3309881)))) (node (node (node (lf 335889) (lf 3252619) (lf 936856485638996004) (lf 335889)) (node (lf 11879686285) (lf 112162266251316) (lf 11879686285) (lf 11879686285)) (node (lf 12322920480632667160590) (lf 1044959919260631078) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1657386792662171696) (lf 828759092217905172) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 9731956877) (lf 12482723845) (lf 936853188446240824) (lf 9731956877)) (node (lf 1482805) (lf 102262098214970) (lf 1482805) (lf 1482805)) (node (lf 1126021967331868874) (lf 6493974566855176880140) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153058410315186360) (lf 8560009908611962896406) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1269901) (lf 9060614222) (lf 140752387293276) (lf 1269901)) (node (lf 1116994424494424216) (lf 139654889193596) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 843875) (lf 6789077437138304417806) (lf 843875) (lf 843875)) (node (lf 3293453) (lf 6493974574551758274586) (lf 3293453) (lf 3293453))) (node (node (lf 88859811084653856798556166) (lf 8265060173910305767468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840344261) (lf 140752723214348) (lf 125907840344261) (lf 125907840344261)) (node (lf 893027) (lf 1153025967741452302) (lf 893027) (lf 893027)) (node (lf 3375437) (lf 7010555469509138186272) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1384601) (lf 3359103) (lf 936849888703348774) (lf 1384601)) (node (lf 91277957943849737030778894) (lf 1008905279020646452) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1794259) (lf 114361960783934) (lf 1794259) (lf 1794259)) (node (lf 2023603) (lf 114361960480788) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 1089622) (lf 1153040264211398712) (lf 14161207443)) (node (lf 31339772796951) (lf 13691125836) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510338139) (lf 936845488911941644) (lf 6510338139) (lf 6510338139)) (node (lf 1711436586065690716) (lf 7010555464011580047382) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 4228079631) (lf 1026940570734198874) (lf 4228079631) (lf 4228079631)) (node (lf 12550840493) (lf 1144037459110920270) (lf 12550840493) (lf 12550840493)) (node (lf 128108474179749) (lf 8191048001141289992206) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178789) (lf 8560036932408750424090) (lf 3178789) (lf 3178789))) (node (node (lf 3288670247) (lf 102266258800686) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 124805307432980) (lf 5973286983) (lf 5973286983)) (node (lf 1941675) (lf 1153040261392826382) (lf 1941675) (lf 1941675)) (node (lf 3342681) (lf 8560118000500578123808) (lf 3342681) (lf 3342681)))))))
set_option maxRecDepth 524288 in
private def p38086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e725b9c6f30de24b3c5d38b730a322e32967c6f30de22da4966cb950a022de25b4c5030a0e2da2965cb292593143c58d52c7826e04523d8c8670f614b1634b92c390ce216642c86788ec321b43b052c195b20e6c55d52af90621f22907c6a9094a483c2c8475990de1d625bbcb770a1e4aba5bbcb930a322dda95fc13b257b03b4042498181de02124bfc98112fe021295dc7810e994ae68c187ae8ea31d4408388470ed94ade1ff92b5897247ce03391f30ff5266e340848c8f07217c3c149999332266c04252b381ca0212958c13d01094abe2898b6ea55b18944e652ab84560da2954c369253e1362953c3c907e14a9619b832f01f604d408b52a387920f0424552a181de066c0408472a47f1bc4328923ea53f1f343e8880aa32b1bc435a864d0e49200629d9195100149de35692768e0b1bcc382422f845608bc0da529d8dde1c1294dc0ed03351fce43387f2a53311fc26f483f8c7a17d441f845ca52f20743f75295a26a15c483952938c76143c3529176a52303c4042528f8fa21f32946c1671f6120c64288830a4171bb41cd920aa5171bb4164839906c921fe43f87c30e171ba4385867106c94a268cb8870a50f196c152829aa50b11e427c84d0a5071bb40a384ff09a94a0604182bea4ff48a4308522d8dea0ebc328861109ba10b4215922d06f91f9e44087e6a423157c908527d8d461904384527b81c6032a916c2d9245949e6303868509c949de0888310a4eb0fb42c8527387ae00c2938c9b124df087c1af526d882a0212935c42708fe13923bac86d0ee949a68f98066a2d71bd4307823f048245aa933c77b0f77217c3dd5265843a176241fc83f10ea1fa23fec7fd0f7f204c3df526388f2129a930c6f5075e1ca292fc63b0e11210e42185f4a4bb04447ad48738dea21cc270525b8dea055427184e10c1e21ce344837c8e8b1d1443946f98dd6108431186f88e971d2c43886faa4b308ec3085257a462184292ac6f504760ebc328872b0cfe0df2929c3e308a14946344848ca49f12b4246524d91022002387c6e90e1d492e40b853aa493191c387481b8d4e1c323a3c7471035491e07d811aa48b18ec8ce42bb8902120c01842b9857601ec15c52438c921ba435383a50e1549063cf86e90d46190438545958abe165291fc3af0e4948f61d88724a477085c1088584a473159c2b581f2a2ef45dc384483d8e9620f42fa52378bea21c4440883c90131d1c40452358a26108c32386e90cca19a4384847109a148ce43a8802a46310a42128030a45f1c24238c471100548b616d8030a457484c44252298ad215ac01852278d4a146438447e390a21f8a912c87310ea212a911d16f1091472631991c8a443108437486f991061d14401887f0e9621c427686f90cd2134290fc63b243b1ba4385521b8aca18a42c2521983560b4c0fc521784760a7a90ac0bd04d11e7e8fe887e8e931d243cf521390ce20ba1acc3590be948461f68594a41f20c442887f4a41b17d440388511085482e1648364a41317942f9865f04e21182903c22d05920db2384c6e90e114816268843d2407200444087dea40304f41af51ff900247f644088708f3721443cd51fb819e03340128079022d47e60f8864f03e947de02881f10c9e46aa8fac34300ce1ef48f9c8470ea147c616b868b01fe0cc28f7c3c107e547b60208099088e02fa8f5c03f0422068c0e951e98ed221bc3bc51e785960cc28b4c6b922d147968f28fdd041e3fb28f2c20b041a3ffa8f1d025080e40aa8f0c59d081e46f28efc5670b3e18428eec1a303a1473e02991cea3b714fc23651d9a00a100480751d7a3921844379815aa3ab472c81551d3a03a0ff480a51d1a3a240841fe9018a3a310042029012a39f0f1c1f851cd851e0dec0d48242a397101480a51c98dea08d430851b7846246da7decfbd1fb607f47e64fbd840608247de51c783fe08347ed51bd80a246f28e2c20d04123efa8e1c051042a02128e0c3b30ca20eda8dfc2310c66109c30851bd83ea00bc1fa51bb881611ca8dcc54108e946de327829ca36b014c2078084a367097c15f51b19fd61c747f751af8ace1bc435a868a8f0321bc3c051a580a246928d5c211235546b609c819aa35701440d181f4a35340ac36b902ca34f084410b9056a34b07d400c8084a347014410981f68f8b119c042418f86da063c3e288750eed4686373919f09aa0d9c400866b0e9621c4380519f8dce1f0c3e5874b0e8e21c440484d309aa19a42f18700831b0e74061818ca33b1ba435383a70e21466e20c80848bbf177c2f2867906ca466642c88670f8d465e44087c2a32b220440a44718e8a220a235c46b00fa11c28bfc55d0d2e18848bf45838aca160a8c9c6f3084e13928c8c6e90c8e108c384866f09a1463e0a3836ca31b45bc40a518b8aca0f8c2c551898d2a189437d51878dd21c3438786650bba1bea8bec3670cd645f28c2c883230721d43e25181858a0d928bfc1b30af145f61b485e50df545ee20a85d8a2f31ba440088030e961d1443888830df2177438451778bea220c1acc875107d0d5e1ac807f06ad45d634686230df545ce16982d903e945c6375814706d145be440887ea2db1d1c444516b89ca12142438030a2d3159c32781ef0b55459e35b872aa2cb140420f83ed08b926c603c807f057d174e116822b136117462e880830ba5) (ReplayFast.packedGroup 6 0x8842ea52bd88461342955c0fb02294aa625786c4a54b08b41b65293844217623f5c7eb250b1fcc252527581c6033291ec229108548b684a858f2281488634b9300a41f00d497352098dce4b5a903c23b2459481637692a8a3f71ba4949483f883e20fa8edc64b241146e63759204831f1bb40c751b384564cfa8c8c04d2671463e2af920e8bc34c3c95245df8bc2177a8bec6e722f946063549274a2cb185c9104881882e46e243ac513232121be376918e90db190c8b248678de64c5a432c6f12479217e376918090bb157c96c485b80a24b4242ac21f257908be01c822e90a31bb4955484f8dd64a12423c04f23f521161cb920690371ba440d4837882e476a415c0e923650da637683688ae715742b945918abe16420ddc039037506de01c81b6837300e40dc41b5807206d21eac03b07a90f4601d83d087a700ec1e940ad806a02b2054c035015102ae01a80aa815f00d40574113808e044a084c0370211031602280c483bf01240ef41e1809207820eec04903b9043601b810c837b00e40de410b806e042a083c037020d0fbe02583ee8e1b1ba438645938abe164a3c9c8750f251f8643a87e0904321d4410475591021d5240ec8811055004e42380128faf211c3eb4785908e1e123aec8470eb91f5642388368f47211c3d1474190be1d023e8c85f0fa91e3642f878c8ed7217c3b547b58fa21ed23d6c7d10f591e663e887988fef20743fb47e5903a1f92421c851108520ee428884e9047219c43247a990ce1ea2408c86710451f3e3e788108fb71f3c3ed48398f9e20ea3ffc7cf0ffd1f763e787dc9027204c41c47a590261e923c7c8130f1d1e1e4098786901b21bc40647d390de1f4a39fc86d0e7d1e2643687888cf3217433c484190b619e23aac8550cf117d642285f48ea721042fa40678eaa019a3a6c75300cd1d0e3a6806680271d0c00947418e82004a3e6c7cd0fa24d0644587109007145c1d0814706ce19dc37483690be619c42f58711110621d440184d8a4931ba492443658dda0d921b6c6ed06d90d9e376836686d71bb41b547018dce1c0237fc6e70dfd45d637391748e231ba438844d58dd6135226cc6eb09b1134637584d089a71bac26944d78dd6135a2bac55d0ae915de2ae85768af315742bc532f80a64cba996c04d26594b1e02792c6a4f7013493d52a780a64a9a930c65124c148660289218a3ef08448fb51f980a247e291dc565247547be02991eea48f013c92352278c8e489a8eec21123b9473605091cca3c3085c8f051a7842a469a0f8c05103e107ce02881f283eb01440fa41f980a207e21fcc05307f10fce02983f287e3014c1f843f780a60fda393c6f10e4d1c9637887248e531bc439447238de21c8a395c6f10e55459e378916683ef01440fb41d1807e07428b9c05122e5138e37984e289c31bcc270437d8dea0df2273c6f309cd137e37984de89cb1bcc27252998de64a620d7c56b035d033e02680ce8b57159c2d54117809e045a08dc04f023504660278118819b013406640c9809a0322065c04d019502fe01e80be822b013c08a45858aca16122c4c5650b1116a62b385a88b4f159c2d345a58ace16922d1c5670b45073e01f81ce83af00fc0eb41d3807e074a0eac03f03a90f9602083e4a3131b9c8c445878aca161a2c5c5650b152b963738ae4975f1b9c5d7526b8de649aa988c03f262149e63799278a473014491c533f828e467c8b8473f8e7e004a99ec0dd1fed4cee0888b20a673032404e9337813e184299ac6c322994cce86e90d30d86429a998cb5714320a9c4ea43f587ea15a41e4868aa2db1a2c08286090c0e029491447ef8dd2191c230871122da1fba997c3c707e54cb604f80caa65708ec1d5829ea6530134028829c95cb1bac3768ae4a64f18840d9824e975f1bac3748baea64b107c230532389861b82990cddf04ea422a98fc55b098f1314263531d826e04d4370531b8cfe4c6636e86df027a0d5298bc47f0d154c565a883ed16494c4e7e58e4705ce3ff2988c06d0042074a987c04f00a20cda986cf691db605e46ca530b89821b723a5c6e70e954c268b7881ea60f157c32286ab03b6164a43fc6e710fd4c1609491f4a607010497d53018aba207c3d3857505d616b419c86dea5ff1a4c30e86fb8dce1bea97ec6af247d1e5e4288796a5f712f424952f980e601c42a1819a8dfb1b9c37e5181845a460297bc2550c2147f628f88f890ff1bec8fe887e8fdb21443f647c38a1e1c223a5c74b0f854bd622b88f0a4831b9c92086faa5e70b7434548258dda08b41cb83648f570bac41288510f554bc641188670f294bbe3cd87c89a7f362c1738d3e90b3219c23b8858a333466433c52ed807e4bae165834b05f54ba60fe8c5e9937326c03352e780ce326c05752e580e201d415b52e388fe1242417c82f10ce1faa970c2d3065d4b7e428882497c331ac628824b17c14b7609b8332a5b70e9c55052d98c8216423a7c85f0e9e019a95dc067257606d296bc6930c3a157417d81b10aea1bec96ac82310ce21da969c13501094b4614281f28ee721b43b944c7898e0212967c831100d4af609c92bc90af21d442b86788ea31d4403352c98ff21da6437876899371d643a64b9d8ef606525b9c6f30de22dca5c6c4a108b625425b9c52319361bc45b98b7f96fe13e427d84fd16e12dfe9648b7f0a1a)) (q (ReplayFast.packedGroup 6 0x10d4805405b80b638ea39fc06300c201940da87870ede1d7c1e6c109001202a202dc3cd00b6092ca4385b323b21cfc80283fd200649b4027804d1da2363407b80892941476603180610016003ca4f473f80b60f34a438053049616cc936900307f6021400b80630e7e1db408380f7022e3b4239fc06100ca1d743c280af079e06da2d9c06300ca085c1118fd31fe2067c173810d291a06d21e6c05b0496018c030806507f6403c8ec840520060f0471d83cd0eb602a40578009001610c408383e50eda15b43c281b6879b10148018e3b0082521c031806507f61dac3c68107021a03d4004800f01ee0b9ca538ed11fe216cc8e181151fa60bf40f0405b80b602b680791d9080a524c801405ba00e03946c6808904960184a52807b295a400c80380e51b1a016c00783fd200a092c03283fb036e0f3c1fb858d0b3a02b47e9405b81120ff4802824b00c201941fd80a90eb61d5c3c1805b036e067c7e9859d07ed016e1fe900500b601641fd856d079a1cfc0cf8fd3295f16742ea54ada95a02246c680e5200d52b603d824b292a4024a43806300c230d461b8489294238ec07b80a91da21d6c3b5810d05be0b9c7f886db06b652ae19083170d1552a6192868aa94f018403294a1001e06dca52c78329471d6c05454a180c6018471d949f8152513c083549d87f60fc2a4dc1a503a1526607c8106815b018403282750112077c05694978eb21e2aa43d48720125256201900307fe4014a49c3fb272d523e173948ea9231da4083548f80c601940dc810d291b1e1c3b7548b860a067c0f054899c76018c03084310896338c0448107289e02aaa43c07907f6401c25f8472a90b022406254838a964042a40c09301be032a385c6ed28fe210c3e488870e1551fe336867528fb4874a3dd18506c951e610c81d2a8ef1acc1975475833e06e40f0856d0b1a175a936c04124d951ce04980bea8e3208c363546fa5aa15caa36c67106c951ae06b80d51fc9393e01b803b0072393aa34c31b0231519e20491eea8cb208c4425463833e06d2a30c25d03a1512e169944aa8bf04cc08c545d81c20332a2dc6490e2151660bc8d8ca8af0b4c19847e78fce1f7aa2ac20924d1514e1d7823b247e19fc1be545185a60eb4a1a9436a89f1d743b6544d80f20af2a25c3ab289308ec1be54478d361c32a22c8892851506e359941aa88707bc19b54418c461bfaa1fc0fb022d50f6161830ca87708a413e543982220c32a1bc6b7075a1c92a1ac60506f950ce1169170a8630e8456a542f85a61a2aa16c41b0bb550ae0d986970ae950a61d3881aa84f17cc1b654238752508aa12c6710e21508e324870e90cb1adc3288864a8431a74961541f85aa07caa0ec39d045a21baa0dc34b0dc150662f28700a82f08c414f541584621842a09c0d9015d50460a3836aa81f06cc17549e38c46278aa06c6af281712f436e54098ca20ebc39554078846192c232540588424a0aa01c7b50cf150062f684d0a7ff1a549fd4b658c462d929fec6af0e4d4fee3128700a7f31ac42d553f785861a549fb53478c464d1a0e6c1cd0b09278e31289e2a7ef157c35592c295df0e64577523d8c9648f29fac22b251509f6061864b04f94fce3aa8870a7e30b2493b53ef8186192c99253ed82221ab493153eb8846030c3258460a7d30b241b353e7a33e0d9a93fc1370231280e1d1839914050dee10a81f682b316b42c2415782b2055c1bd927ea7cb01f40cd53e38be613629f0c13906b94f7e1eb848aa7bb01e423a53db84ca18429ecc7690e854f5e0e693d58c5a162a9e9c42727654f460aa9192a79f08ac162836aa79b104c26453cb859a1a2a9e4c633017a11629e3c3e309254f1630e86930e014f0e04e80cea78308fc12082baa77f04e404253bd884e137a9cdc6b127354eee0728474a773171c9a753b7a53217f438253b58d6a193439153b38c6602f422a5179a2f213442f185e90e021e7c38453b1852218429d7c5ad0db94eb62d683e70b454e6e2e3939aa757109c31583e326c214fc228539b8b4616a42fb864f24764e6c0f853a9895a1b129d3c47f09154e963cf86faa747193c2d153a1834e073a9cfc0e5053d4e7631a8610a737068c2c25399858a4e429cbc3c107e14e5623f939387c6124299cc4ef26a64ce443d5273859e49cc24853918df64a241b3538f8c9a1ad42d585a3271b085c2ed538b82ca3caa9c4c3e509154e1e10b81f0a70b48cc268538387a21f6c03353818d1e15ca9bfc81d10c10f7e31583df0b054df642b8882a6f718a42c15379813603229bbc4c10dc14dd609a8114a6e704f42645371844617529b7c68f0b621b1a9b6c2230bb14dae23591529067087c1aa482d884611e4416883324664a5c3fb84d908ca05e42555369853e0a8411c81f4a6cf1fcc4025365a68e13523e6c3a10f9a200a88ed0311e9e05bc88e53638136033a3d2d03f20661b0c80042af8e9a1e94157511f9e56127488f536188fe0f8c24552538c56494a9afc09b24f54d7604d80caa6b719449acc6af0e454d5e2748421109d4b9e27492e6a6ab1944394535389de4d463118700a69f18ac1f18582a69b18a494e534b8d1a4d2631184ed26024d1e8ff8700a68b039406653438fda201a99fc1670a754ce63a38538a62f18bc94e530188f213b4973c42109a14b666cd816f1add4b5e10591f4a5a3) (q (ReplayFast.packedGroup 6 0x12c6f789970b42534c2ce8e0b258e0c9405688c31bcd265e2d980491b6a013c8de832b064a0c7c4cb48c38ae247844614997809637bca338dd3009236d45fc83f50106103420793771bfe265caabd1eb2aa255563168582932f382c6f38da70b12265a8dec0491b6a012c6f78bf917ea55540fa802b237a0452463c6c3118d55560258def010601fc1f9802d0229231e46391e185ce35522d9c0491b6a012c6f78bf917ea47842d98135026e46f46e98dff0b3a1b0c70545b38b6601246da804b1bde2fe45fa955706560c94953868aa3c3478449551bb80aa016409b8dff237612e28f0c5b3009236d40258def17f22fd4aaa91e12aae04d409b86e48b67012c6f7840f1c1610346ff840901020b7c0248db50006015402b8d55091e0424241876f022a1efc17e831f0b66374a4cbc6c30ae2265aaabc115005a534c2d083f2aaab013c1958325063e1b7c2ce83f4a953534c08d51bd810201fc1f991bd07920caca545553842a07d28ddc0491b6a012c6f78bf917ea14bc6fc840b07e20fdc01683c90b421a2c192811500f246eaaa8c1a3039d27ce34a869313e54e1e2d593870b45553e2c5821d0b0553ce34794f2aa9b039c22a554b884e138aaa4c47909b1551e1d69166aa8b1a9c90e55438436075a8bcc6a508f245e2aa0d3a50e1154e623c9538a2f313ac8bc51818abe4602a9fc33b21fd54f60998116aa771a2426d916b06f954e627591ff8e0247fc95e553785861ab43aa542f8d6e50ba99fc4230c7a185c275870110f221c443d87ed249a1d1c230933f09a954d63969316aa67547432c553188160fdaa97c8792a5b20ec32c552b80f204523e1c6a50f852e763a78b9caa531acca1755278b761b12a17c6f5285d54968b7927caa474a3c445921ca9e353c42ba47a181b60ab405487590f415486a7886c4aa3f48742f58364aa3b208c42643638bde0d8c42b484190862102413c573086e1f963f28826aa371484391551985861d52a8bc67d09021b7420a83e4aa2b171c371551387da489c28c88870fda1172a88c4eb257a543e404887b0dfd543633586650cd21ec43f9830d094e0ce425686e0a31f0fb48c7550b8de21adca84c2cb0d15541e31d86190cb154161158364aa0716b4152865aaa0316b49a754ff884247eaa7ec72f253953ee0d181f0a9f3109c21583e49043208442554f78b7615d4a7ad4f10d8d53ce2dd8572a9e3208443154ef827653b6077819aa9d71e6442954e98c56114422b858301d6173c2e68084a9cf11fc24654e58cfa1b8a8f3c6b30696479aa71c6950df5488e9118708a9c3055493541cd8c5a0732a6fd2230cb11ed698381db106a1ed418854dd8d9e1a2aa6dc06300ca0d04a638108a9b30b9c0da54d7826a1b6c36985a5063e535608a94d381fe03f434554d18c9e0a6aa67c137022d4fe607b810888b317549fc85da88a711642fe8452a99b0b3c16a8354a9970424a64c33f298f1efc3b754c587fa0efc0838a3707a1530e2c781dea983009c01783e5017e0714a5fc62d0b0952f6225846ca977036401a8127021a1db43ae92692973000405554b7826a085418f835aa96b15ec22483e4a967036401a804701ee1d42a58c5ff0c1e1152a56c13901c249b261bc64d0e551dfe61b877ea94f1764a52c07f099152860788474a45b01e4264515da45a4572a4fc0eb08e5513603f944ca93b0af410f82210dc9525e20783f6a92b109c94c548f8cfa1232a44c5f70c061152a0ac633282928de3ed8770945304ec2644a27944e13e42808a28944f28dc27d8a26a90f020c03d8472a9071b6c2ec547388021d3a802c0f108e6400e04182bc9fa70b2ca3b4ce38d72193c0f785a4971b11142268610866b081c01c8047024649a2196c3350cfe0cb2440c22308361b6c2ed45b38d860d0202ec19f00ba017c3c787bf0f0e07841a085b10371166e26486b10d1502b6244868a802300447ef80ad01e2401a056d487015a400c1fe9005080a403c0088fdf044246d400d949c815b401c02080111fbe5254804948707f602b411091b5010a4014027804d1da2363471d80f7291211d429f8b8c8023166c80290070022338c1fe9003089603aca4a90090b66220480845b38b364014803801119c60ff4801844b01d602b4a4383fb1c7616cc1f2856d0afe3f0c5c6926d042e088c7e98ff1033e523a5c6d00d009e01347688b8d1b1916ce2cd900507fa400c71d90070022338c22580eb015a521c011802924da02fc10e82450b663f0a2cdc59b200d30de3c481de8ebf037ca39459b8022338c0569487007a03ac8da949520120fec1fb85cb29061322080c1010d150ac601683f080230044056405b81ee041a008c05b1f86087471d94952012018c030806507f630d461b8011200a0ff480184890afe166c34581a703a6074416f82f5048a04347f8876d0ede1e8c3df82b1293e0d122cdc6cf0bb50046008867d0b36519c248401187f630d461b8011254e1a2c02d82f71f85004602d8fc3043a52548048c35186e004480184890afe1a2c1eac1a703a5004602d8fc3043a521c01f91b51c76401c0728d8d292e074c0e782450ada0224031806101521d6c3b587d1020e00443af83d4a92f022402d8fc300c201941fd802f033a068c7e9827520160fcc21a858d0156525c0ef549f87f61aec2e0900f043a524e2bf85da8ebf) (ReplayFast.packedGroup 6 0x591aaa2c6172a8912d609584b4ab3f0ff4acf558b8406562aa8bc4892a2d544627d9510a99704a4a65482d8a2a20b21fac05307e920fe30c883ea37310848dc55238d4e548aadac69b2be9544e06c95b4a9670484a5945f18c8e544a1b1c5f106c5529e20d94a68f6b1aac3da533f8a124cfab28c411272d51fe2f3947e8f9b145c3e653878c9a4e1ab14c4072c51588e09496229303013c4c042538252094ab27c5652a11166610b8598aaef038cabb564d824e041aa56c2232959530e10194c2a9b3081ca6c54838446520a9b7c69d26dd4fbe28493eea81b1cc4a06425d81d20972b17c21d2c5d52d620c94b4ac231044b0855b7827656da17ac21b05e9524e10e9492ab2f1054acb546383fa518aa79c61529e53f4e1a58fd2a303190c8c0548581a65212a30c21928c151a609a946893c7185c4f1485d8d46217242dc21310b5211637688449057087c415564b8e664c5aa7dc21129f501660228058986f1ad461b51f7834647da8eec03f23b9548e1cd952324154e1e35a9386ac93171c39d56478202028c0ad564582da05c46e7561585a25852aa2d3a52a894fae28a93eaac874a3c43e86fcac8317742f2947cac7f1ae42d552b1843e4ac2b1ec3e5005202fa12ec21904ba0afab1dc219039d58e611085daac6f215c3d7830aac6b0c7c08a5633801a031214bc23d052e4cdab18c0e526b958be2bf81d2ac5b03e40958106ac5704c43a7562982621b0c25c562780761f443a79625800e0f428ecc0e326f11cfe8ec873eac470b9c0865621a71e1742acec06300c25672b0fc7a30ef9587609d80ef24d9586e07280c8820703ac081519b8442466ab0cc0a301421842b0bc2e72af958561678030ac27092c39f5611889216041f2560f805e0742b06c0f108dd582e311842109da10da4c0c13313014f2e37a93caac13107c21b4b95a44a197a5bcc67d0dc12dc65bc8b710a2a2e525bcc51b0a222de2150c6f10ca21c8c33d861085330a843028298ac0f157c31c883cac0b171c671560391161c3ab00c52b09c557fe6fd849d1bd557f643c92df0af1463692f918d0a7957ee070935cabf35614a1f84e4abef185ca7155f58d1a5502af9c5f70e55016e08f805a8ff704d418d8114896f49a43fd84b68207112c05f410182060402af5c0892bd557c62e8918b8c56462aaf7c07f2bdb01ec0cd55eb81a602aaaf4c40d0109579e1478610abcb0a549bc55e38e3a14a2af0c6cd29a51fe620b87f8abbf039406554918f7e0d123fcc13b01de56c22ccc5990bb112d625a94910ff1577609e835cabb704f4adc55d9839e55540e955d7881e0fc2aeac08b0155574e1118084aba311fc27255cf82765736070819aab97039c0cd55c9863e08541aa55c7a9a6045aae2c13d2385570e20683f0ab831de40ca55bf863a0c4c34555b58eb21f4cada55bd8d6e1c9aaddc47f09c156e6111835eab6f105c2a684c8ab6b10d41e8800d015556ce0259472ab63005c00f8084ab5f069c16e55ad802a007404254c7a98e0432ad5c435015556a603c807d0991569e03c807b06260bcc1aa55a5a9a6533aad1c3c307c9568620b83f0ab3f012c1df9382ab3b019412591d9036e1e0c3c2875b0eda02a4004810685eb0bd40e95499824e5262acdc09701321842accc037032a1de43bd87690e9e000c08347fd89721ff41a255978afe0f92aa8c2112aa11d4601b8750ab2b04dca1f5593807a039c0425591882e152c23a558f8d1a1bea146c283051a1842ac6c0f92989094e07c82e70211093612685e504a5524e20a94928e9b1d343df833eab170124200858f0e9a1e3c0f0558980720494023840728a9561e07c92c98256041c96484b2ab0b03fc08b558381f64b1aac0c3f707f201f401480c8aaff04ec9f2d3e5145155f60fe819f037155ee111821b0b0955e62049396a33703c48cd5577850e07cc01380c8aaeb026c91452dba5b62b6c1cc8abca5b70e8496d52e981aa2fba626c5b516852a4e2b28567151e2a4c2da8a90988b31149748c4c98cf037c6335573811602a2a3cc5650ad651e254ec0d717dd2a6654e8a98988b08241018c44a577067c95d43cd8e9e1d0c3ad87690799319e04980c898bf55cc63381ff18bd55ce106820318a555c6206955aaadf210c3e4836aaadb01ec03c835eaad70204041835eaad316bc5a74a9d8b5e2a72ab3c0d324d155963ff84b8aac715942b591baaac3106c2eb555f8be6135aaaec5650ad608740e9555b8ace15a41f9555988220f92a6bcc4d182a0b9c63a54bd882e48b69168472a6ef104407594bca3e7220c8c18366a3c304f4042821f043609a28dec51d0a3e2daa8ddc21b03a5265e34b857105d5231e11183549187020403f85d49073202c94783668f8310642d9c0f108e516860a9814f0061167e31d869b2439016602380591add0c968f984b283cf17dc2ff829e80b32fe45fa804b009237bc6da89970b3a167c2d080590dba535c36f405997ea2fe40248db5009637bc4cb85a129a616742d988c300b237fc963832503ce02b42c185890c5a554202cc8c30ada16cc0248db5296e374c5fa8bf9009637bc4cb85a129a61674705858d00aa016402b86c30b8a20e43ea87c10ff646ec08a82fd0685230e2d980491b6a52dc6e9804b1bde265c2ce8e0b23d6369c46188c71bfd230e0248db50b6647ac6d38bf517f2)))) (q (q (ReplayFast.packedGroup 6 0x16d48c0477f833e1dfc0dc41df871e548c9b7869103bd4dbe1cd82c90d425c7c411947f08ee4dbc19d924ea6df4dbca91c22b2a46191c31d8b10a6df0e3c0efc391136906de3c7878703be4dbc0db524fa49e1b22bc1d34d16895e0611595230c8e2c52bbfc51916315dee115977aaeeb191c2898710aee7191c28c8710ac830b241cd96410df65dccbba577d84620a72bbdc63b2a4550ee153943aaef302d42148454aeef030ca03543d867650f2bbad64127495dce43885eb232e482a0abc4dd02ad5dc60b68dd2ada70b241b6555f85921bac0a397572da6557abb7c0fd02355db6301829cadab16ecb6a55458c765512b62c64d0d6a5b12b86c11b248e5c32bb5c7a905d55d9e2fb9766aed3185c3805767a912115cbb2c41108e55cfe020803d08ad167eb9f859eaec708aca91576183b61f1c3d8830aaebf107c9d6c659275a1172baec2170531500643b887125864934a005683ad061fd2a81c2392a0550668c1874528320d92957c845255e4c1abadc22d2e79557eaaf836caeb31d6405755218b765484a7956b7883e5ada8ccc21703ed21be2f985ed233221bababc3990592051c88057558b6a1642ba9c69b24bd11c623887c2aea318ec3e1574f8c2a0a9ca1592f1a5e24c9aba6c2c505dd5d2e08b832cae930ea490e574787425412a3ec39f0c9208b4a3e42e18aea0b8436349df8c3618644ef574581820a8aba1d197103d5d060a386ed283a44043e396d109b15cfe44191832a095cf6325841f10795bd621196f4ae7714943935739a50a2212b9bc1e9065d139e0a9842d09cd5cd60f49696976316ec5d85727ae4e0bea9f9c2c527e6538ab99c73d232955de1099576ae630e74b29572f84560e74153827ca8670e74a1956e585aa5b92b32c22b2cc95cb617b868a8e17191c20f870aae573f7c77f816d1b715ca61be867f0e555c9e0e581c703e551fe374947eae4b45bc2cf572382aa552ab90c47125795c7e3e3971ea8ff51fc33c92c3251e5c7e442951ea8ff17bca3f5643ac86217ab8ed41507254966378865124b1400e03e9002ae371bc432891beae331adc39257179bb63c940b6900aae2b04ec0cd55198d425462b89c64d0b455c46314858aae1f010401f858aae1b121c8c9570b884e1152b84c55f0c86108c42154218abe5082b83d6150d155c162f7867506c9540e0f59502ae071acc1a586e29027204c2e2570184760df416c82db2d32180c216842b2d2e014401856ff807a058ab7ec9b1287d5bee2d683cb0b055be635885a2adef107c42156f58c96210ab79c5ad19c55bc602880530b555bbe3078268addb068c19956eb834607cab74c239035d50d62da869d0d8d161e31585868fef0b4c1d694352a8d17d6354855f084614341f687f70be959de16a9676a5e700b401792f2adcf10bc30843d9805e0f64b4256e585ae00c2b71d5510d7255e42d456e18d7216a2b6fc5f306d15b7631e8658adb70c6414f424da9d60932b6cc61b036616eca7b85750ce21eaab6bc6150b761962b6ad4f31043208432c56d38f8e135cb68c5ed25855b3e32686b50b494406376880510164b0c94785ef06d9373688081811b9920b61f6882d23015b362909672ad9740ec6cc81871dbd5b2611c81eb035d5b1e32883b122cd5b160ec85a4ad8705d46dc56c1805a056ab5fc10102b55af606185151b9d5aee07480bead733fac7af817d1d995ade3138842ad6b087c15b4d8f9b1e061c76956b3878610bab22cd951db6061c81a4d5f9abe3ff476781871b15357eb228f1b02ea357ab58cf611ffa05f476756af99da328c0c38cc69e1f059478756ad88461362b55c63d0cbd5aa60b881751ab9428603d807906b92f0e7c090a3099a42823fdd0a31b821fec0b68f0897772f0c5dd85b1177d2f062dd8bc0889f111c2278610a8930ebca2454f78c2a53dab53c755103d5a9631f865aad47171cb50c6b10b495a7e09b9584ad3b16b40d88584a9a308540f95443a3ba0a6c15182192d0d207640e8848a1f707bca6850ed8d72510a78bd0fb1e2e1284876569b81e20afa439c8730c1e138ab4cc68906ea1392b4bc29b24f60a8ab4ad5512d195a4eaa785d90b055a46b428083082a5a4291dd23b03e55a460e785848b271a7431c85b50b264dfc36345958c860fb44168594ad1f48ecb46c58522f6162ab45c62d04b616142c5841525255a261ae82faad0f038c15f47f78fee12aab42c58b2a9e073ab41c8310b294e163e184790a1e4e1444156818f361eca0e1c2cb038659dab3fc1ef2cb60cdc197802d2cfb04d408b55038c9e0a6ca8185a4acf716b432d56798592051c23c919927d159de11c81e9035d4a9e6719169081e4a9c8e784e4aceb18743498574ace759bc2d084e109c6121c2168030ace307b40d7566f890a10ac26f566d884e02f43198456a393109c8e4566b8062014c9c35669805e0f249c347c588d21f12b33c6150b7654b2b32c6fb25124a2aab7c6ed2add598e11185daacc308a4993565f8e621abc39252878c9e338c0f785ad250d597628b81470e1e1c342f585e90cde4812b2dd1692bae338ab2cc6970b76591a9b2c42109da4d92b2bc229054e462499396558f3221f29d2d3a52439594ea71928910bd54161629504ac8f0cec35086c6a8eb07f4a3a5599824e56623fec1310ff9166e2b3859a82af1bd40ab55f58c16) (ReplayFast.packedGroup 6 0xe4439e581d8aca1adc37885ff046208f415d950b0d165a141ed96e484f70e5c41281db25de09eac0dc21d03a1606616c823f06f9605e91f82b8b02b0f6c24852118c8648420acc70302b2196ac09c6a52a81604610b832ca88b2024a22580f812a00c2c06c3a10a3e1c42c05c03f05f54b365bf92cc8483090455e568980ea00fc03996888e83149439140558ed61d0402a8108b01316ec2d88b4ca577012495d47778dda1ddac03c147282219dc269580588f2051c26c52158c664852bf3c8512eb74a2497f541da76a5f9a3bbc515028e108cbf787c9100e507433b84d8831b051c211818d0eee48cc8c184d90cee4a92954d0390e3a40d2123c69f255106d6376975a8343081412381a10369600e3078450b003146c58b57ff873e0e9455057fd874e2ababfdc5131591490e8b79242ae931924ba457f984a2036c12757f7afee152c2a6903cafef455c2a79028afeb04b40ca9267067d519634d975328ca549a890d12102e638023cfc79f0e1d5fce1d09772afe308ac1d08368a8db1c3c38685eb28d95fbe11696f4a203440426c57ed8f7e0d02a3ac07d0102066a3c7c88728451e1e3c7878728e950963748647083e210c3e48887284a0d92bf5c62110855fa608781d92d075a0c25557e78ba2458abf2c63b0e1d063e088818e905b1aa441653018a224c02bf1c5af0f39118e31f80c308c650eabf0c21d0bb54fae9a193eaafbf105c2d957dd8c8e144c38457c388465f0a51ac63d0c7e28d2bedcb310b762caa5dec5b50b5e2ef2becc4bd0dc15f5e0b98e04afab18ec28e86a50e115f4e40b86950e8a4d4abe8c3d72cd9537e31d94df24bd4cfe34a933ead7f5864b5f57cf81da0afabe6d44f00b55f2e04d815aa493147c92457c7a8ce124aaa7c3e308a6553c3e255d38832574abe2ce0902da3d6abe1c64727095eee28197a98d4a497a7e5c1b31f955dae3979316ad3319a4380558ba8ca1f0aa1cc6af0e554ea63f68464a57707f495d53498826010402680e32561457e0cf958a877703a415f424184822d7c0db838915b509060db8adb0d760bf41c083572f76457c59a8b17036e2b6c1dd824114350eee0db8adb22be2cd40aa89390d420e0453982c3269221dc3d883bb2e014d260db8adb070229cc1c2918913ad0eee5938395287109060aa82fd04d6030c1d193490776371c120809f2d320df28afd3a92f760bf435d835722be2c1427686f70d765daa9d4c1b707022b6a9a4c2fd14360eec06780c30746371a8afd3a913ae1a340db8adb2692457c1c08a72a2bf0b0c8c488770f520bac0d881b323162d2a294c52922bd5dae39b9104a75306dc1c28adaa6930e04bdd524fa7fe06ccbb5887698f314449a445df88f2143495e42ed8a1a4d220dbc1df036e0bb43468a1b0bbe0e2c4eb86252f521bea2efc39703be1a3416486a114e62094b2987c70c3a177c3118823169611dc9d48b048cf3124c24083e488fb03dc3a842ed83be2d7c1c889d7036e286c1cb82fd06c20ed435d8b5905720a9c1c783572f7642720dbc26b03be0b2437683610d421aec17e86790dee1a3439b924f06ae5eec63c8393048a29cc5938b592bee21dc3d487b110464b0c17582ed2c8e1b2423e84970256041c2e1830f036e1dba927c6790d1a077c5ac8617071659944eb467983be0b2437686a12f9a5eecbe597c313ae29cc5af8b4b04561a44314924f08ee19f433c855f16a6193cb4e85ad2f8d5a7690d95510b4919e6348867910ae1eb4431969ca49f08acbe286910d42493abe1c1df2f761a8434797c329ee275c0d98a72af9b077c1c78b5eaf97077c1c88b5ead3b0bacb4e86c690070e84401477f83fa1dfa8dfc6f3237d0f6631583d8a2f313f48bc57738d4a5dcab38c2d52ce150ae310942aa95b0134a5654838836520abe0c72f2f810bd60d382f4af9310642ed807b08e95f1e36397c590c6460c94557c383be2d623d5c621285606cc3d55649ac924d3a365c7a910460bacb4e86caaec30b24bb08824af834a7429085f70bfa546cbdfc67d09bd5ef630184deaf770cec53957138d6a5c4a2f7c80510164b0c94785ef06d55ee639191c10e4d5eb604097acaf6f1cbc5ab57b58e5e4d32bd9c6292e1d5ec62849338af5f20ecb6e551d8b76549ca8e96dcaf5b01e423757ab902e14e2bd4d28910491e7631c865888c7118c94b879c8e931d2413f57a7879616b49bd57a594da27ac15389b4af470cec4f5555f8732557a412c2c910495e865a585bb16b15e7e1168364af3b1864b5556d78c7a5b5abcdc3c107c9509e8c19233284d5e6631d8658af2f1bcc2b3864f237d5e5627584ef13b94ea69a783e30b5a4ea424556fb8cb25bec21d5793891a124425d83e4a84f509c26c56f78c465bda9d5d3ab29295e4608082dcaf1f0f94248578d828249aabc5c60308ad5e2634782c9067606cca82976b0f8d591e3489646af0f1bb4115861b10855e06a799527079612b424555278d1e549ab90c41309215c7ebba85132e41548e1e5849083bf077ca9197812e3e59024d9c9b3071627dab20d64114e15c7e1cd82c90d425c7c41187b10f5251f419d86912c8e0bb4175830d0616080c0db876f00b506de0cf81b6acbb12bc29c480390064614b2e5781aa46077cbc05785a51e222c3e5880908f2143c38885e909b159061c589d4aa471a843469640a6df)) (q (ReplayFast.packedGroup 6 0x519c5b18c890bf215942b4841307ca181c22a85431173039cb8a43ef987615942b4841107ca10c49658bcd2bd61d6c3b5868517fe12340b1805b2b2a3072048d8610ace02441f7946718710fbec3085650ad20fbc20892cb07ca10c4c318bd701de1a1445c9869183d22e6af5875b0ed6016c60543ef87de61823abc75d01510fbe2b382afa8ce3212048d8610eae02443b18c8b08020f9c30080c10c12159c5c28c81055e0fbc45c987b18b60a8c13c8a2e9173620c18f818518410fbe6408c8b0182180430485650ace319414f8277145a28bc2d78a30855f320460780371916100430080c1008a18242b28c71041e04a445c8c65053e2a7413b83ef055e16bc51648b998e2303c64580410cf61a1c2b2856730a6312c17d82e714f229dc45c98790b62084c53d86e308264afa5c2cc0f0d0e159c2b58b8510b661ec5c48c7130a6312c17d82e714f12e262b3895b0082613442a4b85991601140608c65153a08345c2847d28d230825c2cc8b041a00dc30385650bf215a4638812900ce1ffc6478bd9170a104c09d83e52b9611525c2cc71191619ec2b28567190e1b8c3618b89310e2e125ecc52f0a9e58a464347638d0a03bc61a848c88fb047c23e4091882a024406980d717b24b2c6188bd2812315942b4841507ca10c4048875b2bd62f640778c330d0a066c062c13b09190246062808901222f64965815d1795031661785650ad210541f28431018a1d8c3ac80ab17b24b2c3b58565082a159c2ea9371043a2f545e79623178d30ce33d85650ace15442a685d126e21b825ecc16117b130be2b28569082a0f94135985b185e316c13a8c650442181c2fc845501ce4ecc15b4c2f84d6616c20a92cb186230bc01a8bd104ea2f4a618c5650ace4b42617cc2f01de09acc2d8415008a314c6198c55041630c462e8c358a9a5c52619c5650ace4dc2617c76b04ea30ba618c3ff2c5530be2b284150ace17549b892d1043a318c6239623180d1d5e2b285670ad230ec20892cb07ca2f3421880350112034c055875b0eae1d84062826b1866616c617827525a230c2619c76b008a30fc2008bff00b6307461a8c330252083c3a74c35986a554e18f9552986b30bc13c94691869612e34285650ad2612c1f252418c3a1a4c92058638ace519a965c5650ad21044c314b6996d24b2ac52c133287d48e602780fb2471628e36a85d096c7116c6424add96c6051c56e58a1882e13225c1d8871705603e13181d4a47315ac2b4803d301d0a1e10982872471627e04580db0151627614e83b2b137218c36258998ef21da4b115897841a56cac4ac0890151624e1449378b12309ac9b1410981f20422933c2230db6499ac47c28924e9623602482030e85002e00580a8b117152c2394109824e0422c44cb2b03662722c43c5b10b5e2d52c42c04d00a20a8a912c65b244a6092c24c67b0aca159cc2486deb107159c2b5821303e9620608693d9809610049ec53e7828e13fc27593e6b0ff02040418354b0fb61545ac587b990a61e6645858f18b54f1630e86932bfa4f12c3bc13d0db20d72aa9c5670ad6554ac3ac21f2d3561ce1208b5cb0e32b6c1cb8abcb0df1a142465743a8565d0ca8258518aca15acc2845d78aca159c11184150bad61b610b81f2b0d750ac4088877231161a6099819b0a9a123226ac42309a9619e2a694eeb0cb03ac042586388960f92c30c6850921617e20d8458b0bb0374bfa4c7b81be0212634cb5307da2c5a627cc4f18d2092c5ef4c19989e31ec1738c18b0b7085c91c58598aca159cc2bc07d00f61752c2aca1b054e275ac29c5650ad6096cc28c21903a117d623c85f4b09f0e3c39b584d8d0a612e209848cac9b0024b2658498dc2106c968557581f655d2c23c6e108361752c22c41708e55d3e114974ea4cf106493358438842108c57956b581da5ad2959c417256551c6c1285bb28e221da7e7cfcf19e2092c7f75841941a0a9c4e4583f81a202aac1ed0cb20db41b41258d2eb07718b42e38584b07314dc8a6583790da20bc8c058358d5e1cc4a8d58339bf2116c89f5831a276455c848872d0b1e17648aa57ab89d65eac919874525ce19a4c1651ef883e17c26a5c64d0d6a5bc26a4cabb072e28624afcd4b23de35224aec95f12ba00c2ba2cb592e7f147428f8b6c9d23126474856df9622146c59056818d66219aaf4c0532bd158ce30785ff2e7d09fe93b968104fd063e164818ea59f13bc8a9520b83b25d12427c423109e4b3c90851a1826a50fa3eec883230622143d488870f2e4b7c310822b058a1a5c0d9942b2416093c17597f905de15e4202820d26091d96b6f91a087df019c3a787dd0eca58cc1f7427b8c8a09eac17c625274960b62769350b057146c0888f3ea7e30e649f857858846177c9a184648e23059c6ee436d8a1e11e4bc2942706da220c2f58710ad5b11e4b5658298d4a147438852118d524842b83c6f30c0e10b4b8357618d461c4293cd2790de61384272842b085a14acb7286b70d154bbe0f6963e8d571aacbb044d58a2a135213ec22d04fa4bbc8b8547b8aba187491b92fe8e971d2c1b544418af2204443b92fe887311042f18438a4cf159c2b285d6a43b499c0ca487f90fe4874335947aa43b4874332887eb04f46540f958258c2e1beaa8fc6a72a3d608e335836a878f16ac2d283c72bad6086314873cb03f) (q (ReplayFast.packedGroup 6 0xabe048986130de0a1c157984b0086049c01b843100960f9c3a184010c12307453c875b0ed6016c53d8763185656541f74a7b984a56546164a7981226184c37984b0862010c2fc860708aa182460e80090aca15acaf59413048a2fa43b1981b189d1d8e2b28567314518262b2856717be628c5ee4287850e14bc0488043024e0024c30986f08264b2c3b181372ab648e46428c2900960abca4c87b90eda31946478609099231c435d820b14f20d123b1d86125961d8c3b787bf0eda02440218127001261bc6328c21191e011cab88c850c1231c41058a79067e05b40b78165060a2fbc6408c2918b6037caf246098122010c093803730c22a64645860917fd29e616f85650ad60b9cc078c4a8ec7010c02d8c20855f618402180910ed25264c2584310bae016c15792cb0ec50abec378bcb2b2a2f22143c0910086049c01b800930c2612c21882af25962a5c53c8c2f050e1de43bd85d717a6625c5eb42878122618415792cb00122a5c1434a798122618415792cb00122a5c021812714f629e4ae0809130c2002454b8043024e612c21887690bae04345ea82df05ce55745e74a798122618415792cb00122a5c0218127309610c453c4a7b81226184c3782af2596002454b8043024e612c218926714f32f74521d5c10baf1d643b4964d01550abe2eb8c8b148600241578a79041e083463142afb0c2159c1574a798326010cacc80908c130024c3798610c0218242b3856b03f6317c53c81f52db607ca521d86f027a17e400485d730c2612c3038455082601042b38c651916083405d91c318b6012452182af88020aba521c09130c2064c2fc984b0c0e11540218127179a11f43b1cc29247230822ebd86f30c21d8c36d85d68ec76184c3784130aca159c2ea821d008631c4625989903260244143c043024e06520c9c0090122037463240c581ba0652021d8610ace519c6058c0f01220024c30986f180e0374c2584310aca15ac9658bc7008630549338c09025a03140ca87790eb202bc122824b3036300a062d86130de6164209852f08e5010ec30986f25962f1c01a80910096002460380dd309610c420980410c0218242b3820d08020314604813d170a010c60280e508d2163c14e8be32bd609d43ad8a4303261d3a062c00930c2301c10692cb178e00d404880dd309610c409695b30eb657acaea8be32c622ff2021c40100126184c378c07041a4b2c5e3809100960374c2584310322010409e804317c60134959821b1806092c9078163024255d45fd4043b0c261bc209813d0082470c602858f178e0024603984b086218043048567018257ac13a829d0eb622ac3c680852986086c0cf8c0280136184c37984b0826010430385f90ec611540788c31001230546178c0b0086083c1018c092b8a3012021c09100126184c378043181204b43b18bc701b200d42098c31182a29ec02584011739010e048876330c261bc0048bc701b200d420985f93096181c22a8c31182a03c4218804126924ac45f1804f0086014caf58bfb18161d6c0909472801329ecc30986f08261d8c61880910d0e159c00480d901aa2f745e29467050e4d245eb8bd130a60bec5ea858f179e0b9c54484bd01890026004875b0ed60244093810d05be51e42fc986130de612c303876308aa03c420984730a9612fc25e926f18310026c3087630ace2fc40048c331873519c5eb4c3397e2002404898610bf2612c303876308aa10c460e95eb17d761bcc30856717d6519cb188c2697d755c45f54bf1b0c261bc20985f93096181c3b18455186210c40488bdd183a57ac5f4cc2b2c622fc2004c04b0122049c01b85f930c261bcc2586070ec611540788431082601042008be908fa1d0c3a887690012043405582df179251e40278bcf2562588c5ea4be98bf26184c37984b0c0e1d8c22a80f108260104107820904062fa45ea95c517a12fa6c30986f0826612c6188431012257aca09824530a231141438be8985f618cc304c1d81b25264a2795d494f714bc2fc986130de612c303876308aa03c420984728ec761849658c0f01226184965876325d2049c0af856b0aca5184c37841318962fbc61480452ae230c46428c8b041210045e647638122049c0af80e930c24b2cc37841300821a14343804d01260a1c91480f5020a04dcaad80850ec632140fd822114f61d442008c8a94f70244093986130de01340208093245203d4083876f0f7e4d242b5856528c24b2c53d8c4b05ce31c25ffc40124d129eec3092cb0122017c9748c71050e0cfc62d830114f632025fac10d0ed257025f3cc4705f2558a5ecc0e331252f3607c87509713088c9364b858c0218242b3856b042a07cc0fa91c3063203c49cf44b3893a12ca5b1c1952c3e0ab254bc0dd01b22f4a549c49d06491d8e025804918ad0fbe6118401183d03162b38a930ec6621c2dd8a96812302441f798610d0a031453bc54f0919031653b8685018929de0cd85650ad201f453b4a9d8276153c0cd4a998dae175a048d86107de02445f38c3b08220394342988b091929ee1448c6694f3013402086070aca17e42b48413027a0f9463d845487df02441f78c4094ef0f9430385f901de55321f7c3ef30c11d8e2b38a9915250fbe342848d30ce181c2fc984b08aa52045fa4091b0c202443b183ee945b1854b6a4763b0c21d8c342848d0ace) (ReplayFast.packedGroup 6 0x24c2019c03f0082161a00dc8bd0036248430b804100662514248894108fe5eec4a1888309d61d1437f4033980e006e01e8033003600fc020807500ee22f45f884932606254c45f918b08a6176c2a5853f2fee0fc48b190731a6e3ac489a81272286082406c959e917f010424984ad117a2fc44a99303124218ec01f894b0d1a303ca3285ad0b12251a45ec9210c762fc447f894d120922ee30f889e916f0b0c602489d910e20ecbcc4899a7fe4b548bf461f919a187c498804111764b8c49f88b7113a185c44c92ed26061bec37f8695117e13ac45e48bb927e010403a807300e201dc54c801711a2124c248868908fe22ec03b856d17a61c1c01f804100ea175439c852312cd22ee3598ce303de1b6ca678332913301d4039807100ee2a645e9887910e220ec8b7927d1176248431d97a92fca22641ca8231250d22ee5e989732f52267245bc07500e601c403b8a9917a622dc45d927d12e6489c4ac48bb927e4bb4441874512c122de49f92ed00ea01cc038807715322f4cb028ce30b5a22dc441874523124bfc46048b7916e61ac46297a9117522de4c997a912e1187e46688d50aba24fc9768bd317e2234c981861f128a250445b89430d2e236cbdd894891b711e45e986a5127e4bb445b86e9110a4b0c162838911cd187e49f930311a62fc49768071007e01dc30f896d12d622ec2748475072241a40d988988c3f24fc9818bf10aba4bb45e9861f117e25f434b88db0c76263a46dc479127e4bb445f8bd30d4a01d4039807100ee2a643748709110a4b0c162838911d1187e5e986a50c3e2fc403a807300e201dc54c88db129e1c24443883b130a19642d685af19c6260a4a7cbd30c76261246dcbd3002e005400c801b084213a49c2863b0c8e257246ad7b3127e2f4c039807100ea01dc5f888d312e225fc4a384212606262c27493850c76264a469d64b180d227601f80411326162c316889c88fb011c23e48cd919a2346981893e919b2f4c020894f11a22354281849108ee11fc46988db12ea220c91992e7180e23324a7c90d17a601044a78987110648cc6038bf10922241423b92e711e1261e5e9894f17a61a9c384864711f125d631d87c317e2234a4b0d1891165255e31d86172a8124fe5f8890512c22f4c4ab893f11fe143c9a5893092c3010424984ad09221a2423b97b317e2255c482891512421a3c2ae8bd30d361ba4039807100ea01dca3295271532143c4309689117654644684957927e2f4c020897512ae2654bd989a709222d5423f863b129a261a4abc56d12ea2f4449f8bd3003601d403b85db12c20fc420f85f12746267a4a6c42109da4e1249fcbfd17a600f401f804100ea01dc49f894b2316302c4ca493f97fa2f4c01f8041127e255c4a397b30b1225342d689490d1a18ec607c69b0082124c24884ad128211fc362958b1285255e383807300e200f4019801b007e010403a80772316124c229854b0a7e176c4c9897107e2255c69b97f722c63ac489a9143024e03642e1959e927f2ff45e9803d007e010403a80770ada24fc605c49308a6152c29f85db292a254c4b3d29522c5254e383896712a524fe5e9869b181612b449f88612a4e252249fc94117a645bc913893e981701042494997932e45fa604c66f24bd2ff6039804100ee2ff2603c071007a010403b847308a530162ae92c497a72f4c49c4c03895e1a7c3644bfd8992124a400c80126ad2fee23c86172a212fc602092e297d3185c37f4bd380e601c401e8017002a01045f48bd30a5e24c40cd816309220e245f7c47f02b52f4e5f48bd10082124c00b8015121a24c498197c117a6056c5f796fe97d32f440208493007a005c00a8be9121a4c0c5e98bef17d6058a5f7d2f90a9e5b1cbdc4be98a5e01040398071007a005c00a819b02c62fa45f5d2e302b52fa601e852f00e601c40cd81630dce2f440208493002e0ebc1c0923f28122f4c0aa838506ea22cc27b94cf0db22414449869509220cc447f84eb27fe11dc46486ad058650025f3d2830be6601a5f1c62326c92f7e0c081791db92f766cb817d1ab12f5e344849097ab056cb7f4bd380e6010403b849317a248fca04854109912f460208bcf8cfa12425e5cf6328b23b425e4c209178f1014a594bc5828e20e426949998c6609a244dc61d0c4a226a4aac55d107a1e44993494f9332253c28189549333141c28c896c92af266428c8956970b4bc4a15497984620afa4a9c96b0a32254a4b3c9790a1e259a4bcc9790a26253a4b3c50d12cd2a6654c808523fa13dcb638938953313dcb638a7b12d213dcb638a7b14f12a5e028804f0d1219f419b4a8980a201343078603054529ee28e851f12a129e628d897a881f085c20794ae8ec71024bcd4609806a0114ab34253a9b2523412943ef94360abe1d089fe850f12ec2ac81632dfe6192082c2d70209064e105985c812303449ae40438d4e0b241b64009b0c202440048043152e4b2c0c9404381226184c3782873096010c0938009086215942b583ef055e07ec3048c1d151229e43ad876b021a016c16f8a7b03a61d8c62294d72aa6308a544c20d041e08245f38c628c1361bc0048bd3041a18221f7c28700866184c37984b086202441f78c1d2ae22f5a1f7d861050e17e4c25860708aa010c218856717d60fbc02d876d0eba57ac61c43efb0de55c460f9595184d))))) (q (q (q (ReplayFast.packedGroup 6 0x5415d4c33802a470a618c015236900c600a8030810b00540424a93824a2a4a511ccff218a10d485a4a1d944628744168a1e92cb26244bb8965105a2682617c1ff041641fa616c24b180d10be051842e9857591c4c58860985307dc1bd82170dc9309ead49590984b157434b82c310ad308e342867d0d0252a23cfc79f30493086328864d03e5307e4329826983b005420b929098334b640c281731dc1063e1cc818e981f13e4a9c4055806e0152231c50908c517d632185f492a705d44a949438c4a250a49cc1391271175e06c85d6981b1434bc24c0b8dce51ea1b6c6a506d909f61ce827c831b0e740c64c0780724aea5fec52f25992fc637597ee97db1a5492748f1809623c2138c4e904e10abe1d482ae970b08ac5c243c78c060f1a5eac647301920b6321882c97a714449f646ab872e1aaa5e8c11f27f1253e0bb894e946b18ec51a4ac58dda59e254cc39d2e81269e301976693471a44b6c499f8d7259fa4cec6e72ded1eae34b87aa932b1a3ca9049938d2a590a4c7c6eb2de9262e3489518930f1a3ca7b46078c0e57d24c2c03b2b3d260e30c960892ff005420d8221257d25f618f937492eb25d4808903d0316366a4bac975224a05cc704497582ee05d46ef43658e8a460c16294e30bca0d9205bc62d07c6462c0e28491002a0f8c24182bb246202dc22b47f588f212aca0387ed0fe903fe19b832f01fe59f24b9cf5702f238124b8c1671ad125b60b28f5692d75d4c98494f29293252449e496782e6061476b496188fe14ac9de4959823e53124a4c8fb1222141c03580690a5625244aac19b2051254e0278946929f0134027894d82e605bc6b5494b80d601a40cd4949809a013c6fa894782da3d1a4a2d357268621b24a1c22b30461bea4a0c0fb2a564de249fc30113f5094e0cf8252927355b40cd493181c246b2494c1352b0a52ac08c4921802a47c492b491b88ae1154208891581ca11ca486c6470a0e108c22e48f9802a574a478c40100e923ae6898d390d8634ca470c6150c2e2b12468c3bf07fa0f4a464c54d290d23161a69476918301f403d85d891771a7c31e83ed0b6a20be2c8882f08b922ce00a867d0dba2de411193be913f0cb4a0f8330913700544d8919a9127065c0b1487d882e528242dc1370991209601b80351961205630a869f095e5472338c69f095e549a30fc3890e79135e2a2846a88bf18f441d87ed2ebd0c2e41187b10d420cecb23830b0b5a5b121c3c41f0c7a1172138d35709f2493440a965c84db186c11482a7049d06d6161833b074901de3198237016e09a203ac03928a901ce3e5928f101221f426b85e30dfd01c611d829a8083005404292b104421b7a01fc01501e2466c95886de80670cc442d8332802f005402792d2802b005c00a861f113e2384019980b05820b2c0208397119100ce00b88e1006619c4468804080670ce401f8929118a00cc34994711241010600b88e10c3e227c11688c500665d6c1b2403f807e187c44f801525da232446280332eb6209201fc01711c100ce00a804100664f5c48a40338066224a01ed28922e900ce019803d1176231448a89290d1a248437d863f054e230443c403d802a4bb400b803f008224542c485c7070e2482019c8c5007e0104309858b1135005e1c08015802e24c400a88f1007a224c30f889f116601c42d680331242595c48a4071924222ec00a88b3002e18fc49888f10d2a185c01e8893054e489201ec61f00e201d415e803d007e18ccb1982688037382c89382792135005647c80151175006622d90ba802b005c00c89a30c4622cc34a86e70c9601c403b843108de006c00a861f019201cc03a8271018635345f6826d05ce4d446e5887910e25bdc0da82bd06aa23ac6dd83ad04de375a138c07100ee10c423780150c3e032401f80c31b410066462861911661b9c34a80190df509b601e80411bc210d465440198c32192c20f807100ee10c4237801b002a187c06488b3003201d443c88710fda20ec32f86590b5a09c422f8bed07ce5cf4b89826d03e636c2138c6190c3e006401f807504ee09c413a973d18b231fc6068c4903e20c641738c6e920b0a9cb3048ff8c2e5cc2474c617072e594a473c5ad2d9d236e0b981851d992356a8687c691a70b9c7df48d18c3e0e7444f48cd8d6e0eb497048c5802e24c245fd5050366465c91043878c3e227c44982a70c3e227c48d88e1119208b413d401787122fc40398071070e066c00b801517a922f639285f725390e9634b940e8037006c49c4387a6060e1a1c6d5bf0d160bcc98d43878c3e227cbd98915071e22cc30f839125ca5ecc44981b3125200fc03a80771242176c15385bb20a10e0e310895480371ba445d8649003622fc4908383074a0e7c46488e125da0e1c4498229054e22f21c1c8bb003622fc49086490dd20e344498229054e22f41c192ed11c25d8c46448bdaf66245430f807100ea0af401f88b30366414c38188bc871b22ec00d88bf26062434490838d070e22cc470885f251e222cbf2850711f122fe494869b118a221c41d801b2f6622ec3248921122a18542dd865b054e224c1c68387116622fc47048c5ae9222ea460c83b007e0104b8785890c2659ea45fc2c528f922f6bd982450c3e00f401f804125ca22cc48a8621036625546799047083a10cc97a45879cd614dc734401b8036) (ReplayFast.packedGroup 6 0x6940e7536b825604bc0988e38a6cb33941258fc4a6a3026c050829ea157101c0978535064942a69a88401080a42ac85490ad078256829a8d4b31cc10f3601b83cca69315fcb079596a63f1064239531ba5460fc2981d4d32a7912d624e80f709693cf6a25823b0762194479e52f98dce4fca97ac431018611ac813945d1be522ce459848ca5e3193cb514bdf82ce2f7a976c79b28754ba60a392e79ae63d7c0b68eb6a5cb157416286ed0d525a9c90352e1835607d296ccac102222e5a6bec10f261a05940b68d7ca5ab36447ec82751fc94b4e094812d1c1d4b367818f391e5e386406e804b07fa2f327bacf951c5a0b9c7ba52cb835616aa382c7050bfa574255fc6a70d461a9455f52c581c6021295fccbd01b6399a95dccbd01b23902959c04f00a20cb290ec50b237b0e84a828fc3a30a5f92546c051042e0212543c1a703a922fe16288be950b08acb694a7f8c7e18f431c8a2e94fb29fc27e850314f929fe542850f14fd2a0e5468a8709f22a0a3f7c0c30fdd38ee107812d243a0d1267ac3ed18192ff62858bfc96ff17fc2fb988493c300ec01c803519e9276e35885c72d39265e16297432a0a16b43e487c70dca4b7c3d48339132d27664ec89e12302276a5b4c50b2379279e5bf8b6893733fc47e182e71c7526be016802f05b91aae4f389af0d5626e25d3cec302da35fa5b4cb6917fa2e9a958ce8105ce438294bc50b2fc94a560aa8c3f06f94a46215842d00614a1e7a5945f205949e6a2f8f2aa4e73d6ca349108a4cf082c5ce525788563202927c0090d15490e03c8354a47711acb18926aa40f16bca1552038d3e484c41194210b22125436251b9aa66091a8b6d16d03e146d631f883ca2db085410b86dea2d7193c11d83ab03de512c79ed69701360a8a79dc6af232a611c36f4ea381024f72748c21d04460bea3cec6190f393a1e311950f26ad323e1628c0499175c84246405585f2073a001c007000a000c000805529452db60699572913b00d406d9268896704941ff84b2907f157c1f6883e904f16ec30a8a09104e286c34d8b6d141a2274bee4b6d904e286c34d8a0908fe5b5c426881110465e02413cb6d0e5e5f044138a0c96db282450788151415209e2b68827262e281a413ca110b761854375855d0842209c2768a19071e0e441c489eb135a27fca15822b103e20f431e8a08904f28443478827143260b443c883b2dae2822413c82708624daa413ca110b761854347929d0c6226b415c8b6d09ee322c21088270796122c23b84d1100e4b7c1c7942b13d5322e27b84210c2a1bac2ae853f141611e42688a09100e18f4b5b90c5049246e25b6ca110842282c49b8a1b276a2824509850d117524de31d87c32cce221a48cd7ff13f60e6c4ff491384565e1c3e48368921b2bfc1538a06920701440d18c5e91fb1ccc9a648b18aca1a2a444c39f28b51c3e387929707da2432387c4fd11121c3427e888911621c3a47bc6b10b8e1b7a458c6a509fa2224bf2864716d9172635885c92615223e1c78a6c8c831904bb048298e5e53f42fb87228fcf144428a8b068fcb48ec19647df84225baa3d6d59b017d1e4615396a487bf03c43e083df08e515e680e8537227115de79e85371e7510fe13692430f2110e62bc8919124e23f4485843f122610e43d68577123d1eb63ef88ef111e002440f882922de1eb43f2892f0d2613ac481949524d611fca7084f7029e054c46f927d191624dc45886af1892219a3f2c62f253a247c39697bb126d1f7e48f85af306e23da21cc9130fbe23bc48f85770fca10e23efcc8f125e18bc94e891f0e5a15dc49b881f0a06549221fc90b087e24bc31487df126e1cb494e47df923e1f9cbdd4439806a00ec21c443f921610fc3ef89028fcf23dc44387ed110a21b43f388ee8fbf223c3ef88ef084e0f8c9b084c318951f9e909950123011f7e01d862309de23dcb0487e710d910fe48587df11de10fc90193568fbf13ac01d803707c63a1a2bcd16b124e481c3ef88ef123223f42bc8885249e24dca06916d11ed15e640892130af2244c9a785ad23691f7e2768421087e1f7c25e924d006e123423b88fd09263a8c26894671d2110fe311843e8af300e401d861d0af1493e32087c2a47312f439892318d5e1b82915c0eb08dd48a666b8d33093a349a910c41108dd481e49391e1120547f610d8354a3c312f4a7351c3acde32028dad18111ed466eb2a8250a2db16b4416516b923224bc493916b072222428b5c733006a00e448f861b269a244c2bb88290f320944115838911bd15de30a8576a08f460491592269f7f180c94c4cf387da60aa64dc5ad0b21323e01c803b278910fe01a803b084213b421f4c8b807200dcba64577807200ec2d7857699131484a4a45798d2615e2643c02f034a113c1f247eb9936627a22ec6a907da190c286842308f21fac22e4015802a4aca642c0153039320600a970698ff0054af44c7b802a49e2638c0152a9d055e00a815698df0054b724c65802a5c02631c0152d991f1600a87c498bf0054b394c5d802a59aa4c0c0151301316e00a961498b3005495845a1802a168262bc0152335315600a91e098a70054a9d4c4f802a4f02625c01529d1312600a9272988f00548b64c45802a4c7a263c015098d310600a92be90ab005442a4c3f802a45aa61dc015240d30e600a92308577)) (q (ReplayFast.packedGroup 6 0x244c56547bb85be003c406852f0f12048c105838b071e0e0406e80c52fea1de43bd82fd06060bfc3b487bb021a0d1474090751c5e0ecc14a8d10a0eb3a040a0815f198641d4a7d93311ca6422630b868d04964e444dd5075852a30560b68d52901b082c00782df20ea20340949499021a0bf43b787bf068a0e3c35d873d1a723d72406c00f20ea082c1c78381182a305c7108e49025a422471781691d02203419494d3022e04dcb81873d1d652036755880d0a6e49fc753480d81ba2b3c06290970ef210c40a3880d09e1422606e820b05be3aac8449246a12f243c4858167173a354c1fd93bb1d3d422617e97f50a6e565475350758a5e082c16f90750252526408682fd0ed21de40628d391dbd41d6297820b05be388472480dd2fea3abe17e8d39984649fc2464d1182ce354a5edcf1d02ca05b47cb8dd12c6243da3c4c12304161e24a4c805b060a1da47ed877901891e261058e5b1c920c14c2e448f882e123a195c30129310c1e37184c3022907760ad83b30136028414e400f85be003c02881dd1cf605840ae8d111f2e440c06d80f90116042c3b6875d2ae65754ad5824b0862439c8d390f701de1044042819708e9077600782df03ba0c1c17e82cb05f6068c108838b02c205740e8934f0246011c1059499067e330c71787bd113a0fec0be81791d3e3abc6a9854727750c1e0ee8381001e0e3c0b0815d05be0cac3c4805b0ede1efc3b6875d072a0e2c091820b29320d1418382ff20ea26ecb2086ed0c2e1a349c886fb313e21dc5ed88591a7141d616f820b03ba048c1c0800f071e05840ae832b0f12016c3b787bf068a1aec155847d07f6422468a8d39049641d48d582f7235e0eda844c6890cfa120417d91f723560fc42d14d398d7605841c78d391a2b29dc39e47898416330c3c48e2e8f6f1c7439c47898f12092c72994fb052a05e46a94789811653a43d0432b8656016c3b787bf0eda1d74091820b29320d1418187891a2a1edc125905b2356445c844855123294226a4c83450d765ccc3c4432ba9463a020eec20b001e0b7c0ee82fd29320caa3dbcd15313e3e8a195c009182e3884195930283bb082c1c781dd02520b7c086876f0f7e0d1435d87b728be3d723dbc73d032e154408c8f488f131aec1208737074e449a0eed45f1c41003ea3b800f03ba043c16583330cfa1acc0ae8c8b091a3e5c51495b702fa150c87a41dda8ee003c0ee90e122160e041db871d220e05740be8f9683bb05ec0ae8f96801f51dc00780f7054a07fc1c082df29960c0c182908903ba426ca3b871d212e05740be8f7e83bb0bf41db400f83ba396ca3b82a503fe52a40078e8083bb51dc08782cb06661acc35b94ae801f0c1409182df067e1edc3c4877307020edc0078eb30e3a535c757400f801e0774a74c26b0765535e09181130a0a126c558854f1d4d52a60ae94a382f638baa3bd4a31c42517ca518e21182e305416594a928ee0cbca57d84f1d65528ea5182fd295e517c78e54c99232286aa57d4a305fa0a940ff82df025204343b787bf068a1aeca2f8f5d295e530e1c7873ca95f15447a454a3854a07fc16f94a3293231d463b90e11e3a04cc08c94a986524c0aa51c2a503fe0b7c1ca94991e3a528ca2f832f8d6e0b2c19754a3a95252bc35d94a2a95f0e541d08b5d1fa62af2a54c39507022a847e994a3b09e442aa4cc12929920432840ce4908fa3b7a541cc391895001e0939499179a1db400387d707a129f653e8a82a0f71bc437787389b0f01240228d86a0ef012c0248fd683ff41ec83b820d03fe420283bd07b20ee080c852507b8402083c105907aa91b420c0ff90a6a8f7080c1078fd0a8f33f6c1008ffe971b2e3405f54738b021eb2a38c61109ba5afa51bc10d146e2342a30c5bb2e85516e8b4965b2af200bcb4254599d763d8c0b68d76a8ab0e8c4ff543ba87605fc0b4817b1ab150ee5e5816702ca35825efcbdd17be05940b58d6aa8430a4c9e14bdda8422f7c5ee54219ae23ad40c38f6aa83f383c7648ecf2c2e3b2aa09c121023e38da618d1ad033604ec3704a1daf9a02a24eecf8502fe42b24dec1290ea118c679c8f151c323cbc6688ebf1e8a04a421a958c8bf335340bc8e2a831b1cb43579413253a17dc39185430dc21b7411185ad027217e4377854709ee597c318934d2c965f040c8838f033205841c48355057e30c443295bf063216aca8b913315e6432c57a890d143a26f40c689dca26744cc697843522a5504e39686af02ba4a742fb85fd0e46503eae88524a80f081c1059052a80b355471881791c4550062749404a36b08b48da53fb8796582213fc1db0a360fb413f53f98c4a08a437384230c964fe4421880710f24af433493faa7f319cc33391fea7e72134b6e518f8c86463a9f6c3db0b114f8e20884748b9b19fc36f85cd0b9e021201ec03d06d545c60a3924d232e4f8c8b853dd8d5a11e4276955ea78b186441d87e3086e5e9c32c53c1876646529dfcad9108a2aea2b3c5670d725422021c14700854ea62ab855311f304e407788f889a711e428884d2a7471594316861090ff08ac43f539fa32e45bc164839b2a3d17ce211863d181509fe061864b24ee09fc3d985f3275100560268014a70b1b4c0565375ad8e1cea0ddc21904b60afa005cbd10eda1d743c281bd0376017c00544b7880e083c36184b6a6e3) (q (ReplayFast.packedGroup 6 0x1418380ef308a0014183889181de195ebb28492800b0024183813102520b7c08687710ffe1db43ae8005001e0a942978197033258a432b88911226454c697914d01b612ec25e85432fee05747d895bb2ae61334c1e89092fb6072c042491382520b7c08687710ffe14bcb14820d14ee153c340867d1a524c0c06d89131e8522460b083068caf04a416f810d0ee21ffc2979629001208342a8854d1926523c9818f5102c234cc06d8912860f04c409482df021a1dbc3df8005001e08341838657112240b2485c4892e5922461c788908fa3523c37194c28caf0c1c098812905be04343b787bf000a003c106838f0cae058c3e880db068a33c435d873c8fa30b7c094810d0ede1efc48587d09803101423e490b85be083448581292932244c17e95831dc1242e09482df021a1dbc3df820d11231cf435d83448fa30834a4786e30e7a40cc36183448caf4ddc075984509250c1e098812905be04343b887cf0ffe1db43ae8005001e08342979629060e40948169027097a12fc2a097f7071e1e2439b816319d2036c32b84892396405444e80012b55195e06d800902520b7c106950b2556195a3c4c38b02be3d9426684f108621d7c0c08d908caf244c76b4307826204a416f810d0ee21ffc007852f2c520014106830702c6195c2468ceb01b604a4a4c891305fa308c76c4657841a12fc2a58cf101b604a4a4c891305fa4aac77043078a5e0b7c08687710f9e08341c5815f060e0cfc81c90331ede14fc24480f92fee406c266840509e210c43af80591b36035c3a8433f81d6152c249844b24410c1e24684910a9614fc225903d1ede1d7c0c08d9a849303bc19f41318cae1e2409880db05560b7c1c7838b02c20574b2089cb198213ac27789c924d6270a098c7890cae0024007838f02c205740988e9b1d4232f4715873d0e72022c35786e30982092424084891d0a101421a95ab0eb61f441e883bf07e23a32124c6af1c563044a85868b05a20c1c70c824902fa1c7474e41318f1205740b0838b0cae003c077890b198a38c401a808b11221a2433e82fb0dbe56dc2498ea927c604c42038431269e02ac8ee8759311a3972485c78901de0e3c32b873d0e721abc48586e29123322c07784728f13195c0028e411c960e3c39e87390d5e1b8c26087890ffb034423947d389d627223c4c657000a003c7258e41071e1ce439e86af0dc6130435d8e45041a0b7c3c484891c7a1014a4f8cb1086a1e04707812300760d143dc87bd0fa6589493447898cae00140078e4b1c820e3c39c873d0d5e1aec1c58c011c8a002410682df2a165cb434584911c660b449bb83071962383c12581230f111ede168849100121124b0c8c488f130d14b2089cb0f7213bcbac4657800a003c16f852f0cae1afe2478e431d52154474c4657841a101c36187fc891f123c2a6854f1d41123e720854b1c950cfe23a93e3091d0926715817b1cfd0016007820d0cae0e0416f80dd025a0e3c1c58005006e0434a4c876f0ed21efc1a286bf0b821d0c47189332cca2252002c249001e083406e8381000a0e3c0c882df02c60cfc0b2817102de38c471487b71c590cfe17f833f0f12388c750937709265a7c24847898e721c743c08e1f0a66387219fc33f0f0238c40b48e828f03002439e87390d5e1b8c26186f12b8d0cfe70681691c29092616f800f041a03741c0800505fe0e3c096815f049200dc086949912261dbc3b482fd0f7e0d1435d85c10e7a1d0c9238cd71eae24cc27794ba84930b7c007820d01ba0e0400282ff071e0cfc023804504921e04448433f85be003c10680dd0702001417f838f025a0cfc124817102da05bc3c488910e7a1ce438b871d0dc63a746a880e51217130423948919d4258c46aa47899cfe58c46a342499c3a388c12485330e721c7470f433f82be0e3c10682df248e03ec17e833f0f7a1e044858407299e3aa23c0c73d0e721abcaca86e28493386470a81732c6234ea002c38b071e04b406e8191041a195c16f852f1c7603142dd86bf0b821de43bd877d2b321e041248163014e1e2403a800503711e26448874f11c624cc3c488949123237c49788910f131bec115919a849304b429780c50ef21d643be80dd1c761704361820d2fea05040af8bdb113a1e2400088e31266092405582c900792f6e6628cbd0a9632fa489c10d08fa1dbc2e0949092172274662480d82de351a3ddd33506891e2601a812d01ba083471d80c50b821de45ce8759000202a23b0c71b2c310bfe096890f1c76242c2e08b9c801f003c17f8fff01ba0ca673d812705be04343b48779032a2f6c2978c7718ea0e3c1c087611f2e05a40b590e1220e1e2419495a50dc61cf48854789876e1c748854761a20614dcaca90fc85ff2034091820b071e003c1c082df05fe1d84724805b0ede1efc1a286bb0e7a40fa3b0c20b0f120bf40b294990ec238ba3c4c20b0f121eeca4c8303060a05940b68f7f1f46360414a83b28f77059471747898246082c3b0805b0ede1efc0b683450d761cf4705963122b11d8674f963118290bfe406812304160e2c1c7800f07020b7c29787890f763924a4c805b05fa0c0c17f87670eda1dbc80787610f461d743df834512263db41d9829502f23662489c2fd0282057c677891329f64cc48448fcc9227036c8078c3d04d60a541568d99290a57ac088863d083e) (ReplayFast.packedGroup 6 0x49a48328d27182f16f4ace4bdb8a4a33aa233ce151c76119c7254577827a4aac1a595a888cf034409e800908ce083426486d90da6388c74b8c1b015a04844c28e8a88cf04f47108c171d2a394c0908205130a13249c28e88850f04c42358431000a0be416f94e7091a124c241841126ee110c224957908e6246c03c80d1022e0a1c73d846719821cfc0868cbb0ed9119e01b8127021a1db4233820d17fe15dc23e84070b7a348cace906288cf14946854287800a12342418079022e034417c82871c66383c7218cb11c9208241258047080e04949074287800a0e3ca73848d0906124cabc8079022e034417c8287041a119c5ed87390e7a1aec6888cafa9ce14925edcea90a6e3ab2233c0d10a4a32ba143ceab1d4e14dc7174131800a0be416f852f02620a1c23384ad082e152c25e853f1c7611bc85080d101ca03ac5ed8a770e7e083476c473f9f9a3b7c677820504961cfc23e4ceb9a66382a5edcbdb063225d2233c287026214bc00282f905be12342498481082255e491083e501a20394075856d08ce29dc660810d0eda32ec7e68edf19de092c0054cbb998200dc1068bff203e360476a44678a5e38bc1068c931c8a32bc2a28e231d523a5c2338e54995f32fc649820d197632bc75281751a9d32be0238caf006a2a4c192849b1d2532ee70f81751a7532be6598cbb195e119e01c8a92850f04c400282f3009e04d423384170a9612f429f846f214201ec18f8321063617841434467826a561424641318a5e001417c82df08d2119c70e8163026233ac256854b027a30cc71d8bdb14ee3a3c06d8cf09d1f3ef47478ed9a0463b84759c40108f93a3e7de90811f9a33bc7ed819f2c252f6e5ed8e4a9c7755e41f883c909212f6e06e8eb31d2e388c72a8bdb1cba10040908c2c99d7001423484671c3a058c098852f05f20e041c582df29ce123498d84831c7639ec06e80db055633ac6638ce7093a271a73dc0371cf6083453b8cc1021a1db45ff901f1daa56247e34e7b94ee3f3476f90212062081473d4e819a62349466a8e7b87fe11f271dce3b01ba036c6584e3b8a5e38bc649820d0862391465f8e3a9cf300d45494e77ab5a056a722c52f104a1afc7078e3f1527011c5494e3b8a5e056c04380c50ef21df43ac80ab17b632ccac48cae9c5f39247108ea719863a5472980dd197e011c01a83ff093a08141924131826a04c270ec46708d2001417982f902be02d422584930922152c09e853f090630cc00b8e1d1c5e38c602680c92dd20aea717c52f05be29dc5ee4e2997be3eda70ece4b1c4605947184017802e0d1c08a4e1b939a0a9c5084e158db21cf26fecf5d02da382a6c0c40708f9351e0448a1c9a8b01140ba816d24d2101c7a64d0b9a66342c6fe4d3382ea05b47ac4d11ae2610e46878d3b1a9e3544023849b2155343e0ba816d1c3d34360b68cd29a1714d47034d03998204343b69269113a035c6514cc18256047c76c4cbf824204bc70d4cb782da05cc70a4c93880e10047474c77a38e40c481083ff210131ce0b681731e5130f66cc80d72101305648e85b51259242ead681028263005c1a392aa801f1bc4a8595e10229001600282df001204c400790f321f231cc73a87d1182a0e3c0b0815d0e721cf46848f910d5e036c07c808b02161db43ae80a92b56092c872890b20a93056002800f21f204c47fb838f0e721e04608cf1502e205bc86f871d21e92ffe0258bfe801f04c400282df001e03bc6088e7d220a05840ae8d131f32036c07c808b02161db43ae80ab2b5610c49f190e89823003c0778131308a1f42489c9cb054e283a007c131000a0b7c00790011cfa441445c90ff082e4004a4f81632b2a58c4bb88f1e917314dc53b400f82620e2c1c78005001e0e043e8873d0e72105ca4f816318ea1eec39e84c3095a083416f88b91226305461e8c1105960bdc9558fc11d9e092c23e85bd0015304600487390de21cf43578c10987b002439c86f10e7a1abc0808127021a1db43ae8781187931d600486f10d5e040423f886702a611ac2398069189130f6152815b010e026c05480ab1abe0a9c27b871d0e324d4450c97ab1419305600487390de21cf4357820d05be272c1258a771f820bdc608c0ad0f022fd67f98c011d9d29de093810d23d20312489c73919c23434093810d0ed21de40ca85331a1e1e0438e8ccb02de340a45cce392b2a58c4709816d1a8904c60048005026243e463988b914ee152433e90f52606057478a817d1f2122e60028e750a5e0b7c7fb933d0ead04c62978009000a003c09885510a9a151c63e8e7d291e43fc8849303080e3c7c183c0f709364b22098c52f000a0b7c09887bb060e400473e8757824e2fd2183c005001e04c43dd838f0a5e0b7c2a594e7060d0f360958407021a0f343b680010ead1eee06e80db19c10c1e106830711721eec093812b1ff11eee01a810d0eda1da43ae8779032a3fe47fd840724d2000449987bb120d22e601a820d1cf239dc71c936b080e03145ce8779000224cc48387590f7713b40554307996e338468584072b3104c60af833f20023e640b394811ba500163dd8913000a0c1c098812905be04343b787bf0eda1d74007820d068a1aec2e088b9071e1cf48a98d2f01b62274000890f126613bc05547bb92260014098812905be04343b787bf001e08343e887ba9227)))) (q (q (ReplayFast.packedGroup 6 0xaecabc92ee899f035c6c8440988fa3b5c75f812725990f361688689016a31220d0c5d91a960212057c005071e0e2c00480af05f63a4400b86810342124c20d86d50e6e176c2ec864d038e15f46a5959b0575068674882fb0b5a15fc20a81d10baa321c3278125a662482470d40af800a04940b0815f05be1a2416882cb091a1b54a61852f0a8212fc08a80af14ee3d9476b817d20510496030868909020bec09284930daa152ca6141258896565a030c48d0922152c9bb4017891a124436a9492800b0a9416f8005002e10240308fb10e7e3a8469780f901b6042c3b6875d2ae60be4c1e40618e7e22e403080050812005c16f838f07160be460b847f179a30b432a820d079a04940d084070b7a34a4ace90668343016c3b68785023e011c23e889d0556336c6958cf72c8227240de81a1099e302a092c047041a0a9495f8e2b197a3a647288035080e049412587ea879b083470c8cd11dce036c12583cc98ef18d43d64c2d8a9e385260bc48d0db234525e6c4832a7922e62048017000a0b7c7d78e9f01f2042c3b6875d0e7e34b406d957304960be4835473f82c20182204c15d00c10f367a183cd19a1018600b8409205a018416f91591d42330c89f840d1c751026204816300c2001436c80170e7e22e47208ed700b61dc43e794c30f1314bc2a097f70f12409a4f4d43b1af205b475f48b98e7e10240308005002e0b7c1c78e150a5e29dc3eace1902ca38aa39fc061000a1b64004838f05e61cdc37883208b8b1bc408b871729a50c8669c9469063e0c8407f94aa8813018400b800502be56542e282df05f210241068ce91c823b5c7e480db182e11f22e2c005002e0184aca82df071e3854297854114ee38640b88e9c8af33d240b79116837345540b88f48833b1034264413191e23a32084c4072965018600b82df00c206e481640618262001408482f9071e124c030801705be1cf435d9579033a478c80e8ed71c8212d48124409985a1cfc74f419d81ba32ec106819d024e330c086876d1e7244dcac49060833b32f474d8e99197e386401a8537080e011c95a4131891a120cb3e80048213005c00282df02be04c48168fb1021210240ce410981ba0834750914d006e049c08484070ed22f34c468059212605a463382952231102664e8c9f125106e6750914d1172454a0cec1651eb904c663b815f00c2005c002848d09261204241838f0e7a335c35d8353022a02bc0988ed723c6409425a89e882630be41c7873d06a6045405783510d76083416f8127198604343b687d50f0a04c42bc80530812519c042858d017602c43b180310ada06742e281b9080e419a098c131015d335e1a5873c98ef005c16f8e9f18ee40aa661c037041a037409398808af315e489b4cbb9d3e31de53b8c3da2a214dc8a54061a9ce005c00282a505be14bca4785550ab61234249848300c2083461e91a102be0e3c1c097cb01e632ec35f957918ee00dc09891e320ee340a63bcc9318ed32ee10682a505be0fec2048c77006e04c476b80471a0531de95f8cbd1d32386473c8e8c987b123424184930a5e59f405781311dae478c8128f652b0e12744f4d579203904c616f8a76815f38ac72081651c31018624684830926005c2ad8555291e14bca738005054a0b7c616806102c60e3c1c082f923425f2c079813113d21afcabc80af197527a616f840914ee38ba35fcc33042a01e41a483530e6e1c6438e931b26ba168c9b4837a80c3001417c8017185a12342418681092600242ad85550a5e00141c7838b00c201f4040808308120f841ee81170c6a02fc74f87ad004e02bc38c89e923f10186246815f071e005c61684830926156c2aa948f0a5e001403086bf022e55e40578e9e985b037481540af85be02ba4f4c34b0e6d1afe0028017291e15542ad848d071e057c03084830a5e0b7c61980df2c6a3a7c53b8131a3c63f341028c3c80c314bc15282df00fe0d241a981350e6e520438c871d2636168c9b4837b1d3e30b410280af00c2037461e40af94ee31da00bc13101de30d409880ef092610442398131091a523c24980ef000a04e42088c332af2120c00b815d02c2064417982f907160b7c2a886dd0d7e02bc662876d0eba27a406d82ab2452271a4f4c20d082230ccabc85a90906005c6618ceb13d133160868bd102563d424f4d221269e331412589cd0b7616bc4f44cc59dda369c0bc8f789987335c7598d26815f10446198483002e0b7c662876d0f0a02bc06d82ab19f2518c67d40af85be120c2088017198a1db43ae80370a5e30ccabc8481015e013404281fb198633ae2378e310862021c0554cc399aa34c46928cc3152502be662876d0f0a02bc2188c2d07ca08142b681bd2afa092c67d4cc5821a2f440958f4e815f1db43ae8c2d015e081474040af849602ba661cd3107fe3492616cda51dd605e47bb46bf9976324c35f8e231caa331472e812501b630b265dce211d4e330c7298e5b1d2a049406d824b07fe301a658ce2917be05c47624ca3808a35925edccef01b61cfa2bbd3770925119e06b80db19450a1e6c98d592b123612098c00505e60be41c782a5026211aca438431050e105c09e801508e6034407581631c2a15dc2338bdb1dc23f3c6788d471b352f6e71d82df024e04343b68e1501a20024658813d09922f6c3698866996300dc106805917fe) (q (ReplayFast.packedGroup 6 0x6940e381a3053a193cc2b4599807a1a241c580051d2219f43f5841b0bb2166409d8a291903066404286879a06349a2ccc03d0d120bec0028e910fd6106c2ed81c70afa17641c586850cfa1a041c08017071e0b7c5bb8d27057632040b1959b01621664326808525ba1a1a640c41b2b2a58642cc864d06661a1a5bbc6850cfa1a043278d0305762afeacd81ddac32058a01ec7eb002e0e3c00285ad071600f424883cb03ba12f455f93311a4e244c30b82491c36173c9c9961d1c412afe3f5800503ba1b3c00b84bd0d7600f4248815d027605841c5838105be30c403d806901de03842cd82cb059e2afc9ad84bd281e14941e18c80957f0a941db829923f20a7c30795d11a49166e17d859b2692224e2fd860b08a9092697f869328dd077601e84910fd604ec1c580050702005c1c7949305f60b2c12481dd1126066c1d991951181224e998861730fa382c31d868d0d3624649d241dd802e0e3c1c58249266200f4248800529260bec165867f02ba1fac1c085432b765ee4c3e863b1c161a6c0ee4249807a1244002949305f619fc160815d0fd604ec0b0838b08360e0400b838f054a0b7c0578029003a08f44498abf0492066c46080e10c9e029414f8c81072a41b46754abfa72657b42ed4893807a05840ae8005092202bc11e949305f60b2c33f87eb02760e2c20d84ad0702005c1c785ad054a0b7c0cc85430a9a2a34add97b9076e0a6c31b864f2912382cc398abf03ba4b045bb8d3083bb185c34695b5274a145cbfe403d87161fac1c08017000a0b7c0ee8d27007a1aec25e84c30d9e224c2cd82cb059e45b46858c2f059e0b2c1688c49079a00a40b185a11a45342ec3e83b51232438c6858e82807b005c1c7838b03ba00143f5838105be1244a4982fb05961a1c01e83b3232a529a714cc87259e389648697949c434b3c69ec90d138500f616f8017071e0e041c5800529260bec1658687059e0b4416093310fd6106c25f81151c7658849c3918b11820ecc066803d028250ea67cc2a7142d1a1e998987d076a246470590e31d061a341059545293107760ee801719f24d6c32880050fd612f426182df071e1aec449859b0d0e1b3c1c5841b054a124463e8cd71a7a058c6a383c3281d34f63f580050d9e005c328872526b60b7c35d84bd1126130c1c5841b070216b40af94712d7e47341498c751c7616ac69e4e1d9c8238640b68d4c9a7b0a940798bcd010a07ec87c8c2d1d4131f61688d3d18fa058c00e823d01361edc14e80f3151933e616f801703ba1aec3f584bd0702001426188930b360b2c1db8d25059e1b3c20d82a519f2387270fd1051a163ab270ec46b0a56252462f4cf9859e0b2c1688d3d18fa058c04d93510532085c8fc41dd800a1fac20d82a519f20b2c16886870d060e2c1c0838f092202bc0148e0d2382077466b96191a8e058a0eed393016a176c0b1821702a60772706c4910d0e0e2c7068cd71c3a058c69480932eb9387604d93510b320a62706d393016a17440b1864f26a133e60028cf905f5166e367841b1d22166c45885d49c1761cc4e98ad72ef62ae263ed39318fa3122057d493015e0bea6c0d5e708b1351e3d6959b00d2316a69ed393079a31f60368d030ba9224e60d8d0b18f902be05785d1112645ea057c64f015d34c6c398abf2fca22144118d310d8a1a34b208abb2ec62b62698cb5b166245945804d298cfe1a0c2ed85d907b6193c681959b18b5349e45082a7112d349629389e72212342c7584c2f88d643e47508c2f1859348e29297b89a2739d46848dcb1a8e3c52688ce7d1e3e344c6a38dd29a17082c6164d038c9e5bc267dcfb1205a05947a54cf9a9261242675c9cb2c8226ec9f389c8912701b41ed8c5a815f19fc20a96f118b60f041ed938d0b55005e00282a5015e005c36b8223071e0e0417994c30e6e224c20d9483027a153c2a591af0342058c079848308fe5f2a449c005002e1b5ca618009071e1cdc1c08223015e539c249948f082a45ecb31864d0af633ac449816303320682675c6f12d7d336e0cc95ac99871bc4326961918b9005e05780050b5a0a941c7838b0fd6106c36a873d0e6e153c2a086f10012058c66d80170d120bec74881250bb215f40e38d4b0c9a586415d401787160e3c15280050fd6106c36a873d0a8202bc2a7816319b64cc40a087370702005c17d82c1198600f667589bb138626b44e9822d007933ae153890d13fe285c115803c9987330c2484cdb871e002439b86f10702194466d86890cfa11fc17d8e912d7e15f42ed4cdb871e1cdc32880090de20e2c1c0801709220bec33f82cf1986335cb5f8c5f2532183c9944cd78af618d2661d39307ae0fc4b104cbb9386272474389c6993f15f40e388b90061327632886f100a2068c8ee80310b8e15f411e829723560ec414f4c87a662185c37f88790fc6321c4e1960b1391321e153890d2c162832616c129298e0d1260bcd3d1c4a05b47064bcd923a244447a8901306e23ea45cc23d266e0a723f5c38b071e00142d6848d09261a2420a82fb1d2215fc8ee85d5024a193cabc8458815f001405786d704460e3c17c82f329861cdc00486f10e7e106c4409483027a61dc2a08d4b0d6a19348d781a122ce02b405883190b160aec2ff81ae8e7f1bc4004838b04461234249841522f6598c6a5864d278e15ec3d6959b2142) (ReplayFast.packedGroup 6 0x176c2ec856d0afa071c052815d14521aae00480050a86153c2cbd3030b3102963428737214e39c485c8129021a1db43eb88d12182014c2cb80a48d0b352c32680a5957e00c201ec017057200f4052838f0e7a0014a4390ca814b00f403f849129260bec16582d1002e0ae41c08005022a0294342815d07663c34858817b1f191a16052849129260bec16582d1007a01fc08a807b002e0ae400280cd015d09ee58a8b51105a2cca052c49129260bec16582d1007a01fc08a806d059e1a0c2468017071e0e042d68009000a1cdc68a854118c602942e8857b07b60f8c62d868502c6586431b87e104f6174c58a827d966609f456c4685871e0b2c341815f1a8e1d7c31b82b90fc209ec2e98b3325d22b622e9c6170d1a4892195ce5704f2350a13dcab915ae174c13d8b4e814b1244a4982fb05960e041d98c36807b1244a4982fb059e0b2c6458017071e0e0400285d903e200f439e82fb05960ae416f80a5076a429c738907d2162501c19540a585964f0201ec4911916176c1f183db0af61764a4982fb059e0b2c168848d002e0ae400284bf022a00f435580a502ba1a12355ce3b270d029616582d1022a0ae400280a502c6049462d809b015d049602680af9b8a3fbc0b68f0c814b1a0c004815f1a8e242c30185592ba214b201ec4911916176c1ed857b0bb20e3c00487371a2a068462e8cc30162058a00bc017083600f434484811d22176c2ec80a505f604f409240a58cfa340c3448e91083615f40e38b77057604ec66d8a28807b005c20d826b00120b7c2489493007a088cb31936d027a15b41c7858d06ba542c2b381ef0e6e31843bf8c50807b1244a498017000a02bc17d838f003a0094165803d027634544bf815d258e029403d819b0d0b150c2cccf8d1e1a05f486d40a5803a25fcb0e90ca807b1244a4982fb05960e3c0578381002e106c01e807f042e088470691c1014907766e28fef02ce3e32052c67f0d060e3c2488009117231f466b403da9260bec34180af002e106c00485db0bb215ec3278d2903b9005e24684930d12120420a94931d22176c2ec82fb0af62434b2d93e0800b0e2c342803d000a166436d94e706a60d2c1118017071e0b7c246849309061054a568115014a4cc469388b32b2606640778913259e61042758d351c0a3ab4af5944f1989029601e85990696001436d848d06a61a1424994ad082a539c3688223002e0e3c15280a52a2e171c1c08ae50d5620fc292935a9507276496784eb15ed276657c84ed165120fe61880ef18351aae15281991166469414c91c1076e4ca49ad822709ee240448e88fb107e23d2052c493082a123424183e30baa193c68188b32b2603bca58829d03d6057461c80a505751a1e6788e4b143a3b82342c38b007a00142cc86db09260f2c5f0868709021a1434094e70da20d4c1a582230672005c1c785ad0702310c99886170d562a0c48946ab9a4e10541e585ad0ab6242c61787c502c618dc32681410d551f865068a0b142620b450446ab8c2e1964426884b2426460c3f0874519022764b0586ab137d3206153894313fd310e1c0803d000a166436d849317c21a1c24086850d02539c36883530446005c328935b185e156c2924c2f882a52d448596bf02c52f861c5838f007a16645f080050db6124c1e594e70b5a30bc48993310c2e2a0e1248e1b278e2a0a617c017007a16645f080050db61a1c249841506a6539c3688223054a0be46178c430baa4f1c2358c1a9887105424086891a065b244868085057652d406380f2985f1b6ca7385771837148c4f3915697c3001401e85990db6539c00b852d0aad242e075890a8d0f00f400285990db612322ccc005007a088c2cc867d17c2106c4409483027a132424493d7190216645f08489000a00f444093d7027a106c2649483090219f41118017054a0e0417c835d0d0e162c04285ff2ce20aec0588163013603cc29f93b52cb60ee44ba4be18b3211fc240867d000a00f41118017071e124c1e5841522f60e2cb3193c717c204e49f0868724da06640778c1b266238a44894c1b87e245a25f0c493000a00f420a96630af64f1c1c0838b044645eca4983cb0b3211fc00b838f0fd6243499889131507321c2778e24921b1a24b648b768fd7124c23f86850cfa1a042ab855b244203ac0b1852d0c9a5afa2ccc03d0fd604e40028223002e0e3c152848d09222204a41949307c616640b0838b27c24cc4693856717121bcc5f08c9703325e5448947eb800a123401e88810ada04f4a4187eb0446005c1c782df0922524c1f1838b06ba4cc42b386f31836310c6288c97024e0814086876d0f0a06f4153890d09da28323f5c48d09221666002803d11020f6ca41813d04460496b2d835c807b005c00287eb083600f434086890cfa1a14240848308fe122417d8e910716166425e84c3024a05845418d27010a03bc89984531a792a0e35d82a505be30c403480e11a4a194464e829d193e526a092c7eb0b32130c25e86bb007a1a241c5800505f612242418017071e16b416f8ceb1a4e04942e381c72e4e2a0c6174ceb8fd6166426184bd007a1a241c580051d220bec244847f0906106c1c08017071e0a9416f8d3102c633ac35d8d0a9a63057c0ad809b004e0074ad680f330362a0c2354ceb80d202c406f8cea9a17021470f8911126a13ac4844ceb8576))) (q (ReplayFast.packedGroup 6 0x308438d85e1023507469a781d1004e056a195ce571cbe3984195893e814f26c403c808129860e3c39b8493091a120ca478017000a057c053833905f204d42cd875f2c7a16142fb859d0e562f74973816b0ff5167638e832e8b3726c439b8493000a112c2aa871d0aff5204197457d9d9a059c6ae432fa8764b9a053c079091a120c34486810926002419f82fb027e155438e871902360cbc8ee934f28e5005e1c58016814b39c47868d01143a02246e24017802e001405286d704460d2c1a986db0926029ca5697cf091a120c08a8dc51e1a05740bc8f8c84fb2c5413e8a18849b1ab456240a7802e02941a583530db61234241811509261b5c002857d0572005c052822305be001436b83530db6124c1a5848d090604542be841507961a04a73838f0da216b40048381014e20ac126816326b619440a084f70e4a5afc1ca86130af615fc2cd8b490aba2aecb208b2515b22ccc0888a850d5a2354562459b872a13dc1e58249139a2cac56884eb236515fe59f824915822b9c164859a8afb02bc0268b89094b0394865424d800a005c05286d704460d4c36d94e7092612342418415069604541c080a72d36306a053c55b30ea242c12680ae814b005c00282df014a1b5425e86cf014e129417b86bb0afa01ec618457daf9e429c738940718591296053815d02c2005c05286cf09861b54004800505be3a44be78c6b214e39c486c8d011f1a02b4094808b2172043421a958d0eda43043ae983f18fd029e00b80a509861b5435d800505be029c0fd82171d22088416882cb214e3fbc738907d022a04b40868f0d0ede0c14bf640a7814e005c05286d50d76001416f84a509221a2417d91dd0afa0ae48538e7120fa0804616457d802e029420d80a7094a124434482fb23ba1754367864f0ae738ec2d544a5814a106c05385d50b1a005c26184bd0daa002400282df091215f416882cb059e0bdc08a84a503e20ae483e90a71fde39c48298f0d0402522c096810d0ed21e2a252c017000a002405284bd098612242be82cb059e0b04341841b014e175436786d5095a0e3c1c085ad0c9e340c042857f2f7246542528c7d0c6a568c3b18d80894b0e5427b8d030c9e0f2c14080e9050a058c2d5814128e20f9c1e086130b4216745a48ad906ce1f243e392df10761fcc2b9865b0cd219942f585e9094a48145c9459d8492166c568836727224f9c3e386690cca4a145c7459b95ce2b045cb92d906ce23549c8457f876e15fc96d90b08aff5a6c60d852b18bd15f636a94dd05f631ac12e969b0b35029e00b80a50d9e1b5400285c70b9e029c15c856d0836002416f8c6b214e39c4094810d0eda1e143eb857d092242e434488d107ea43022becc6b0ada0b7c244857f015a593c82992e1018f55f483e40a7802e171c2b680a50d9e12f436a841b0702002400282df014e1244340868908fe0fd417d857d018e1944ad296bf02c60974259cf8d1fde059478640c793ce149c8848eb1228644d40948a36814f005c2e780a5098612f436a8381001200141ed857b07c615fc17d8683018e19446a381632c32029c62d40c78afe4bac17d85c70b9e4b8416780a718b6173405880c7076e058c14c85a11136306a053c069057e4f8c86540a5871e005c2468493291e1b8434484151d220bec2bf981b23ba175401080a5014e10fe0cb819901090296246868905f6124c2bf84151d2217548ee948f002e1b841c780a5014f1ce4326803c814b123434482fb092615fcc0d8021082a3a442ea91dd0902565c241948f29ce0e0405282b9014e02143e280bb01e60936be58162814f005c1c08493291e123434482fb0afe477420a8e910baa029491c80a707723f4a053c079002e0e04249948f091a1a2417d857f23ba105474885d53036009c05282b9247206c41e5838f0b5a00141da8a35019212cc0b180a7049a10fc2ce8d491fbe059c6dc459d9a923e0a126c6170492196c12689cc896705042ee884b1092460c3a28793096610fc9df8a4b273e27f221fcaf11382281421f8aa68967185c12489cd128609b450040a58c9e00f6abc85aa802f0e2c00282df002e00f411182b9096604e49f082fd0b3a029473886610926434c20a94930256414c086876f0f0e41f486580ef1865198620d84c8814b00f4259822327c204e4052867d0d02005c15c8199070205743558493082a2e240d083b9152d16761118139298606642a78493082a0e3c0d08736896702942418017057200f400282df05f2198439f84b308364dca259c6630446124c25984150ada176a259cfef1ce2436482990d3024e043429b876d0ee21e143ff957d20fa16744be90c109663c3239fc661007a0be433180a5002e0ae400282df0e7e2204244856d1fde39c48298127021a1db43c287d7217255f4468907d0b3a430239fc3810cc6120411184930ab61054a5a85db278e1faa330c03d0cc61984a6146638446520c8bd84928cc30e3c39b803d04461934330841b30ee15048b383191c7658fa330c38f0e6e19341c080a508fe19f4340803d04460024249873f082a058c2ed857b2d7d177633185dd0cc11dfe55c8b5b16022b5c5988a17108a13b403940a5802e0ae401e8223001200142469483027a0e3c1ae950b0ace1cdc635403d802e002400282df071e0ae401e86810d1219f424084831d220beca4984930836) (q (ReplayFast.packedGroup 6 0x47c202fd46b1b75015e2da8bb08067005c00294e7091a523c24180330dc61b74b81835106a604541c7838100ea1ce408181632f960b7c0028017091a120c01986bb291e1b8c36e970306a20d4c08a838105f201d41c787390206058c19c86810926539c0048065050a04240fe811301260f841ee86352d7e1c6c13e805f00ad0426142873906720b7c208811302125d940688127021a1db419290d120961aacabc90bc864b14dc783904d2b12435a142cfe71b12337c71b8ecd1fda471420380d308f9044e049815b2b5a034402b871d0c11024e7378e69196a38447268cbf080e00d406c8047067d019616f8005002e12342418033291e1b8c36e970306a20d4c08a82f900ea0e3c39c82b92d360afc06880650126044c660810d0eda40948d48ed72b123f22089c127187a04343b681131be205b47a141138a6e3d14ac490688127390474c85371d3501962468483291e1b8c1a99703022a1aec24994e705be044c04980370ca21b8c1a99703022a1aec16f8127021a1db42929439050a55e4192816d02e237ac6fd80651c0d0c963c38d3302ea35141018ef882271234241948f0dc60d4cb8181151c39040e249811302be20ac25c810283fb430c29b90c48213161c71b4103865e040c7668f5f02fa46c2081cf850afa05b46dd4075a91e1b8c1a8835305f20e0424684832e06045436e86bb0926539c16f940d03fa12dc0b197cb020614bc08a854508220c940ad83b72b5a0344abc80571fce3b347f68fe300cb101c25a4057824e0424368810d00ae01946e18d9d00ea1db2192ce1128260c9225bc49302be12dc25cc04d01be1d7c1ee8084896f0edc197433f84124ad20fed4e72d36040e2968554818f32dc4068d3a8127478c660810d0ee21ffc25c9024806712343448017000a0b7c019838f014e024c39e8fef21a639c486c90dd024e14dc0868b3d0eda4ccc2dd878505f208540639052812712343448033014e01fc24980050206156c04981632c6250fc057409382be024a081c48d00660e041c7848329ce001439b810302c65f2c002801700661234344838f0e6e040c0b180a7070207ec03f848309021a0424994e70012045c0ad80a1067e155425b8215068e07f438d989c83fb001400b848d0d1200cc053852f071e1cdc081807f0906045c00494e709261a04240838102c6056c0fd833f0aaa12dc17c82152af207f403d8083021211bc660859a83fb07f473744b782821cdc17d81cb2c22198cb0c433f8a8a1c74733827d8212478c6c48ecd28d611f2084c6d11b8636f465281091ab9040ea40848d0d12057c053807f0906045c2ce833f0aa9029e10c821f05f500ce2468483002e001416f8033014e040c13e8fef21a639c486c90dd024e14dc0868b3d0eda4ccc2dd878505f20d74829957d20fa25f418c82879e1a05bc858427d820600cc00b80a7091a523ca7382b92d360afc074828704fa0cae8a9983920590a1e328874084fb2cf4a7395850a4e279c8b18eb11eb634dc81e85c30b8252ca081c0a700661234241849329ce00142ad81130702058cb4d943f2f9602ba053c033091a120ca738017000a0b7c0538163070226c47f790d321b214dcbe5810283fb395c7268e69196a384471b8e65192607f401c80d91525040e08e90d31ce243740578407021a04d43b893332ac9029e249800502be26c404985772195024e2ad810301260772019c48d0906124ca738017000a0e3c1c094c30e6e029c019828702c65f2c00280170926123424194c3071e1cdc0538033050e058c1c084810d121a04a4794e70012045c0ad80a104fa1554079871928e256b41f083dd0c6909f600e8027028214bc39b854508221f14ad6957907ca0344b89832b05f20d742c296c70bee184c53f91670cbe0e5442591830e8a09f4c12917d0d1a2b5a195c2fb2c225afc610871b0ca20ccc19584b70da235742bfc1711b8112de01b8d871fce3b347f68fdd1fd6330424d84b6850f057c08985550e3a045c2bf41138822242a019c52f0702124c1e5848d09061a24340948f29ce002416f82b92d360afc07186510aaa01f406880e9022e1c740b1931b2d7e056cb8985ff004e0a8c0fa82fd00660be408991e3104a17ac660810d0eda04fc1438d98827f259c8034113827e049c08687670eda1dcc39f878701ee05bc0898dd9093a37523c3cd5b1ada23c46b2473f82e605b4791413f996e354c6a78d4112be34ec6498039027d1aae08688f10ed917ae7248e331c86383c71f813f84122a4a053c01729860e3c39b8381091a120ca47849329ce00140408079023a26c40538163027e0be409a859b02b6026c2f586aa8d7f362476681871fd51826b5487fa8bd70b7c2a286bf0e3a1824086876d0bd61b446ae816f1b711b4646d816d1dfd1aae9108554864b39bc7268e6d1cd232d47088e3700720824203849b01b2011c192459b82c6050439b848d09061a04a47849329ce005c0048005269e056c04d859b0aaa1124b5f86638c6e194413e86170cbe212c8c1874525fe60944e6868d12862baa304ce37196e350a2cdc52f05be151435f8e67021a1db43b487790b3617ae8f18d8919be3ef4304459b832a03546dd41d181b20354652413f802e029c0b1806b01020e3c39b8381091a120c24086890d02523c24994e700120bec09f81d107ca16040e380312c32) (ReplayFast.packedGroup 6 0x1232092c76d006a034c197410b80b604340948efc80c300cc0038017000a0e3c1c0815d00c21234249948f0d1212040538329067e432c0538cff01060b7c2a487371cce3e1407c810b0eda1d74092843107ca072c2c282fb0bee17fc10a8347313a1caa19fc3510dc50ca62468689014e005c00290cb29860d443e84061800e05740198017000a0ca42a7854300c2432a197cf03023e12d2030c00905be086410f80a70d0619fc3449303092255e4a028d2f00c202c46b7817d1c1102c60c0915680c33de47cc8fa91f760184058432980fe01ec0cd800685ff38ecb894125abd636ea058c1290d5501860698d7880670584003400f8a9e150c25d8085009e1662003c00f02c602c4b188017000e003c1c780b102c6026c17f8033000a018486584bd02c656541c785410e6e049438b8fe5215a0c960bb816f1e110bde7f280d919fd0496378812480c3005c003800f071e02c40b1809b05fe00cc00290cb071e0bfc03680090e72385483d80610d120b4416582cf05ee312462d8491044a4fb41e183c10c6a5c4c0fc865127610bfe03680090572086405386830d120b446248c5b09224fb41e18635051902c6007803301620776aca81628163001c019800503ba0c9417f94870a7e02c217fc033000e003c0ee832502c601ec03680830572029c34194870a7e11bc17f828b12e90c962a5948683a307446c480d319bd0bfe34487b683bb0c8401981dd0a8212e20eec38f0066005c00282df29861ce470a86bb03ba399c7f283250e3a0cfa0eec38f0e7200cca6186bb1c2a001c0538689092255e425c871d065e00dc007800703f6005c16f83e1024e0774086876d185a0ca45ff873f1b9104560ee811519d1077606c80d5195104560698d90801f52040074093899a13c2030c38f00da530c70a907b0d9a0bec34581c10575003e003815f010600cc002806105fe003c1e681dc801f0014865838f00fe002400784bd01260d1c69c400f871e01fc00494c30e7241ecaf0800f022a171434492eb0422231217fc061000a0bfc05743cd8a96527a17fc06102be00cc00282ff0a8201d217fc00500c2057c1c787390b3a01d2030c0070066029c16882cb258e001c041803300fe01ec03680a70cfe01840208213079a02fc04b82b9002e086434484912c7a16142fb82a302be0b2c1c082ff099214fc8168f4b0a4f05b40b28d78891f3dbc6cd81791dc10bfe39183b680c3001c109807b00da029c1e680bf012e0ae400b821901061a24248963d0b0a17dc15182cb05a2087c0af838f03f601fc16f811500c2530c39c86bb0e3a037c6168d5e80c3005c003807f043e029c16882cb022a1a24030821900f6020c248806d079a58f42b680bf0052084c0af81fb00660b7c2a083f105fe123c293880f0f11149e3b5878300b6507a247c127021a1dbc24780d51b6237dc6d08dcb1ace0c1402e448f824e04343b68785006e32c45ff8bdf1ee655f47be42ff8faa123a06fcbdf182d001e0198005000e058c06f82ff0a4e58c4b4390ca8a4f01341c780052986385439c84c30982005404280e31fca0b7c00284c109860054026808501c6399c01b86cd024e04343b680e301a2002437881630202026c1c08017000a056c71d847f10ce5c4ca8592e103fe12d68648bff21750bfe17f84b50642001c0b19595006512d617f80df000e5a6c00284b51fde001416f8127021a1db43ae8dc51a0257ac218846a896b001473842ff85fe005c1c780df0066385439c8781096a12e60fe84b79b223b5c0c39028896b1c741aec35d07c304fc6c8435d8e7e359c0b78dd6865f031c72042ff802e001c0b1838f01be00cc70a94c30e721e0426086bb000a0b7cb4d8c7505fe0cbc38e83538d7e0cfe19f816d0afd0cfe6ae81751e110cbe23980d1064a3b348f28fdd1fbe03dc23e830329b50c963688db71b86083c61642ff8e7239bc7358cb51c6e350c72f80d905fe1c740ba8e6c85ff083c70882df23ce398418182ff157613ac55740df800e0e041c781630066001406f84bb097e013404280e301a200542978e671fca0b7c3ab4125813601341c080090202056c23f91c309bd037e25f84bb01be0c940798085009e049425d84bf01e60214ad895ad097a150439b82851fca00244a7815b215a11fca8583b2864b12fc25e82b9050a5654190d02d1bf205b47a542858a821cdcb6392ab03fa364476b81872fed07f60fe827d9ace05c46fa41fd82ea251a084cd0f1a7605c46a84103825a048470940df8a9614fcb4d80b19fde37140ba90da800f520400280170066040c05883bb05be001c09e82f9219603ac63f8fef1ce243746e290532182049c06a86aa800f0014019810301620eec0af90cb0066005c002937701d6105c24884750d1210c49a782fb23ba3fbc73890dd21723e346e281ff080a035400340b1877600241c794c302be1ce426184c101be02c408480748227431429990c68213130c26080df02be00242ce80b18de21304261804f2bc217140078085022a12040588fd325d6068c0184103877600cc00284bb097e037c081810902be0772084c4bd097e0d7416584bb01be0eec0048541071e057c39b86f1064201d2081c033097612fc06f84bd07760024002838f02be0774049c54101261cda06fc04d01be0212049c06500eb2f7c97340658de2046408b85c50d6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x610438e84eb0372101489643519dce41ac600905e8557527c0af835081ef161c001872d0db2130425e86d523ca03dc7fb8fdd1c723ffc0758bf509223fec23a82ab08fe02f44e587d313a903de2c380030e5a1b6426084bd0daa1aec07b949f1c8103de2cd91e501ee527c2b742a98d1200140af83932892349c62740f789221a2400280d105520aac02e80f702be098c4d69449072503de08f82f91f8a3b2423a80f71c7610c4a628fc68b37527c7f2458780061cb436686d9097a1b5435d86f126ee0024056858718223fda2c3d377000a161c0d3815f04c607541c9934f06de1d7c09f4587a6ee0be42c390491dce41ac728820b01ba11f4200957920c1161e0af805d0fa90be68f28e410b0e3f2202ec2070b0d002e25e94bf0b0a0e4c2fb85fd0bfe0dbca07972880071cb426184c1000a002c17c800300ba1b5426084c30e5a0be436c84bd0b3616cc2cecf151cea43dc8729055179234222cdc4c109860be425e93970b6643ac78a8e7521ee41546848401041252ca02ec72d00b90be612e821903960be40b141bd825a06f22cbd5130e8515fe277912c845f29ac2d78a688007002c096872d09861b3426084bd0daa08bc2bf84911c9e120423f85b3000606f67738e5119ee417c835804701ee0364202820f0ea1000e103812d0b2e09140de8f451e5e38647a48cd1080a10d417380d90006483a0dec207025a011c0de8213039604940548cbd1d363a1421a920f080a3a7a054c2e7015106f61f881bd22a23a7c6969131227a03dc21a8958837b06f495d8e591d1a0c148af41bd840e0b9cb11876d0f0a06f4a3185712119165e00282b907261494a04458785ce30b22bfc6cd00121bc4117816302021cb436c84c1097a1b5400280ad06ea0e4ca5f825504c216cc2bf82838de2568c1f282830c2200bc1098c208aff00141c9826102c64f4cbbc815a85071bc4ad183e50c2226bc38d832c845f1cb4002805d85060f02005c00500ba1cb426184c102c6002c10c81cb05f1002e25e84c1045e1b541f0800a845f1b642d98ff68017002439684c30d9a1b6426084bd0daa1aec00584910b121a24240822f00a2084c1e68c1d01a215f6720856fa3aa11f476b422fad9e0ccc1f8857c8017050426084bd0de202b41608375072609142d98e4120563f2467493971dae5c4c173805b00161db430a856f0b5e1e1454d8ad3045e1d2a02ec4c309821b5437880e904ba0f34b6784c1098603a41e686d50db2029c36684bd0d76017424885890d120ccc1fa857d1fee3b3c71c8ff31fea21f408f80f70b0d15f62be8edf1c1e3b247698ecb1daa15c4173858f151d15f6091857d0afe38cc7e48fc701ee21f42c3c431298915fe2bf8e491c6a38fc2b883050b1e2b0a2bfc12305ce016c3b6876f0fae1efc0858fdb1fae15c4468457d9c7a40647e28fd520260b9c182858f14a50176abc9377203a3b5c7208ff720563f247ec840100b611f4173830500ba1dba2bbc04b00923bd2278c17102de05b4653871d19550f86103820f1f990ca60238328879b0144109808485070024378815f04be0ae43af83930ca20a0ca24844f17ad0be610c825b039e0ae41c99551047219441b982a2814f07ec05382f88783097c15c83bb07261944109823b075e0a8a1a8cfe51f0a0594781433f867e3e0c0c28eb6868337147c681791e190cfe0bf81791dfd00ce0198cfe866b30646ef901102da3caa197c4150ec61162194c0451ab10bfe0228d6685f739fc0b78e18831f08ac0c7405780ae2cf209fc9e9287604fc6b8411f8252049c08f8ece85f351eca3c42cf880a0cd200bce67219242d484f80171e050b2e2e185bf0b722eda086cd9b19e2022434340a9825a04343b6875d059602a40448df71bc2359c1078bc6859734b468d801719a1072e02692c4824b034408a804d0109029e028808480c31944b5f4017841e3002007ccd30e3a3332003d43b28b205cc0b78d56800b0e2c00b8007001e03840268009000a01842468493291e1a0420880a7024a151c21f9303039605742cc412580c2001c00780e10cae005a053c493082215442394061802e001c00780e11869005e00280612196029c2468681291e01840038009000a005c2a4930302ba049200bc0a7000e003c0708017235a1f42092c1251f09029e00380a70a9e001403090ca824b3c0c0be90c682170c141a040a7800e04ecae6800e80c3001c00780e1032226c415f80a702ba1a24165848d2536153c2a1806081a74564200913e80c33ec4bfb817d250d003e00380612f9e003c06989810822105c24940d381de619ca73848d0926120c2088891032e15442a395ad000a0e040ad85988067034c6dd400f800e0184be78009000a057401981970332003c246948f0d024c0c6dd8f8502f23c0a019c00700660184be7810b091a1a04a4780170012001416f930321961f4417c91ad01a2399c092805b021a04ac78241258eda3c0c86490c32b124122085c13b02ba0e3c00b8005033601f40348cff0216432c70a878082170e3c00b80052196530c16f8e150e7241ec0928489144636ecaf5875b0ed6042c73341258d9a311c6dd8e67059e0024a85849105be042c17d81ff02490bee17f81f4824b55e40924061800e01840e58009000a057417d85510a9a151c246948f0d02165a17dd48700c1072e05386891192) (ReplayFast.packedGroup 6 0xe4c02ac6f10e2e0dbc3454015a03a3b5c7208eb32055004638980ac801f0004007873d072256a400486f1017e00a401380250e061a14a53400f80021cf42098489000a56a41c894c12c7a003c381921b2af60152007c0090de202fc8f6963d004a025c1c4870324361844aa887130e360cb4ad7868a801b07ec0d080a6800708840d04001800a1aec36a84bd09821b6436684c30e5a000c07b80c70812161c154805d08a6003400780110002101478e816d122a3742000c453086200540008f190b2e018e0938102800300ec0908000802b00ec665804702424e0c4c283bd07e2341a008d34f000a439c6828f11002205b400a401188fa39ca007c453269e10c400282a9025a018c00889850002101400780ab068a24546b6434598e61c7469940ab88a600140b68915269e1bc46f691cf08ae18cc0558da5150e47acb6783f48157380c12589cb13aa13ac1c994e11391003e66a816509e258c466e4001ac4e1d6c00780ab00021822007c345122a003a1a2c91509e100469a7800500220d1421c8f351e6216dc20085bd002a3cb459b8b430182473c299864d08ae3ccc2ff86330e3a0a7c70d443988a605b400a89151bc9005622985b70b7a2d0cb67971323d6473c22b8633139a386c12581e5002a367a1a2c453269e348468e85b7080216f468c8b3716922d0c8e7853309d6193422b8d1f165617fc319871d1c3648ec14f4011800a4d3c031812d08a610c400883451e6a3cc421c824b1dca47ac779988d0bae385a21cc431241e225448789332cda13ac4834345825a011c907889d23ea186c12587bd02220d145928b1d0d2a57f48c440118022333a031c9e10afe10e2008c16519b258c4278400d8b0e00347ff8bf51c710036229934f0862161c29c800d23a210148e78edf19de40dc22b863300221ee43ac80ab2bd6021caef8d988023018c9a7834506860c141818fdb002247ac38e8fcd292a092cc4489cb09d62752006c00d198e3b6c9698597ac4e17ac32b400d8076011c09189852706589c1de800d0eb602ac1f88ce68a7310c476990190a7247442db85bd239e115c31989cd26ca2d0c2bfd1eb2d9d14e6091804719ca00d4907824526ca55442cb91f480bb001436a86d90006031c20482a9097a130407b858700ba166a154c20d040a082c154905680bb1cb436c84bd0daa1aec29c857f080a0ff423584c10d7600147a490f7227a05b46fb85c500f61a1c835805d1d3d1a1eaec8681805e0fc22e2cd2d098212f48a8843515f214cc8aa91cf26ba503a2bfc68108d643940318e8500b61dbc3df8343060605c4886871d225d14e62bf853908d61712007cca102e605d400745c599a23c542e288f3086a3d122e2c12d0cae3d1229cc46b0242011c01d84ad0b8a195c8798121008e49a43de8b9d23ea0d140b881110a722bd4be98b248b8b34240908047173a47d40888af5164a13bc695457f8b8a15fc340c46b1e5d15fe01a846b21ca04840238b9d23ea044457a857f16491716667847d1971166e25e80c70daa166c23591d48b371b5425e86d901ee031c20484c10b0e000c2cd85c50cc611ac76b4663a3ca198c091846b1fed198e023865708d6409a32bc03b0e9e1d6c21a95ab0c1300349c145c588d633a22cdc46b2029165e1828fd48b0f034406e80db08e633a22b5c9d9167d102606380f700061b6426084bd0daa001420484310b8a15ac72f8efd214a161c104859a8ad70ab42b5812d0c1239bc7088e6b196a398c0238035080a165a304c0370b0e33247858f010bae1014b1387430bd71d6ca5c458788fa38ec2c345c58ffa114a2dcc3730725166e1549042881312f4260800301ee102406386d90daa11ac00b45878b0e42dc1fe90be8b0f101420090b28ad738dc7f08ecd18023fb2204c0d108ea0bda156c2a9040d031e07b80030e5a1b3436c84c1097a1b5437880050012058c056837502020e4c12285870812031c3dd82ad0b360f6ca5f862d038a1a14a33856a8b371d8c2b5c46b1a123c5487b8e7521d600d4090805b041a4f62156ce3919c23fdc7678a1d27c602240728d8a818f1cb4002816306ea0e4c12286bb0416031cad782fd08d638ecb89856b01ba04b421c83430f721ef43b487a3055a09ac9b18e1d00b63d245ff8f388ad715ac76b8e41205611f42008e3b203915ae06880db27c633a2063c16306ea1cb400283930416091435d94bf07ca008c014802f135e0bf423582f901ba04b41a187bd0f460ab4135815b18be1c749b180c70e7e01746d04409800a1b5425e84c10db2000c07b81630d9a1bc400480ad06ea040439683930b0e09142b5840919fa397c77e909f143a4f8c04480e51b6d161e00486f1269e0f5c3198587034e56bc8f59311065a1d8401845878c6601dc1348233296200c4034847288131b5425e84c10d9a000c07b81630de2002405683750e5a00141c9840908d643247818cff041e05c40b790a90e3a431a2b5c0d127c60bda204c24519be38dc7668fe508e603440728a1d01123622155ca8703aa15ac34542a983f6555c0ff4207840e083c82840f780061cb436c84c1097a1b5435d858701ee0aa4a4f815f0fa90aa615482ab01ba527c8728f1521ee1014106847c8557527c84f42a985561244a4f847f09021a2402e80dd041600140af835104c60e4c15483f128920df420493311226)) (q (ReplayFast.packedGroup 6 0x3b5c06d82f90b8211f2006c4bb097e03cc00680150ba2588420791b72af22f5c19983b2802b045400486f10aca0054244946702020a12054c0910e5e0014007816306e60e4c00487170e3612ec2a5800300021bc45ec826104aa1844b1c8325031e02a48e7938e815358e45ec8373072609140dc81150596357c08480a906a1063e1b987170e36063a192c3250acb0454720902b1fee083c2b74539822a1744147857c864b058c004818f8de212242b24091800252f40484039806e00e401a8cb282273f347ff8fed1c920b9c5ed4091800602441928001186e17440078539072215dc0c784530b360e4461b85d1179e1cac32881131226386c05f85688b3747547f2901519d23b5c06d8662831f0e442bb8141186e174425683cb0912104ca338389007a166c2e2948922ce1cac34c85b70ad202fc25c97db139a2c745598ad1018213fc0c745c58afe0f922dbcb3d132a2cda2bbc9b10aed166e2e891e50b2f3f9400a858781b633a22bfc0292d8115dead49281099115a68aa853322a1024629c83890121159601e96be864b003c0b1432381ca6112089c4531446044c57c4285ad9e46bc062c1ab06460b72050c0a102ca05ac7ac40a19d8a05c47db40918a721c5c38d8003001e1bc400481630e060404b0c8beb02c60024378961902021224209815b007b53e426f4003800600f42c58bcf2be500f6007856902c61cbc2a58003186e462c2b280010de212241ed946701420e1492d815106ee0dd43458713007a335cb73403d8a9612fc2978285007a0c94048806301ba03140bb816f00ea3d62048d1e5002a024425b4325864a3f92142c54b057249ec14240a182c61cbc61b8005072618b4b45858504d223040508231019212e22b4c003186e000429c94a7243514e6000873c80eb1df4106807502071de43b4877b006e016cad98f38807b401c88a81711e45000e01e872f097612fc38b871b072a159400780010de200140b1814106e604041c993d50c5a0f6c05685852c32000c637806d1a9645ea001c005072618b42c285ad05824f54122918b05ba00841198269054a5a2c0018221056a040c2b4863f0aee174c55d96410a724efa2bbcb23166211e43bf45699432285c4ff86170d1a4e4201ec7170aca003c00086f1000a00f439e83890c52162c0568163064606acbc8403d800200f4c10858a807b1c5c38d80010e7a486c2b4807f007a45ea2b4c001279914e618587c68a4f366476f8185201d13c62de85c10b6e2eda267c16f1e290bfe3a1847d05fd102620490df1e460c14842440988123c541808ef688130c0c184907e87c33cc47aa85711dd1001e00384f0878700ac0ad43c1806e00ec74243bb9af2359c0be8df4852717fcc01428f8ba20f841658ffe835b1adc44f40958ad24bca007c095001e03de2a0849108fe149204ac15f012902fe2dd9568812b025400080052ad603dc39e854b017e0014a40813d06be07ecab6956b1866576cb6783f7078103de09e872f099102560af9481012a152c05f8bdc812b025405d800f00021cf4317849101ee611405f40f7817a03dc2408bcf000a0a3c26481ad00fe4794a5385db0c9a462caa883f10b550a3e20d8417014e037a0d6c0bd01ee02ec239832908a2029c72091cf23a6047c14740f7877626c404184c8817f06b40b2816b1e8d025e13583bc812b5204000809700fa12ec39e8391017e02545ee80950de20024381959b0e3603da04bc15f012d0976aa8955523d5037e12e8e40818f05d46ab4097818e152c04b8bdd00ba14bc6af812d032a1de43b48bdf01be016c75f428f8ea211f407c8eb484bb47942b740c782be031a121c5d90ba20874b8840c797ba03dc000873d0de21c6c1c880092b521c0c3d64097818e097c1dd82b92d76084c32880970545031e007800104be031a0d6cfad02e23afa09fc0470aed04c622d90ea818f1c6c074825d0de20eec4d882210b121324397800918ed003ea40800e80eb04c4728405f81ba4322007c00f02be1c7400380c680bb037402f400f801e0f5c05a80bb08261224000800500ba04f426780090de21c5c09f868a80bb003c0638489000a01d402e8408820f30dc32896c726d101d6063800f07ae02d405e83e308261224000873d02be0e249e6807f00d626c42ed8075078503de05980f680eb018c22580090de21c6c38b844f0d1606b4121803105260a3c07a957903fe2f7c03a80df01ba00dc083876d0a4e3af45ff8ec4818f031c0af871d290213c65e5943b1ae2061475a44cf86ae0d7c61986b7066e01b463743c1800a0f04053801480bb02f402e4439823e1d42063c15f29022f72053c4cf00bd003e0078541014e031c204c15f078702cca4080f6868b3adc0b58f08816705940b781711f41029e0008489018e003c2a58541014e12fc29780090de2001438d871701661a2a09fc31306ad02ce05980b9048a002420986f104be057c131826704b20e140558611151a0684aed83c300da07ec0318c6f076609ac1a283bd027d0fd678d816b1d710ef606e8b62868b05940b88f751f1629dc716413f9d6e3bf47088ee304a63bba053c0a70ebe057c09f405d80120172081cc63253253e40d585fd078e5a3207bd43b28b205cc6ab40c7801e15042a5815f1dae5fdc0be8f6481570024131826704b21614ad18610814f0024002805d8e5e) (q (ReplayFast.packedGroup 6 0x11f43ad8cbd1c562db46a64107820e0992148d34f2766114c01983d5015909965308a6b14c611745324107801a0be4167400d801a57dc34a887b0e8e041c5158a3d14720bb45104107944e14f2025c39100961c64292941708fe464c0d681f708122aec55489fb15620994555404b820e06b40fb83bb00961024148827713f50aae15595af11610be630b95f72ca621ec5678acb159a1d1c27c853c806717f4b7740178066005a17bc489012a0f92167cb15164a2d4422e8b32859716bc12442ad8c2e18545a442a994120a9c4e242919f3644540c08dd684cb13bc97a425f8002153c12f86d5031a1e0212fc0010276153c9f2405f96862c74586845d1655012e4ee8dba8003017c0258001000a1b64ab5885a80bf001402580010db252dc09b926f0de214bc2a584bb0a8255b41ab95db06be0c5c35b831b2d8e459cb6781fb043618041fb80ad0b120a3c06680bf04be017cacc8e9e84bf3f6481592d5203a163c509425d880a100489442198daa198205cc16301720e4a0fcc6f1001256920ddd315162906e636a80de834f06ac0fc4103a1ee41ac1738e9e80cb097c0b140559c6e234c7ee404b8002002409b80648093399c84f82e72091011630b952f2bed00564dc9313031634fc6c24011977a2f045dc400f88ae114405d8472801b28cc51d8a4708ba2902001c04b009201146d74001800a0004001800d027a086c1af400d800a1bc4000800f000600342a0871d0e2a004400a873c806b009c1e140158e321c542a08391034e55449bd8055083615ca008c4890012058c345810106ea56bc196981f2aa10036002800d0006000400a8c3701be09740078035020614bc2a584bb179e1cac2fb865107ee04fc2c1828f037207fc079801100c62e720dcc25b0571040e0018001000a040c39e81a78722075c0d2c0832949040e00680030002005461b80df26f61cf206fc41b24c901569bd841b048500f61c886292d09005638d800d0006003c00086f1000a0054297854b09761cbc004816306e60e4c1329619007a5f84002816306e60e4c13280090de2586401e91eb2d9e015201ac037007600d465c4055800a058c1b9839304b603cc06f806323d6002412b82650c220f0499781ff027e0a3c5ce403dad2607142488d4b05750056000800d0e2e1c6c00786f10012058c1b9873d0e061244080961917dd0036001800f00020014a49800d002a30dca33803d23d607fc02a8597017e06e202ac4130a9648b201ec015186e519c0028003001e00340b1800129260f8c01e86b7235607fc02a80f30b2e018c0d2852f032a06e408182fa834b003c0018001000a003400a8c3702c600f435b91ab0e26104c0d384c900fe56a40b180050e7a0e440e781a505364de20d3c00107c612e402ac54b184d00f62c08c3700121bc439580ad020219440d383750fca0b7200ac00f02c60024209848900061bc4002871b0e2e01540568015150e00f413296be802b000c007816300121bc438b8101015a069c38d841307c60f6c2c0961900620134034846f0971003600486f10376096c10c80e32aa2073c15c93a10472194405687170545000e00080030a82003400a4109842a0c5497040f3821203ca147c4f1050744f41fe913084fb012c651411f823e383c0918e3883fb07f40b481651dfd07f67c1816f1d6d067602580471e71063e292932d2ba103de20d85db2c4201fc0ce4015801e000c2a080010e3a1c5438c873d0e060e2400a80f6817f02fc6268b4681ef03dc0014091a90e5a6a00ac3910de2001424484130012058c34581012b52132403f811d136255e423980150bb6529c1ed92cb0d09005637880092af2486cb8980150212024401c800907ca568c04a8611113e0cb41488e1d0af20b2c278847d05fe3c543b482ce81235c2cb5f4003800a0004001956d001e0d5cb63800d0a96058c9bc84b8802303cc2be400d800a04f4ab584c8800707f400880030002003461b85d10122152c297800f04fa04240c7427d8ba200520fec011000600040068c370ba202442a5852f001e519c01c801500c604240ca877d0ba206e416580750969072e00495a32739044e1c282b8802302442a5800d0022044c5e7872b0ca249d439f827c822702442a580110226072c0fe91d9096d07f65e7940883970e1492a82b8837b038c0e582b30199044e008800d186e024439784bb0a9612fc001800f000200140b185390726026c07181cb05660322008c0910a96003c0b181130022054493d81fc8023044c0318003012212ec0078039001a30dc00085d10e5e152c29780050726098412a80112ef249ec08a81b9059613c45ce804504f9044e007809102c6152c089815124f612da089c001001a30dc001828f0912024425d800f007a058c2e8872f0a9600141c9826104aa0044bbc815b01ea49ec19481151c8240ac27884388023002437895a30506004430840a985520ab2006c71701221cbc25d854b0006003c000800502c60dcc1c980a9001a044c2ed85d12c42103c03d957917ae0ccc0de42cf80b6588c77341bda6ba46dc1d94113821212ec2978113031f018c2ce81b9037a06543bc877d0ed2588c70c82cf1d09044e0b1837300121bc4244803d02025f2c25c410981ba0bda006c1630976001400680150bb601ec9ae40f38b0e0bda00acfe523ca39040898ce91fee) (ReplayFast.packedGroup 6 0x29c1f19856824b0494062800101e202ac1b9800507264c5c2354125818a000435786df098602ac20b86f12e761c9426d86010d1611ac2399487014e533403483d70b4103c609286db018a105c00082f3294203c411086bf05790bce00080ab018a105c09286db0d5e1bc429284db09ba124423594872542002422483e307ae040479d85d50e420ca432b8684824b002400080ab0d5e031420b86df024a1bc429284db290e0bca16ecde702da3cda092c6f12e761c9426d85f70c0a1804345849108d616cc13483e305e90316055815f071a02ac000800506e60314368931705f60e4a062c6f101560b741c6832506e60014aca872108361abc00080090202149426d8867092238ec06285ab024a0bdcc2f985725a2219410e9379307a0cbe0798088824b1abc16e841b0a4a0e3439080ab0de200241928373000a136c24884c32b2a00049a685cf0af60e4c0929471048a50840444325871a1abc378832f0da20c9492980ab06f21abc16e86f100120404390841b2e2a615c00280c50ae50cbe16e84b70b96171c35780ab0de20e3400481010e42001429284db10ce055424880c5065d012e0258b02896f1abc05586f1071a002408084c325361c8400084b725fa2194ae7971500f60014292856510cd12de16e80ab071a149435786f10012040443383792e2a0ecc034985702a60b5410c438d8d5e000439285f70ca24a7400080ab2b2a057429c838c835b4654c0881ac871b4d8c08a80050e2509fe1d1827e85bb02ac0af82dc85e70e3436f42dd80021abc36f84c305e602ac3788373000a0024080852509b6219cadf95a7018a0ecc41982dd26ba12da179c0010d5e1b7c055973b0e4a180443386ab0ca24d8c08a85f7253a56541ba82f30e270e4c12280899bf234bc04480b88e0b136c29246ab82ba02aa074c0e9017a0afa343c41b0bb20874af840ab81561a1c2a187052902000498b80050d56123a382c6870a86058a0d4c1a903e11b4621385248d7f612415f971b0a491aae93f94510cc51a1e055926b0a49119e06e84668cc7058c05e83928caf18cc1198268814f17dcbc5405d80ba029a318c309060a438a180cf2b1df60c0478f46098dbe56fc98c45f99bf23ec40bc8f4a8bd711e454c45db9b7e3c1c0bc8f888baf25cc7da45cd8572514c1c945c58b3a3dbc770817b202116de9d18392835b21940d6459d8b3a3e940b78ec68b3b05a49c5459b8a8628a2264c4170a7e3a8c26440ab8156150c00480010782058ca40848e831f059c6ef40ab815656a400097150012063c1e0848f891e166c6c1816d1d8d166e0b381651add038e91f83890ad1010607180408b0f161c954418fa902058c070818e8157000425e85250e0a02ac3578005281e002430188670e4a0dbc1c9459788f22f1205ccf4b1d42287469740179f622a0c56e801714e102ae00284c3098212f435786f10a4a11fc248940f001202b421580ab25360192055c6af0002180c39295a307220e1437885970172058c13180ab307616b436d8bcd0b99165e0b097150066569cacb86de8b0f25b47da444f889e35f44b8930c8b0313ac743457d9db606146ca4577a00e3b5c0bd8f648adf3f7c0bd8f5e8ad3244c99884eb3081114669984511ad9159616e92e104720a7229cc1550a4910368c5840d24a513c664583c2881b55441e3405f881a265402f44b98b564e1c0d591ae803300646dd44b7847202a2192c009064912d676f903b02fa3db222acb5b15ae23fc50b427d8d3e1a7458f4047808e09f2228c1711c0d113e6be8ec0887359bc2bf41a3834630821a2c34502e205947c5440f84c24bda1adc13d06b50f0609b83c0881b2cf459184f91661102676d900b02f63da21eac21325c10f0e23f966f292a5e3a1e0c6f1022e49fc35b94d284330aec10c411f8d22215cc4d406380c6047a1ddc69514dd0d4620683f68653095c9ed4325815a114a18dc41307c90c5ea26900309910c5611893c28157096422780aa85ff1bc4b679713239e477a17dc63308a90be604f80ce85db08acab7425f84be274a167c2212d0d0b2e30a868f29e2549a148c82714210a0e23f93bd2cde5e4a12fc9b7036e26ea005ccf913a5000600280010a9e002c36c893884336054018419dab6239da081c39928a902a6328829c802f005c277804b89d22cca00bcb3f16522b3c58d86950a22051c5f1400d875a515a005c0010276153c10c80a90096000409d854f0336038407780d100f601f4004929b02ba058412f81910de20014ad486cd031a38ec1c99713001a002c05688672892114c00b984114c229ac52f8a63128a299a005d71307264e84005836f17ae45cc20483cb11c2295452982cb14a10036b89839300121bc42568103269e06749d080ad10ce512400b800d3082244c99882a709d632ea081d7130726002437881d7020601241068283015a18c412e847d0bf10a0e1b7917305321024132c9fb054e26da0cec6f10b12002c05640a98096000409d854f0336097c002807b00fa0574ad4818d1c760e4cb8980a8820f4ac482d40a9a8960eb40d6404b800204ec2a7819b01c203bc068807b00fa002494d815d02c2097c0c886f1095a00141228391070a1cf43668e3b2e26012c1ca871d0e3656ec0ce8d130522041cb638231053a4b848d580ad13c218c4054812304ca097414142658e9e)))) (q (q (ReplayFast.packedGroup 6 0x3949bc4017802e05940b58f5a805303c489c400f8052003c04b807508962f3c0fc4097801e01d420b922a80eb00a400794812b2a00047d88075016100a60078029012e000403a80d1017203dc2ac40b9817203440078029034a03a207bc445089a02f415c935505020a82068c00100ea00a40688097032a0c82052c17502e235ba014c0a5082e000403a800f0172025c01493b506a252042379845008e0d4c343844b0a5e02a404e82dd01ee083401d809d01ba0532062c511160d02e6052800f01d6105c25e8472814b000400794810642025e0b0800e80bf60cc8ab4029ab5203ac2ac400f80ea00043788029001e49fca6786b701fa02e4391400f80be000403a80d10052003c0008075276a1a1c9a780c500c702fc054405f800201d401480c500be15640029317292a12fc234816326ba074420b852f066a0dcc0ce839303f60914052810d027e025c02f8029018a01d4000855908d212b400793b50d0e058c9ae81d1262e0014297833506e60e4c12280a50c66105c25f9495033a07ec03681bd0766181417e8c5500c6344202fc00100ea4ed400780292b52269c3918bcf07961a64343934f292a12b402f40c58052003c00080752b6e55fc0e287232ed619ec3788199000a07d4a2e932d24c25c7202fd3b5017e017ca0e40a988a25b2a04ecee1207a061c6cd4029801e01d40008029013a031493f886501520c5a0cac4172c190346c47935524e9031604e8029001e000403a80a908d60c5c9aa8289064102a62ac84bb2c19027601481dd0139028605084b4813b003c04e84170052000403a93b5095a11ac237852f00f601a406888c101ca00140b19201042e03140ca9261006a0e4c04482310151031623f814f0506055427380c50725085e9a68829071219f421c9792832b4ed40b18217006a0e4c044824503fe0d4c6af833507660bf4031c063021a37f41de97f5032a115447f85b516a1085e1b98334837b1c8c39486b706e60eca04ec0010052003c03a85592b5202749ae8162813b000403a802903ba07d2014c00f2b6e000403a80090052027494e83910bee0f0415c8729051207d204ec13b00524a6c25d800100ea003c002815d001256dc2e681bd042d00a603a800f001256dc000809d269a4a742fb83c10e4619f45e78c8b07ca28a40148199019607d204ec075001e00140048001276a0a1446085d10782057400795b7000201d437885f901965174996809d24c219442db4285801e001400495b7000201d4378828524c221949aa86512f720e4c93f83570cfa08c46459329145210fc0cc81f5052a4cb41948224850b51740008075001e56dc0048217878207d67a59157030e37e20f9d3fd26b60eca0e8c46703a107162a69488832b2b4c5648acb08ba2b320a6cb9d027f049c0908e2281ef1014200912a81e3116c6f940b1816237e200bcec702e23ee2007c00100ea4ed435793fd26b212f426080170de202e430185f7001e269c1f195a730ae1b7a05cc601015a029a00bc00501e201d400093590bee005c9fe9595253a4d6c35786010de2040425e860326c60dcc1c9929902b60914043846b022a02e2078c15d002d038e1a296b8802f00142618075000203c42488483022e4d642fb929d2b7612f423581632e2a573c07680e3002e454a071c6af070a166407185d681e30014357807500024d6430086f1015a12242fb929d2b7612f430293fd02c65c54076836f0726348c03d826905aa58bc30440d3882e114a055cfed1e1605b46e140758156057c03a40c5a97e071410c40758156034cb18807508620314aca800108a6104c2cd80f10a5e4d749b1807b01a22194002835b1a5e018c8168a431d4103c606280ab01a656a49ae40d3818a034c29f94bc81a702ac03a800101e21484069871f06e64c5c002860701e74ecc1c940f180ea02ac00086d1262e001417d85b901a7031403a800101560bd42cd841308a502260fa886503e501d60558075011214842bf803501a65ed4078804d01360aecbc940f18156565406284c90112150c000832081a7022405580750a4215fcae180c50992000407887210e3e14842bf842f0a8614bcaca86f1097600140048393081e0ca4079803901a658849c783e5051e40b407b935d26c60a54ab6813f03fe018c5ce40f7848a0cba078c001232a02242908075015600141c980f126ba4d7c9b197cb062a01ec4328651053600ac0fa40f185ee022603a80c5099202ac00095a9000a0224b8a934d01e2031400480ab0de21c7c08084c9000256a4b8a80f7205a5654292935d09b60a1405f8df902da3d22078d34d01ee40b4aca9195017e15e2069c62d2d7d022606980c500020014ad48075099202acaca8393048a4d7408a808881a70314abf407581e2150c29780c5099202acaca800102a205341b9837506ee0e141c0919506a2085c17b935d26be4d8c068956d0ca20a6caa88063205a034c7508287032a566403a94072215085e20d85d92c42037c0368217035e086217bc543000202ac17ad595066903c629c80aa818b12f40628417293e03c2179c0d501b232b20abc4ef09d22902092ca45147a13b451040f1824a03c406284170d5e02ac00086f105e61c8417a852509b612442358473290e002471d844900d2617c0ab91cd28e10bd606280ab0a4a136c9c9846a85e74654392846b08e6) (q (ReplayFast.packedGroup 6 0x505c8fb829892173f9c3618fec920f2b2458981b7155523c619d8ab091c32b5c19d8aa091b72c0419d8aa888cf119c58948d580f6490a128c1b30c420942232c64308ca201a469c06d00d60d7c959480189f22002464d2130bc64fca22fc6b508bd23161cf84552f3d2306bd787c8917f0d44be340118b5a0042459c6e90c9208a48bb489fb0822cba09fc615027d11c623c8470913b2254289889b8a1e2c1a44ad77f161122465328aaf06762cc2345c6ad116d00469a7801083d707ac34548898c4a48f2440c64308cb0fb43f6883108ca482c908487d8c9e5be243ac2bb2a51217e1488a1490af0a9c50542918522285a165c5bb059521168f99772907f4dfca1a4833a89a315a008c011177507960f285cb2d4120be287946490571a343624829826a5352188c2c927d24ae418848258d4a1aa45a9430b86161f1a410c6170d1a16d4a979824823f0b1408f481d87da1ff23d1c5c70f464e6a406c6950c2e18ec40642e190461a4430a85bb05c23012406c5192a811ff63548fd32fd2479a185c2c306151f5631587d488f7158423d92c28ff7207432c47eb901221eca2047e5884648342ef47d78d2a2f8a240c48127bd1f561f196848fa7534419b47d18b7650aa3dec42d08562a24018445f8c32117a157c3ed055d0db6162836c8bdf0b1434886ed0bdd1eee97f92ad0df5174e2da85d28acf1bcc23f85668f6f1a5497c47a3aaf255523cfc6b12a291e0e4898b3a88030e7c200885e8e9f0f8c625423f8a1a2dea0d5c1ab22d906be11f82d9035d081e3448782840b09dc13c9078814b081c0529057040a4292365c6cb0e9e403235fc76b1ec6062475a43cd8d7e14c41e647918402082c83e478b93620ae41c9944b10651e26a9482d30f05029610680a48f0f0aec2464783989e0df23c0cc5309c91df675194ec8cf319e42464775817e2d14c048b548eb3020403c84728aef1d642bb47678efa1dec0bd8d6a82971d9c3ba814a8ebb1d746c5474b8e9640243a58f6702fe364a3bfd02f02d2446a3bec17f0ef5023eaa8808e8d971d3c365477b9bba3e840bc8f26879b0f3486a47798d665422388c77902d21c423bccfa102e635fa3a7c74f01663b0c0bb8eba8ee7185c5b2476b82fa060c76847619ede366c0bf90108ebb3d840bf8ff08eb31d640b481651e451d667cd816f1d7d1d3e0b481651e4d06fe0df81ae8e971d2c7ce81671bb11d2e0b481731af51d0e6768d0d195515f66ee8f2702da403225bc4b70afa5c5a220c61d0d2611023a0c695058a1d2a39fc20f2b651c4e1e295588d973dac0bd8edc879b433c29b8fea865b0f3419646bfa1aa433429a8fe88d0f19f424546858d0a1a1a355c42708d50f7e1ef846a8d171ac41e3468795de2ada342c3a7156d19ee16a86b3116119060b78f42853b44448898537200d023e9b8829c811b023c04688428c1712bc4ca4609987a40aa303c1d927e10fbe31283ee88e318ec23884d88b73157437682c52d4e45fa299c5330b7118063768c8e8bf7001453941fb858a07ea2fac67d0db916e6813914f0a6a451a299c5330b71173e11980308b9b11fc29584e08b7316e481445338a6214cc81245b98a6e45222dbd44d1065168691a91788b37157430a91fa8b33365c0c28edc8b2b2d5455b833b14d9159628583a10ac915e644392df0ae7548c8bf4565aa0a4614a2344e78e7a605a26ec0eb1719133e7a08f5d0b1e3bea264d14322c6163c84c404b809613ac2778af682af055c50f84eb144912d6312822b0e95102625a8408896f12dc0b7816d1bb512de79281731ad112d625a816f02ca3e7a25acec102d23c92069c41301a512261ce899288d32b540db8ab688cf2aac19d8a6088ab4a3cb01445189fe2cba226d1850c81112e1d08ad8888b13ac22242ed82820bb2222d2350dfa21c4926916f10e910e6588842f87420a8a207cad5073e2852200d18511110fbe30e89cc87ab188445f42a38c8e189c1159505284a4a3c33693408083013402042539d06422c871905d04a63e92145c651001a08ec1ea82a285030a041458610850b59141428f5302da38021e0c617172a2fa21dec1811b190e36990827304ee36d219fc33f071a05ec0bf8d6e871b360c0c28ec6867f377c79581791f490a2619f828886f32464c3894c884135cb4ad740c786a62f745d38171018d07fe8ee838b23d50296104820f03fe47ac821409d813a0294be243758c761e7a07fc68901fd08e611c8c8486b71bac2fa435382822f7a021c39b00850d16375970884931874124432f8a2a5dda192c61b0f210c5e289977e84231aa42ca400d8d6e0032103c20b040d068e10881a2862b1634c1842fba566248217bc6192df50bd631486ca807f105c01f42dd8d123122157c643105d0a8627f8be6851f133c86f42899b7235740bd8d72850f5cac46d8d5d02de36220fdc3a103f50a160b881751ad10a0e8909034842f0fbc157839d15b507e60fc90ae83f73f0c1b341f9ad863f7a0fad31703bb0e443af41c98bf6182c22b41c58d1a60920dec6330066115a0cacf3f1eb2163c77c414d83fe5544103413f904215d2090c6d52859043609681211e3503f615a82b3010903de06a8df481e31a040ea40e9a5225742068c1c9297d02e601b93048163488c32f40a18c2a186c4e640978ba2028200bc0171ede3b840be903c80eb) (ReplayFast.packedGroup 6 0x2c8c4958b47124e2cc4ba887dd05970e2456b41b7897605242a082a30786090c39784ad036e0b2c18b946485970e2456841b784861a6c151800502921cbc25e84ad036e0b2c17588851046549c534859f0d221b142d680bf19c60e7c42f42cb95660b2c52642a3848618ec00281490e5e0e4425e84ad07120a8c4a7825f05da160c0028a5915962a8447082c305ea22149138ac88b0706dc52683cf8742167a176cad72ec62ae2151c6290712001412181490a82152c1c884bb097a07ec15189d314de2c045918ad7058a1a94a3e8a1705da157ca2d8b4e85db08ac30d863b29fe2cc494c95bb083a0bb2151c4bd097605242a581fb07120014121854f0a820e4429783cf0b5a17042e185b5243606c4aa882a31c762274ba988870f2e5b844e78ad30c3608acbfc8e9d2b3240a2151c391243655441c482430292150425d92990c0638ec2d38afd163e2c3c4e78a6b15a60e8428e82a2879f090c34d8005072212b41e78ac714b228dc34886c510d220ecb6e8ac8879f090c34d8005072212b41758887110a20ec41186c50d22297c51b96dd14c10bae121869b0742487a121c1490e5e0e4425e8b5916ba61cc00282eb16b2090cbd042eb82921cbc5ac800514e60e444eb84bd16ba1a44593869f0c3612b4362886910765b7458b42438c5216b42da921b0b065b8c5a941fb871e0e449a7925307c61f541218e3b0c064bba0f3c6a50f86143c23c973882930e4425e934d262e0e3c94e83890bfa052423f92992ba25f0427b814102be1244bc983cb005e075401c81e7111e2bfc56a89d108722d620f3c61303ce07ec5ae89d314de2c8c4958b4716261f74bf941fb85d62d2c0fd8a6885d71bb42ae896b29e62c144eb8b17103e08ac20f81f58c7a20f20f3cad115ae25ac56d414987124c5c9a68391097a052400781e7159a2b4456b8acb126e2b6a0f3c4bd07224c5c1c48149001e4a74309838f269a1bb40f38b5d13a629bc5808b2316622d1c31d822b058a108435284790aba22520f3c4bd07224c5c1c48149001e0e3c9a681e714c629cc532893714d1079e25e8391262e0e240a4800f269a079c5958b4b0d3618ec3e641e7897a0e4498b83890292003c0f389c913ae24dc4e341e7897a0e4498b8389029216ec162800f253a17fc2fb934d097612fc3e89461045606ccba78b85103e0e5441382a5232e510c0f3829b06d607d40a081630a86066418b8a8d20e1052694e861316aa223c57f8ad52f0627445978b2112460b1434886ed0aba08ac0d984790d3e16e43008755079e1e543e387a7264e5fe41b582eb05de082c0a489bc859706cc16548958d2e21020acc1b102b1173e935814f2fa208de11b85ce8893112422186108937127424d90ee8d972b34565934b158d0ef61cc8ada81671b2c1de80b282f7288c0bd431796e222545b88317113529061db9124947b186450c8b51162a2b6411685b52c0e2124b6e4a3b8d4250f251cc3a9140d28de30c862713a1201640286af2a191eae2d687aa94573e9c761849d1f6528a60888aba944f5c944244a258d520aba3f7c3a90fdd288e28e851f160d01d603a809c82f760045934009801205ea12cc00904b120a6004882890eb002443a478980121e223bcc0090ef12886004950889bb002426e42098012082250fc0092b8d0ca6004832880c300240304a1d801251c245cc0091171281600493028f5b00243d64929801224a217dc00905f5280e004968094030024b5f49fd801258624fdc00924b127a600491be93c30024b8d49dd8012472214bc009052d276600493ca851b00241464101801204024e0c0092b7d26e600494d2935f0024a0a49958012542a4c9c0092a5102b600480ac930b00248c848678012219a4bfc009187525d600491f092e700248eb461180121842197c3ed065d25c6004942e8fa7046c08c802500f2032a33bc7d306f90b7633b82dc84f709ec592496d9b8e36b41828d60918b491c19a46938d2a1a4c53448578a2e259a41fc83f0d3a18e4baa47118abe16d408f46bf874e2aea223c857138d02ce36584470d7e02cc75d42818012098414043bd82ee1afa0c1c3bd0e22060c0bb818b1ae11c461de87111ed605fc6cb43bd918a25b41de8f6292db05ac0ba8d76918b1c4480642f9872a0be2400c4e9100111c628784708f03192446243cd895a0f323b3c1410ecd1dae3c088728b731a5c2dc45a189d61682223c16b0ed50536105814c8217048c08540ff8cfa03fa04cc099088d079632781e492cf13b437c925f0cca1084337934709a10bd634882f492bf1a5c97247f58a1a1fd216ec6a92d050b463158c70849b0e64126415785a20b720a6c339029904960ab812490ff189443f410b8402042a2b5d3750571012e025856a86135c2c2c283e486030c0418183088f230c0c7ab476194062ada2b7c79129190be63b0817302d2360a0bdc2f90c2105be2b7817b02de3d822b7cecf02d23ae20fec1fd0ade3b323e9d3c3000d0cc63e983308c63422c3188f2a92b34c5c9a693888ae315c45d9412b825604bc71b494f84ce61ca184c3092105236e46d8a5e928f2d6c538833b157524660f38918871b0e34858907d04f237124a1ce61213a0b9c8224447888e5aca478cb3d11e2299a133c69b0d4e2ae212cc25904ce184249fc00b16a924864fd97a3142d24661188269121b))) (q (ReplayFast.packedGroup 6 0x3de4a4860b121256ec0aa88e511f603dc44187690ee30e8492440f791f603dc3b4c97b0a361da207bd5bb02aa539c472854f009a29ec1d0902906ca03dc3ab8e9c8ed30134029804f1e8e37d489d8953093a5fdc8a4460b8a5e252218ac60b06291a3e028858f21211926029804d0c910c56026805300d601a4028806d00de23ec49e8d4b0e5a068448e892d124a16d418a8649a27a116c6fb460b8c161c1c4a4460b8e5e05243058a7b14f225a2305c90100a6013c8a48f47093a44ea2dcc1552b7513f627d92bc89c74edc23f8001091900a6014914e89a3363c0ba81711ac50fd6b5883f502e205947ca44b9857261f401b44b38d6a12e2252c5331561128e34f860a894306c42dc449f8d221a3c0028a9488c3298c556833b1645100e0d295dc8617148418583fd0806003c5ab440382ba155a1fec52109c61384301867d2a350c2e290966f2532107421685212b760504a4a847f0e6229c456c97b716b62c0c34883fd1576251c1858b51037620fa185c2c5186e0e54185836687fb2b6437689352d8e31bc8d78a3c827f16bc09f43eb801e539a1e8c64930510efe9f7839d0fd2460c95243438c7a4c921a0c51f0c8e030c230432793821b8218ec351292e1b72189c46b259d0c1e98084ed0fd50bce27e8807110e302426842e9897e124a171d0171bc605b479940dd825a037493342b18a0a4972131cb4714d20cec559418fa022063c7d2419f927e00da099cfdf1b72059c7c14009801222e4065412787322b52091cacf10062d02077c72d27f9039e03c935c815f1084238405b80b602bc027848f066a0dcc472405b80b6374c03491ad02ba360c0278d6f02fa38242a38df8815f0d8402d8dd3009e35bc035806900da01bc5fc80af02ba027419a819d09b6039c465831d06262884501835e81cf044448040af80a637bc6c1804f1ade02bc0be8e091296150c6ff849d120102be027848e81270014492405b920235540358df9009e35bc0298def093a37fc2508e090a7e628435d80510f2a016c46b888d01260b7c24f84a302460ce4010806d17e62fdc02c82e705d20b8c6d392c32622073c40c88f704b6098c29e88d9006e0bcc1f592d6812737e4028804f1ade014c6f784a11c1212746ff8db500d614fcc5086bb02161ee43b48bd11aa9016e0278d6f00a637bc2508e09093a37fc0358df90a7e62840278d6f00a637bc24e8dff06721acc36f84a11c1201a441b80531bde013c6b7849d1bfe01ac2508e090a7e628435d80511b6a10c40498dd3024608043ca805b1bce0ff41df83d10fb21efc1a1405b80d6628435d80511b6a013c6b783e31aaa016c3b787bf02160b7c17393111b4d024e24e8dff0db6628201bc0371fde02bc073834101c2024c0cd8081122a432a06ac1352b9102be099809329da432a049c0af0126434c2a690ca812739c40578093095a0354786804f01de436c2a993a921ba101c06a8f0d0a5e62947c695870932430420582b12a7903be2a390ca8127024cb168f8d01cf05740574093815e429c0778d0101aa3c3429787710ffe58a486e87cf0eda1e14c528f8d2196039c06a8f0d0266436429784190a8e260454690db043a41f404990530862067c0c08dc481df14bc3b887ff2c521f3c3b687852196437420c90d901aa3c3429780371fde04cc2a380ef1302057454690db043a3e3483e84cd20a6024c27982e72afa10d412440d5815e432c29785470a9a436c86981272172100c06a4127aca2151c86d854d21a614bc86083ff01ab0c1c73840af9fde00de0c88037096602bcb1890ca806f06448658827105e434c8658127094a045c09a8e71023601646e280d502e642c4193856f006e14dc86c412788060ffc85c9651218100de01b81271739129607d84a4905f5654a6784a59f1a00940b38dc5094a032a093c1271ce1067e3af8245033e53647384131a1ea04c46e5449b89363c5a227c373089d209ea40963102c5207e0ae837c8fbb12f4a4747cd94aa294452b924114a503a60aa80e88f57194439243bd874e0ef23cacdb5060a35ba360c1db2131129e18686c1094d17ae28885ea8f1f003c2ab471183b6141484c469d9fa236ac0b68ef08c274c7450f46018dce22222dcc62503f659541274495893e12547a84497a282125c7a045839372046a230c4610fda1e3a21cc3b121f50f0e30c96dc85db0e2457f800514be0bb41e18b010722270c563859f073e281c2078afb0c52516c21c85b515f910e657a8af328b6411c57e440f8d2218ec2dd81b3027d0bb617683c395522bfc31d839113860e24bb18ac685db2bd41c48aff158e1acc1c880051386297c16282ed15f21ccc0a488fd2fb21b7457d83390f550bb60028a5f058a0e444e1822b0c7623bc47986bb0d4a140c92f8401110e220c3ee8a0723062bec1b5960502822bf42af9787083a5744c218af685d713ac1504009a7860022151c69d0e21090e23c851122e107ee31286fa829312ec25e83910292152c3978243036e2d544e882a30712223c56a846903f62bfcb9f84388547090c25e81b7164205243978541097612b41e18b2f111e11e45aa8b450d1e157434d86e907122b5423482c528fe047c20785ad19c61dd20dbc243029215041c884bb097a12b415183c3036e27244e389d3105e27320dbc4bb0292150415183c3000a090c25e81b714de) (q (ReplayFast.packedGroup 6 0x149425e940d0b92160c2e3843f0ab611bc072848f0afe0f9424942af959619440da88650d9616349ac86af0de2160c18e8ac907da3d04157983502222a92157c4f70a4a107c354940d0b5a0aba365c431036a14bc35788650de211ac2c68583063a3d2c89f83ed103106d636581b515b11e9e2d885b515d106d62d3838f10ca4d341c88ad715962b4452c81b5104e26fa0dacaa108f21bac2ae898b0f4e06d44dd48279122268c57144598d1a12bc22c481982222a8a3ffcad90d97169c56b84310d951fae34a868d14de00145aa46cb95921b2c565850d1599169e23f848d001e2b52280d65b254645a222cc5012671078e03f808108b2169a0dfc1e3037d1fa61d08ad68f9f0d8410b47c5874602b23dcc5d1017e4552031c5d100c51e561d092968f131dc4584478785da2c123c2c1111e3d0686a0483af03411dae6fc945d108e4d8c67d4769836247ac47396748e9f051c16288392a911d06274842127891bdeb63854910c91a3e15c80368c931a4434d982e880f101c89e460b8c0a17fc072898481d308b43a0401b803603a22e7c01b0b9d08de00d82368bf3006c47c45f5803621d22e9c01b1065168600d874e840f006c103458f80361e22293c01b0f0d144e00d876a81fb006c07e42198036086221fc01b087d133e00d93a8898f006c94a40b7803602da01fc01b007d08e600d8238892f006c92b445b803631ea168c01b05a10e8e00d8c6e86bb006c3e243538036317a18ac01b18b50af600d8c588577006c62b41a18036314a0cec01b189d065600d926c82af006c0ab41858036311207bc01b098d02c600d8c408127006c42a4085803630fa037c01b12fd01b600d8c3880d7006c15d4031803600c2034c01b0109016ea97958e80a718f44104051830a3b0a026c1711b19008e31d80b080433bec847849d2129007e30a97e28037008400d8935124a240430b863b003e1a9428e954080430e24472838f00420e440118389009a234c1ca801b125a22d444b859f12490136026801a804705243998022809f125424b404d919623940ef892c805312b4a73401b927a00a400d80210aa215143988d4b00da01bc2ec804d009e249460a80a88053008449e802900d201b402982bd032a352c028804d123a249446588a103b60e1447d8d27018636a2029c3af06a500a601480930726014c6a58051009a24d448e892511ca232c45a855f0c72007c47488a10ca25df448082a5049a174c48498351259014e432804d1142016c47d4029803601a4037931708dd008e0298051004601b4037929d269a25642fb84590be9008600d806900de11ca00dc0290042006a02fc00507c64f243ea402180a6013447d805f033a44fc48081a1093a150c8a6401b8036252200fc695000a22d200ed2ed110d006e014801b1296068200dc01d06ba006c035401d803e0074010802312ba003c6a5895b0046008400e801f12ba03dc4b185b500da01bc2ec895100a60144027914522ba127426740f791f6013407b805b06290d76029804d00bd0c5600d831506ba229218ac01b062a0d76035935a862b1abc456800f275e20b445385210aa5006e18a801b22310c860618dd6862b0ebc45083211a960c5448e43219196065635b83ad0329006e492835d072a0c846a583a300da01bc2ec8051009a305400d43a3872a013435781950746233c02dc0c300b50c560ed831486bb0e541908353114a0e54190835306ba22bc35788ad1146352c455804d009e003c9d7882d114e055419f435d872a0c841a988ad1a9622ac036806f0d7616d42ec915886a72a245bf89fa86430c84450839d11c90c861ca86f100d20144026806d05322a245bf865112f218420cec04f1e9501ae026806b00d2013c036806f0342066c290819d0bf10c560289092834301340278320832b0b4c987416d81860e8c4b64029805205b40ca816d1291065638e806b00d20134027819b06b905b6492802902da06540d0892d0b6a240482388fa83431ccc492893509ee49f444387ed034216b42d78917062a242447d890107da0e1c9d588f4862b259c9a788f4834313dc93e8887106223ec8c08900832b0654398893c832b00a40b68195127a16343978521135226942da8964832b05b401485490a82065438e892d00da163403785d9124a16d44808053009a013c88e852718e635b424e8dec832b1bdc39b416d805203dc2a094e70a5903de6a5891c805300a46a5891d00a600a407b806b00d201b40378731034205b48aa868f227505b6035806900da00a407b806f0e62068447d816d030e01ac034806d005203dc0378731034223ec0298051009a19246d8858f1bd105b60298051009a013c0ca816d08b6359a0b6c053009e3ce207bc8fb005203dc02685091bea013c7a3806b00d205b44aa40f79a96014c026804f131a25bc1f6851b1e8e37ac08880c311ae5b1c4544029862a23ec07b851306a6182c01485a1122100a6026805300522642305c353062a03dc28988fb00a601344b7802989d600a21a9c90101ee23ec027850d1e8e0d4c49e4513809e23ec4d585131e8e25244bb83538a26108c029804d009e489c23c8883246613641a981790a9e57fa07bc31511f6014c028804d009e03dc4d58989129256ec94c94e702aa180c2a784bd0a3e23b481489a912ee3d1c0ef816d11ba37acb1f83ed1341) (ReplayFast.packedGroup 6 0x5ac2a4855102ba4954439816f070a1ee20b7d25528b90046328921680170e140f6816f0022002c6af82592d8e491a12cc16b03da496c398872f0022002c61b8381057202fc44f9331127e1a34055982510ee208ca1a8a132d7a2c3a0f6c5450022002c0b581ec84435134a1f41ed9fee437c0b98dca82df0044005816b0eba20f47c781671b8d0046005816b02de211c9b18010830306044a0416f82de50241c081ed291d07e62038f171e36126478941eda8121a64b63816b186e19443978731095a003c5aa8bcf03da1a4455b86c9169a2c84bdb886310c2157c37387452a6e45d40fd847915fe27444f48b2e83db2a7c34686c910c61d148ba92ff14ea0f8c548416f801605bc9ae8079287e15140b5828f1fed05be005816b2892512cbb7801182de3e3c7878ff080170e0439883572ada0b4c00580cd26ba5122005c3810e620e14938800b0e320d5c169816b242e0044c0c81ed0cee04d411086552d9d07b639883570d6e1bc4494833082570174099812b03961d4472041cb82e605a46b940abaf6e2cbc50a8b110c961b6a008c3810e620e14938816b00161c6490b85210a821cbc1ab82d30d6e55ac8d085e10926072c00880ab07c622520e5c1ed0d6e1bc4abc938f2e2615ec4fe897102020f14018401187021cc41ab86b705a605ac00591a10bc207640a0838524e21c6490b85210a8a13dc397956b0de24db41bb815f002202ae0558287113e4cc418384b28023114c1f18010815734f414340118796072c05081f904b2164c3f386fb00224cc405547e790f221c496f924d29e62ea45c096ad173d09663f5849e83f324fc143400b870a0e0439883570fee05040b596c70d6e30dc16b956d24b6057c9ae873124e20d5c8b386370c0617dc61b96c70e5e096400580bf83f202fc0c581771b1102fe6e081731fd5002e44f800b26621a3430b982510f220ec3f38be31a7a115c1f180bf0cb10966398927106ae459c31b8c372d8e1cbc12c889f26621b6e3758a15169a2c444e88a6d0abe108c1148625246e462212cc73106ae5b1c14381f912fa2cbc50a8b110a2a08120c0d6c726c505ae38e83ad075e0dcc12c86db07021cc41ab816318ce05ac6ba8f9502ea3d820b5c1811b1605ac6e7418182ce06047fe46db87020eb4398859500020eb412c8373075e1c742aa8d39268a031a12cc3af28ba0962168cf81214605f477e42598aa20dcc1d783ad0e3a1cbc39882d104b20e141c082b906ae427c9988d3d0db613b4add889e84b30e141b9871d04b256ec1d687310bb70e04448425985a20ebc397873104b24cc449f8d3d0d1a31e4259425984b20eb469c4259875e0ae41688373075a1cbc39885db07020962168c55106e61c7439883ad02c20b423dcc2b9213e227c25985111f2a373c0bc8f1a85a3552c1c082d106ae2382168c38108a6552c0cb8595112e0b441ee9579271e1ee2470c4532af204c487a8b070a222c2212cc94709da236a04cc09904b11b6e6e68f928daf1044a5f95a28b531ac42d442b787160ada330c13d0db6198232ac6d72b710bce27484210c760bca219c0c315bd09463cb92df0aba08ac8bf942b264e094432a84332f0d23761a2888724f92366210883e91af373c6a882e71b45234e1218870919f46244e648cb82be0df2019d3b3017a00ca45cca29164908161028db304e637021a4c54b01390be61a3834900d1063e17c818e844304d411048b5a9ea4e02457c5b52f311846036823d0c2122b6358940a9157003c24648a986de219a453c46b228d2296161963691470e3cab588a1a69a4c5c33c489d8e3a5804af14297847a22e414b829e91370b54b9b4139827247f244bc4670a2a2242389c713092522563ba8b2116222cbc4168b4c911b0b4c263412f825e4ada06dc0db1a5d22269a783e30c56494c22b8419293d1dc63b891852fe121d6aa885a490ab212432e483fa5064a7ca084835a33e21c492682ea8b43109c2d084c326c11f9635786dc8b4b16acaeb85a48f6b2abc0888b188ed3421c85782751bb91d26164822d0c8a076c98392af0f6a20d40bc87488adb15b43b4460b8dda46d2259c4471641126e32684b2880f043c24d43ff87fe101a119c60d0c1506fe11981be834319f40d0457f8dea15fa16bc2d7005603ec19845878b0e1022170c81105c1047e376811e85170ebc1454061a47e01823c8c6eb0fc918c626084c300d10c7e891879122090c06180863084430c7c08c421384420652058c21301611dee3bd883f030205f46b0483f9aee061c75d483d8eba05a40b98d749073001452f48378c7618f458b47778d720b5c927432584da53ac19242dd845a1e8213fc27f0222146c1f682dc831b1cb40c6800f0655199e1ce84230a2a051c3bb86730cce19b433a910090670e8443f482f8fa22044426832483eb1bac21181f4904f1ce425c48198a2260123ffc22d18151b2e0a494e68b4f16342c14207875a081c4b8458da4fe523a2bfc48305b6493a179c74105e50f96c3f83e488ab5d1c1d084548a0f1444515446f8d46141ca6f41b588de06d42bf872d15ad11be2d3846f159a09c4565457f8afe2b62237c46f159d15fe5658ad50b4e00145668a590d2a31e2237c1b50e5e1cc43ff43e591aa231c23781390ab50abe2469517092506d62d381b5055e2b4c0f286510d5e4d6443286f10862))))) (q (q (q (ReplayFast.packedGroup 6 0xc0298aa1156e2ab404c852115562abc21188191012001443d95f7149902665568099000a293204cc69f0c2e2a8434686e72bee0b1443c88711062017c55795bb02822aac9c8936f072a30dc55a405fa49a11e440c85ed0ea9014e02e805b0006017c0298399059203d40838b19028e0262083c05d0006016c02f805301ea0b241cc95bb0282026207ac00300b6017402f805307321a8434686e7022203d40838c8901e6018e164839900c5041e02e800300b6017c0298399022203d4083810f90722bfa083c05d0732044407a82c90d1a188c9ee80f32b7605049c840f381ce2cba029c053159a56ec6449247158e2b2456581b50a3604441d981031e4d014e56a8053076606d4563800f159611e424986e707c62b442ae85bb1856028e0028a5880a730dc56a805315a5017e02e86a10dce016c001872f0e6213dc2a2871d0e2a14840518ad5159a2b2456586170c7a04449a58479158e01540028ad306ae296419d82c3020e040c02f830f03b20f1c079405f800a29643d987af10763094a81805f15a1041e161833b0d421a343738a3b18da500a051c52100ba016c1cc80a3165e1ed407380f586ca1ebc51d40a385920e6402e86a10d1a1b9c0a3809900c711e44378062813301743468b210c2e4e42031c81908f25d5a02ec73100062b5c3978b5b00b62ae45aa805d07d62cc202ec2c916aa185c1cc81470fd64e4202dc0030e62016c5aa97b715aa2c84346869f00ba2cbc0a3851100c6285432883b12d8e15045888501084622545a6954904721192031c05d165e051c1ce85eb058a29b41c589d110a24a240fd405d8d6e1bc4290847f19125b1c5108aff142a29b4311973080b71adc378805b0a4259bcadd847f2532028c1d1924e80b7017439880030c2e026402d8063159a5cc4073c00514c9018e373800f00c62b2c34f851108f24d2c563800514b24f1c56882e110ee57da06ec55d05c21d4a031c6172e62199c031405b9662016c56b40998c2e1b9c007809916622c8c50b8ad71626144432883b10a0218f42118b4f1032157c4038843044e220204cc00f01ba140404c40dd941227fc5058a0d08462064002880901ba27aa04cc09915a62c7c5878b2d08462064002880914d6037643d95f68133185c31c85b500a62c6458487fb26dd014e2da827d0132014c58340998abe185c416847915921edc031c00514c10176007872f0e622d6c02e8a192d8e14842808b510b6a09ea02ec72f164a000c3988b5b000a1a7c56c8a7106160b1434885eb1665016e3338b1280ab20b42d6934f0f4d01460b180990925005630b805a801718140d1957704d1000e001816b070a22340058339119a003408787310e5e14bc00a8c3703de13dc2a085450a920ae4423805d07025544028805500c502ae31f863d13d9018e4f58a61018636243ab8d4280a34cc444f893f09661b9c34f97a500a22c444e88a15123e248c21180c30fea462431282290c960fa443c884301ba2f92028c93f269634f434f84790c9a1adc02889c5135a030c3fa83e70926462c2d183dd2c41014634f86e723120a9c43b82e12316284200ac003070a002c19c800d0e620bf429780150a8a152438c838100a20ae403185d1029a039c055819329323902055c063000605ac1c287310e5e002c19c800d002a1c6402880e726620fbc259888d113e174446683812aa2043c0558775020e1f84153826f138a0d6c4e740e7800605ac1c287310e5e002c19c800d002a1c6402882b90702018c2e8814d0a921514423805d119a55442a082fd0a5e039c24983cb0eea2d1c1248b5a81cf174402a97f51215015619c894300aa05cc6ce82e71a85014616994492dfa0142031c06300160ce400188cd05a605ac1c2800d002a0e04aa885490a8a150439886b70de2124c4b88a1f2d1e081c0ce8079136215ec465935d03a2039c0248a6e81cf000c1c2800b06720e040a688cd2aa20bf4297890b2fea0ce4024406380160ce400188cd02d60e1400680150702554438c84f7111a1cc439782a500a24cc444f893f09664d2c8c58d3c80a30b4ca24932b01ce50fa00ac00300160ce446687312d8e551c3ef85f72d1e000c3fb838102ba05ac1c296c705721cc40058339001a060446687df111a174405f8015136a27ac15380aa802b0ce400a8775020e05dc0b988d680070144005816b0e5e1cc40018063303203d42ed80b30a8a001c204948102de0b34a24867682df16544a384ed11b6017c22983dd04c60f2cabc8249271e1dd207ac52110e5018e03187310e5e002c27b8521070205042ca894708ce224421184612a92202443d80f5025757dc53740f59122108c0a084612a92202443d81c5128d018e0018051001605ac398838124b616540078063291e5022031c595001e1554b188c37291e1cac1c285f7057203d403187df23321612001d247000503d644b8921040a1da2001c051001605ac3978731303205bc2a085450e2a1c642908c232ede046c08c89d906fa512401680f5010201fca268595128e119c44882270bfe08d40d493c30b4a0fcc2ec874b0be605340e7800307fe161470d812a82df05ac0b7976f06f905be92a805102d649fc2aa823303050146a2f816b0a92002c398815d10e605bc1c088970ece1dec0288d7e80170e04005854903da05743fb41ed8016517c005873106ae) (ReplayFast.packedGroup 6 0x17cb63891328ba02642888b1a80bf004c00794e705be029431783910dde23c45e187830ca2017c308852680bf004c16f88f10d0207e458d403d8026003c657400d823e1a7c00686bb007a1a4425786c910c2028406d800f05be0e44a738389278e029402f89bb13462b4202fc6eb00bd047e05080db001a00f40078391138e268c9e38b1c814300f406d800f01420e444e38af50712539c5658b19036e0b1411588d88143003401e80db001e1aec34882df00261bbc257869f0a0a1b2443587470a7a02840c8956b2ada11d48a685330e3a24a4320829c814311ac878400d807a036c00786910d760b7c19d8391001a11844db869f29ce22441c486eb08f20524550400d801a18bc0c980db0d6e0e4419c803d001e1a4435d82df0dde0e2424093c7014a13fc246849308ee0f2c08f82c5014219441d882048143028435d82910c7e2a641ce91710d3e1af442484470cb5047e56584a315a100360c983390d7600f406d8013023e090425786c3163200340b4934d22a65f248b0400d89fe1adc3778191140a14ec0068817159648cc8c182a082d3004c1c881692d8e15ac22383cc82d31adc00986ef0e3a25d42359027222605a40b98fab1be60e24be54241807a036c0078013114d047e0c981b7095e1a7c08f8af708f21bac1c889c30d3e1a441c48149158d047e0c980db0d6e0e4435d803d0d220b7c30c84e9014a0e2456686ed115611dc1518b2d0c9a5a742d686c5023e21a42f3952c836f2bd42748b18832700f41f580da80bf0b1402f403d8d220e444e8803d165e1bac590869f08f20e2456a8149858a051c115836b0bde064c3e3403d80260e444e8838915aa08ac16280db162211fc34882df0dde2c84257869f02921adc22d803d249e05040a98a1507460efc57f83d70921052611582c50d760b7c55b859507325e249458b4505ea1f1a01ec47f0d76004c37786b708b6493c0a0815307460b541b587c71046091c2d68ce30eea0f6c01e40db87120e4406d80130dde275c1208adb04560b140a48b3508fe17340a08153029e0dac24887c907964b7c3f6917f16964e4c10c8b0505aa493c59386b916a621b458b414993ae0b14376822b0d220a3a0a1c0130285036e009850b0722036c16285650742200c4e494471106460c1b381410b99036e1c480db02922b44565867115a9052600986bb02871cec9a640db90c245bc28586bb288e09eca1840a5814a2cac0d98b3101b6224455786a1130e2cba06dcb2b1662036c5978143105e28320a1d7db165d036e31080db165e50ac408884d2dba2c2206dc5ad0b62050a052c3911391018e37580628027004c12c8013262e0294009814902c2156a052c2510026029415797b522661d8c06d97130eea4562052c0a515fd036e20a9620814b004c1288391071e5ed415781b7091a124c45088a3090601f4040808307f61054208811703ae0afc2ad8f4b006e3a84052816101b611f2166c5a5079216aa157c01304a2592cbda8149055d094616682510996004c0a4852d0aa50b360098259a62e09640a48713091907d631e81f510a90946365825116620e4412c838f14ca2cd459589c9081e2cba128c6cb04b20e241c7964b07222cd45958a65159a27245978af72e8e09443e44297a4fe1acc50f427d8c76289c32c42638a3e10ba12cc013269908f615c889f006d0566337924d09b1008e35285190045051603c956d2e95050e6718b2c81bb1e5c1228a17127e24145a380af8c361e5c41d8159049d004e1c4827d01ba2b1c1c889bb0d962b3421082590c321ccc56b826314b2000c56d869b047a145cba9888725be20ec3e88ad10c52004c33a88b313fe22bca2d8ad280271b2c13e8acd00062b6c12c80dd158e098c52c86e90e662b5c34885172ea6221456580af028a050c23c81490d36237c471847b2586158c009876d0a5a3244b168c1284fb09f4001839113ae08ac1318a73058a1ccc5ae86910d962cd4376828fa8221f1c3e5880903262c9a13ec3910d96098c12c873304f9037606e825900060e444dd814904c629643998ad715b61b2c56685172ea6221c96f87d1278e2b4206ec25907221b2c131873301ba09f61d0880314ca2cc42cf89c881bb1bb4001839104c629cc4eb82c504561b2c0018b35164e11e43998b5d0d3e09641c889d70c361a4441b8b170846210406e855f16962d4c1f1937b2e2209f42d681b1064909f60a48481047a1cccb2d93c710bd09eebf297530fd109bea1f816284c7001412cc38f14da0e444e8838915aa000c5ac83a12e8e4a3c4459249162108f61c480030e6661cc483851f04b20ef41db86ef047a077c56581110b4e097e79385451e45096612c838f149909663998003047a11a41c88aa104be0f3cc39423db0e62b5c55c8b550c765d8c1c889d28033006486342358d660c9a119c73700061cf2103c3d9052e08141d189292af643b4b4a8336840b226c4ba82fb047a00c20f6c3a1028e0db200ec3a9003a0f420ced5310ab5064e34f84792da220620c0c119023601fc016802b03e216920b7c5210f1d05ae408942a829b0764108410780062c1207ac6fd0dfe19a433585e500e60daa04ccf8b1e1205e46e0405d896600da02dc4490925014e0da89fe8007017402d80030e5e014cbdb800515b22aec37686a114e20c2c3488b3300c62c92029c05d00b6)) (q (ReplayFast.packedGroup 6 0x341c889cb0a16007c06d83891376274405c95bb0282028200fc00d00120e4416f801f00ae27241c4804880af0e441c488031375007e004800d003e0e2405284cb00ae200c078401f803e029616f8009001a004c1c4804916522b345fe91bd165d007e006838900ae200c56a82f3158d00360098131166a0e444eb8b4100120b7c5ac861b001a0e2400f934d15b60b1411594110f921d04582964916a60d1458b400d96961a5c2ae8131166a0e444eb893b001a0e2456d82c50456504459387c9049a4b7c052942a8263036c00482df071211fc02484f081e34ee40788ad2824706cc96f8797285609b42d68ce313fd00f635382c30d2e1ba41c48ad5007a491208fc6a3240e4c2492f40f195922b341c889bb15aa03c430d8ac72a0211ba078c01307122b3c1798ad481bb0e8c50140db802614aa05cc63b0722003400987c7251e222c8ce8795121e272c59b80a502d502be00980af159e5eec56540af8c76004c1d0879530522c6a050c2c507420d9a03dc63b07222b4c22a89ce809318a494e839100261bbc2e6847f02a6053c10c94e70cf61b3436a82ab2435007e31b863913b62d4a004c391001a274c057822b16aa186c00f81b10012093c3cc88532d562c4a004c2df0722007caa8800d014201ec5a38049269a1c6438e86290dde002200fc391001a274c03d8b4716aa186c057822b003e486c2d68b1311824a2a03dc00d00f62cc434b855d015e007c1268b2280f70e4400689d3015e08ac00f928b0f8e11fc02f401f801a0b2c0068ab901421adc024839113a60b7c377822b003e18a49a6871d0e3202e42d6969d24362d3caa880db00130a9449f829905364dc403d800881b700345aa863903620e444e9861b049e1e64429865e817300345aa80490e321c741c889d30456036c05c8a170c7e03743e4839d2a0902e631486b707220b7c37780b924e226c44ba889b2d225a14b1d921b2526084c0f7814481730e4400689d316aa186c31486ef01722d3c31c865b10961e4c12781b12d1a5a3c03d80090531036e0068b550dde0b7c1c88629054a24fc05c8b4f0c72157c4e9861b04561bb435b820716021e744258359083e2c4a05cc2390871007e006839113a62d1c310801f0b5a50ac408884d16aa5b74589401f872200344e98b47157202e4a158b85102221345aa893f19c6007c5a740b9872200344e98b47157224ac05295050eea338c1ce8a16814b06cc310869704560b143e487c725be1e5c3d4917f264e5fe41d282ef080a082c05c40a1801a02840528143168e003455c8b4f16ba012427b839113a602bc16283a10f025d0cb798a16815f003416540a5801a2d7402484f70722274c1d3881b1106460cba382ca814300345ae804909ee0e444e9838915ae1fa422697468093028402480132bde06441c8800d13a62cf40528b5d16aa138c5918b3108f202bc2ec8801169e2c049a782cb12be2d1a057c013001a02840528b5d16aa138c5988b230a22003c02482df1272064459e83910dde1ad4502880116020b2c0ae8493028e141c1f180f11ee902961c48ad702ba200cadd8b3081430284971800d16460284add83cb001a004c589839113a60e2456b822b058a2cf416f814106d61f2494792df1076222c8bf8b47269a489c5ae8b550c36003c31e96dd015e14cc06e85ad054a521cb188651011e486a050c00d166202840528013001a2cf41c889d305960b14115883f08462c4a052c013072200344e98b3d09d214dc580862f253a0b2c1628803045650445ae87c90f8e1f2c3f9880916aa2c8c5e98819157217a4b6380dc8143004c0068b3d166213fc1c889d305be02842748b0105960e240a38f6b006a1f545a381d51f950286009800d167a13fc81a409ba3164d3c1f181b90925025e8c583d910e9017e4088572807b157444288590af10036009800d007a017c2e6838902822d04567869b058a0e841b3928f11162f54585405f871200f4009800d1652015e0098122807b004c0068b3b001e00f40098cae8093004ca3a403d807a003434882df00ae057435d8013001a0b7c348803d00ae57bc1c897cf012e5b1c489877d0dde017c0488939001e494419995510091025e16f86bb001a1a4401e805700261df4377805f012257bc1c897cf1272003c47884930136066c04086790c520b443c186510e56025c14a80088137004c24986ef00be1df449c80e1012f55e40fc813116d50246007948e80bf34e435b8a0480af004c35d83910dde017c04896c712260ae4071803702c6015c35b8a1f03ba18a403c81830e361eb202bc013001e1bbc02b8a1f010219e2048c0130dde029202bc6b50d6e163402b809680bf1aec009839113be003c02f862901221a6435a86b70b1a1a1ca33805706ae23c41e581f9116a2e5a048c05f0bee1c0c391405f89c6003c1c880130dde4a741c48035291e149c500809b0ca21c6c48982b9017d00f60068013001e0e44377862f29ce4c5c1c4803d00be057401a948f0a4e2804bbc809b0ca21c6c0488913017d017e35d8013001a0b7c01e86ef00be0284052c35711e2169c1fa40a180be1aec009800d05be00f498b800f07221bbc35b93c72d8e15ac48980e3143e124c0b1807f026a4ddc0eb804880bf1aec009800d05be00f400794e707221bbcaf78939091a5f3c249867d09060f8c1ee8a05014a) (q (ReplayFast.packedGroup 6 0x63a079c3370166000c19886b5068a194411d92610a420d6414d829f03b203cc0078211969a2c441088b2e868b0cdc35b92470166000c9b1834486b302cc00186b7248e4d7c1a2c15d06690cde05980030d6e19fca248309063f063ca2f833e81671ad40598b390d6e1abc59e831f0d1a0e144e5838103f623c443b8823286a2cea18fc149016702cc35b838506621abc18f86b7136e1adc35a86af0d320e0455c824d156a29348c48877104620ac2da8ab6863f12bc55c41a582aa00c2059c3310d6e1abc19b81a5291e12b4201927f2afe0e0418f871724b6141408880b31e36050444884eb17a64d9c269431f85620cc20fbc23300190696357867d034a0d1424641a58d5e1adc1c083570e2a1c7c19b86b5063e0c04275835903ee0694a4743598d5e1adc1c083570e2a0cc433f944902aa22443c243459916216a19bc3370e2a1c7c35b867f068a517c08c811b248e01e401294490192063a1a2c345066e1c5419886b70d5e0e0416c8784868b1adc357838106ad0cde19886b70d5e0cdc38b8359068a12bc0a143598a0a0cc21a2d15b08060e0416c9108866f1abc0a18331095e0cc435b86af0a0a04441a2945f248e49fc19b43459e9a100c1c082d91e350d061c2830a866f1dfc7d9430986124d8c1be43318d6e1ad435780a1163e2c8c3468385138e07ec43b882307021184a1a8b20807b08cc01e427f8df64bfc34a8a5a83b7076c322827e864f03b4a4e43258dc605a436e423f93ce003c11f430f8d2a45e211fc451174a08fc5cc430b852e1a3a026c18700990c2611d93c2842f18cc05e845708a601b4098835c833f1b842fc86dc827f29fc09f417b842e067c0bd81dd03ae25140c942e389a20b8a17dc51d09650bd62a8828e85e71b9c9fb4009801222e2177c009104d0bb6004849e85b700243e642d98012251a16ac0090d7d0b2e004844a857f00243c542af8012139a025c009009506ee00481ba824b002409242ad801215a2155c0090cc50a8e00482ac854300249df429d8012590214cc00913650a5e0049330852b00245d74233801208ca148c0090e690a3e004873884f700245a44271801224ba136c00913a909660048b0284a30024499424d80122aea120c009143108e600489f6843300245b7421780122ed2109c00914b9083e0048a8a841700245a8420780122e6a102c00915b1080e0048b7c83f3002458a41ef801228ca0eec0091741075e0048b8a83ab002452441bf80122d7a0dcc00916ad06de0048aec833f00245d6419380122efa0c6c0091535060e0048a7082f700245b34173801218d20b5c0091529021646a987f08d9006e433857f05b2006a018c0853032144c1be842b085a0b6c01840958de6121404a41698db2539a0a4c009167d05160048b32828700245ad413785aa5bb2098c2d5037d048e39487270c065efa090c20f04061a7208fc44f096d040e9a2945d0ab503ceb1895fb0ab5036e001815507f902e6275976910f220ec3f6861709f647fc8ed8673131d02be004839281430024592409b883e0d0202ec3b71231003615c819e80130034590800d00120014531403d85720172009cfe5218e14d4861400d80260284004800d01e600241c8801301720e3c0578a6d001e00f498b84810e5a29bc06d8a69269e22248c583e30136575c30195510d0e16aa06dc81514c100f60048a5f04e200f453740b9871e002405c838914b102e6004801314c2036c3238391136a1c1c006852309f208ac1cd839f149a27ac05c878709d2189c64a8790817300241c889b514c21a9427c862f2fba220c081861b0171040e0048a610c8e108c375839111ba0d64535855d28b629a206dc647084600241c88013136a1a9438384790dd65c7c387977509d229ac443888305da460c98b83892c922964534970504565faa05cc00914d90286004838f14cd00f60048013071e11ac0c68a6c801b00f41c4839101420024006838f14c2297c0578a59136a189c115870a81430e3c05c80a129cd02e61c4842700260024a9a960102820e441c789b514c229643b880ae814318bc1c88013034a56a423f931709220f8c93583d7024261141ee81d702be0c22006c00d007b00241f5888e801b036c94c8389085a180c30785fd001a02e41ca801325b630dc395867d09c21aac0ae80a12d2e46acb47803c81e3049c55b40a180264b6c3b0800f02061292006c47f072a00340508389042d0286bde9166801b5b1c1c4800d071e0282077cc69164d028605080ae81730e5437780ef0712085c96d86b30172137c96d8217072a11dc344899f01e22c5c1ca817b164e2d4c05783ed0c861ff2078c39500260e845b4800915922b2c52c8ad30c8e207205cc60f0c0610b4215973507461ef4243924e815f002453940a5826e0a5a050c3a114b101ee5648a09072e2aaa028c99b00a1015e35986f30093184c8f3401f866a4d8c2e240098012003400f804900120034357872d117a0e541c4801f262e0e44009846b031a27441ea8ad480931cb498b80132f0611ac0c6401f80260e444e58009001a1cb4357934d117a2cec1c4800f166e0e544cb8ace801b036c00f800d007b11fc278400d809200340098389007a2ca4597921d159900f61c48049003e003428b880315aa2b4408f803d00f62a840918887015d012600683910092015c4e440498026) (ReplayFast.packedGroup 6 0xfb48c7910f228a11e4330841b174a4c8c02095f9211e06b48cc40ad80f61abc392919500aa16b40bf83ed035e443c09886df001e1bc435785ad035e17dc09e930b0082423c08481a3015a162c8328571225501061398279006e01046f741afa6160fda0bfc5ad16f6003c3f24123a75e05fa03dc07b0d5e1eac091800f27fa13dc8ca86dd0b5a284c0bfca251192460203dc6af0f5605e44ff8123001e1c9431b91950de228bc0bf89ed28360c74370807b1052069688f910e82ff003c09886a90abe07bc30b86af0de257dc3db887910621644309849482f31abc02a81a52e7504c62d687e482471abc3d58a14822f4cfc50440ff828a07e4333820481f705140fc82050cce0902076c4bd01fe1232024c6b30091034e0c1826d036609ea068d7e5288e2d52052c0fb022e1d64195400d814a12f4006813b01a600341c5800d014a03441ab81310a860d4c2a7854d0a860c5c8ab40d387160d7a068c0a50a86153c9da9483014a073c2a78543002a05741fe80d1069a07ca068c0a5001e150c2a793b5001a034444a400d801a086c0e7400d801a034c1ab80a50a9a153c0768543070200141db97b90cfa05742708ad5165e051c7d685111641034e25e80a4801b072c076812306320e5405285430a9e05fc1d581af2d6a0d4c01b829501a600f400684b9061608f40bc97a50fd61a7c38684791d62326483982e526f9034e05281990a9e0584069417f814a066405784bb05f1048e052854f02fe1bdc05781610332034a076c12301da0af425d80a48247029402a81230a86153c2a681cf068e00dc05782d3103e08ec0bc9156839f029425d843f0149072e052834d098a10fa091c0a50a9e153488c80a500aa048c96d417985f612e2091c381097a0d5a052d4ef0246072c0bc957f16e6029488c8f4b0a5606248ab41cb824605e4abf86d32e761c9423f860302ba13920dbcb2107da2c420cdc381075a23520bcc9310672066c36c86d3235a569c433815d0a4a08fc0bc419b83365c540db956c81a70be41a382b70716105c20980d30395066e09d90a10335072e01b91331a7906de1a5957e8247048c54e41a9846600da0cfc60f2ed906762e387e4832706849e84185851e455a0bfc3ad00a905e67048fb902f249ca0a8c4cf246103fea2583ab02a203fc0f4852682bf15440cf415b846600f4257800c82af175ca2e8586826713ac91987452d3213f2093c9ed13de27c411c844513f1048e36c95a8813f009c04f8329039d047e505944b155904760889278820754bc9a940f78b6a09f2079c365110651b4944918681830bbc185823d057200dc3c184b3061e5e9205fc017281102461d7805480ff493c032d26b02a6055a02ac00300aa1eac07988650de2169c0328ab7024e4cec79540658006015404887aa80ab015403f8003232a019405f81a9172228fc5d58ab707da030cade80c128ba151c00a811e818303041a8819c818337bc811884726c61672032c05500fe02fc5ba405580fe03dc001919500fe048c2658055170e28c456f839d028e04cc7d280c1006a448c2768b61023a449c3a4986d156e0e340818065066904762d6934f281a2e0a02ac07f142a000c8ca807f0246192c061813315a62b8408e882d09da16b45638055281a2d52099c39d028e377c9b18fa48247075c0ee81d5032606dc211832f2686206208fcae3147e2dd41ce8320823b27fc569843315be33d4570410381da1bc435b944d2006287c049832c810f0e7456a40658442019415c407f8006003c081811f031e047419a801500fe0e2c03a407f80064684a1f944d006e156cbd6807f0d6e465416b97190c0a02fc08186f1006a056c05780bd242a307c04382450c26029cb17838d0ade1e844758a16823f0574001800f023a1adc08186f1140a0cfa08ec003001e040c14f815d063d02fe0018521024501d600280ae8073005401c886528963cf430f815103d217d201cc0390466016e1d68385002a51440ae815102aa0ae4067830b047a00dc3c184eb20725f5c89140598266072c7af8133039605fc6c440398072005429c83ad0b1d00e61d683850572005492d87f702ba054406780bf0f060a5c44f84eb09fe0a0a012c783052e227c275811e802b005c378852f000648fc03a80f7001e00941d682d328a25c648ca83850612057c2f0815d0c6e1f7c01c80150c260cd200ac2b903a2003402c8335002a09bc8d085ad0b82170c08e8b9d0f49009607b800f002e000c91f86f1070a08442ab855b0206016c0c2829f0236491c390802502c60dc426e405b802e000c91f80f7001e000c002940d2fb2016c0f183e5278e230a108c00328be065c0c281e380060014a0688c72fb1061615c803d001a00dc00283572f4a0994088833b1e3d03de00b800301b603dc0c283ad05a651442f081d904222c820d4cb91147e2dd40ed8baa830b000c07b8017247e0cdc59040f78702000c3269437002e48fc0c0919506de0e140c280f724720d1401e41858c9a1bc42d29669249d03de46a8357042a03dc02dc0030c9a1bc4bec940d0b922354463822307ca171c71d819703c606140d4805a80eb005c001923f0681005e35b80b3000603cc38f83af0662155c93f855900ea005a198c6b728be02cc00183310d5e19f41c088ab068b0d5c55b85950f090cde55b8a15169a076c588429f918a)))) (q (q (ReplayFast.packedGroup 6 0x2b5400a86950072010c59d887910ee13ac96f838513a2013c50a83af0476017c0348aff0b022c8202fc03116b219444e88ab7058606e45a29443113206cca158bed00be0f2c82c85ad0606308c1f0404f83725b7c00d84eb27f22c42021c01b03721bf437d84eb012d00a601480430036051c01881b916b25b7c53680550d2a0b141ca8b212722178c3a740438052006c0a3803103722d645908055060e0e5457f838b00d22744bf38b44805300c40218a6d00522d62021c01b03720b1402185e50bc6025c275883e808706e400d94e310e249348cb82eb167500a602186b70de2006c2658a2108ee0e2c014804f25d606c403280738a4a5b1a032c9d10456006c0a3806528662852032c9d1003606e43e480730f2e13ac3c1824e809f010c1c586b70036132c0dc82330fd65cec432808f072a234c01e404380360d840dc8ab701e20b249f38b3a806300c400d880315a900c600d8517037200c444186f90e8a2bfc03492ff168900c6018801b0a2e508c93e8a1522d62d32018cab70036145c0dc803116422bfca22930080632adc018801b15aa010c5904031870a01a455b86a70036145c0dc942911061d141c0803108f229b43a286e7184a233a018c1b9150246244f24029837202241f7401b80ca2c84018808700520bf4597804f24d6491c00d949508fe1bcc088823301e20d14795871f00fd00c6043802905fa006c018829100fa1a141db80ac810f013ca708b2e809f013c032c0311675013e00d8b5503722c840438afe80632cbc02780db2dbe06e400d8b550d1a00a417e815507020e1411980311a720d5c2ca83951e3e023c438916f01a204445d1404f80ca013c01482fd00fa044434286f30b4e0edc795406580ca1504a734065803600a417e804f2e8a1a14032407d80362d540148ae103be2e8a032c2331481013e01482fd014a148435a858d117e2c845888cf31699006e59791e1165e013c00d804f165e05542e6401b8d5e006a027c0bb00520bf4027826b07662cbc07886af16420cdc588811108fe19340c0849b0186358471d807d0199013e56a8b21009e00a40888b2f08fe02ec357849705be1ab437982fd0b06219c05282c901e21aec03295d108d605049f483110f8e1ec41868201185a3862027ca6d03721a5405d86af165e00a417e80950d5a1bcc2c180a501e2044459d8a150a0a194458880df0f5e1fc49f881d90b4a0fe45a683ed09523cfc79084ab095a1c7402740df859206e48c1941927ea13bc4e889e915fd02ee590802905fa0edc3428111018200a417e83b701761a14ba2825f1d5e00a2060c11105fa047479587d3053d02ee01482fd0d0a2cbc1db828f01762e640888f2b248e173205dc28f164202b6282852b224900a65978b21156e00a45ac8b110c8e02b41698a0316aa0e0405d8395098d02ee0dc8a6d0c920e144e840ad8a3a2b54a18864708fe1bcc0dc80f310fe29b44e885670ef22d3482385ad039a1dd2043c459162100a623f81b90d6e26540528b3b14da1a54056823314060b041698ad5010e2bfc58880292f61021e0dc869524d601a40a08b45096a18744e880e9010d02b623f899514da1adc0528b3b037221945888a15015a2bfc0348b450c3a00e4b988ad4815b06e4277845909122d544c98ad4814b000c2908fbf2a35025e0dc861d0ee601a45d9408f83721bec3dd808980d2278a043c9e11429020e1d080f280f70334247406d82aa144a034c0b700d2462c9a7821d07c601b45e78493097a12fc06f835d081901b69a78069231608741f1806d1112180c2138bcf0926037c36a86310176114c1ef80e5011e149439180c080db01a40368603111101b61f18bcf012d01a68c581c7269e08741f1862b2726124c241841b00da494c22b80eb00d212fc3ac40418b8e4e6cb5187a32af255442c4401f802e48fa005c00b160e007c0078b20803f002c35787ab1416002c35787ab00aa2c6c00f802181861daa00fc0550eb21eac9a294ed003e02940c7400b8d5e4ff427b800b010e0104091807b0042021ca0d8041010607e447f8a6081071abc3d5802100b62b22010c08700421abc3d5808300f5010604386af0f56010403d80830041010604380410d5e1c943d5919500aa02b40448603099613ac0bd830b017a22244d398570db902b635787ab0e4a01ec041800b008218dc04481b7221e2c4442782791819022600581b70d5e1eac03d8083010e506c887807b0d5e1c943d5919500aa020c0448037200a44fa044c6af04e602b484780af047a48644334083a32a56041fc83f7005e020c8018089071904268cc837b0dbd021e0bc807b0016003c8ca8351010e06dc887400ba32a002c0078b4c8017010435787ab00aa1b74005813d006d002e084802128361abc36e86e100f61eac39291950de224a40d2827304ee05fc005849d1ade3becc368f4b004e586a005c5f71bfe425463381a3001648a4837824b139d05fe35787ab0e4a46540568039015d008635786e1008201ec3d5919500aa1bc46148829034a05fc01b8273004105fe36e813d8f820c9c195410980f61abc3d591952b020fe41fb9497005e1b94a6890030719010602a919500822ce2056c5f704e609dc8478def18ce002a020c6af232a0c7402a86af0082539cb9d4041815a01ec35787250c064ff427b87ab232a0154256800f16f6) (q (ReplayFast.packedGroup 6 0xa6a036c0ab00da0a644f9813f13e901b652c87ff0539000600084bd051d00dea0586dd006e003c191852314fa5df4704909904ea049a032c3cb0362016c021c441030500c605e80b7005a06c4030805900b600c4a06800f0dc661fc46a813908e6124c1e58441041e010c3044031870a01640308031017a02dc01680650dc646ec09c8035806a058a016c21d30ae230c01681950832114a032c4bd09860a3c8fe86de806311fc8c9814f0062219a030c38500b202f4319867d0d661abc3588061054a01948c984270b9e4f4c0a7815312e60edcb188269121a194a032c0590fba523c02c86af070a0a3c03082a50d621acc05b86cf00ca0de41da822f224d019653e80b7017a18cc11882690a4622fc0ff84c914d5018602c86af0d6619f41c2824500c20574246813b001a322c366803704b603f40588379076a094a030c0590d621abc359838500b602f412287dd051e00dc12d948f0986130436986cf01fa0de41da91a32116345c8719011224e417409680d90b7a301a02dc0b714d1016605b8a690c2a29bc2dd80b700ca02f402d93810aea0f2c0d881bd054a1774425874500b1016e30a881110ee016637d8182809318e44104043831a16bc0b5403d825a04a47234039809a05dc0c58d58805b08742ea40258d5e003c370402189fe20d45f4401f861621940df863b003e02bca25814122d6055410581450d46145c384888324660284aa4842303f1007e185801f041645ac03a401f861621940df801f00420e041654021861621940df826d0c36320c02480f70285007e18583ab00e9006625e8232802f006400b801a803361cc28f8466802f61cc16c801304ce255a00ac4cb09d614a2009c68d0775001e00381130026024400c4013800e004c00b86f50036005400f8061034208cc0b4800f04c200e44d88173023222c43cf828b059e0c9200ac113000f001c008c3eb0035001e0108007070219441d78071070a554400880130ebe005405f801f09ae012c00d8d2b20d2092c4e289cb139209b499f89b48043001c05f801f0026135c00a804b2189001e1c28007002a004c0928021218a004c00a846a8043006c44f8783052e001408b97a48027004c04880bf03261492009c0130042109c06d80392e1a5c8c0aa84f700da22740ab4021800e09041c28007002a006c30b8a0f141a2824099884b2d56001499f97a48027006c0098233003e008400a838505720ab40d44021802608cc00f80db27a20e1401e40138036004c213800f032601b41d680db2e1a5c8c0aa93d10e3a2de40cd805a8027005400c800700360e1400940198a4a02fa009c2ad14120904507838100f5001e003826b0225001e1c280070322006c00982a70042000c1358783052e185c00c8025004208cc003801b00260a9c00181692bde00e4016871d0b7100b64db826b303207c4a2e89c528be05b2012c1550036004c13582970c2e00840018783000e06441538019855a27244e284fb0266492a003c00706de004c010801b054e000c1358017070a219c00c4007800e496c00d8013054e0084001826b070a1e0c14b89c9138a185c05c86692a21001e003801300421c641c2801b054e09ac00b89c5138e00e40c080428033006c3c182971392271c5fd89c4800f004c00c8021000e000c1358155070a009200cc26b268a62442bb40138072004ca2f826b0042000c02c871d002657bc11986bb0e36021401c86f506c2006c000837302c2006403c8081030e05f40168d731c4e24c407080c905a2027c1738f708103384475b8f05199203e4b1684cd0116052a016c079030e05f46b9893101c20324168802703e200b203ccf0702fa3e22016c17d1f0e3dec2988305149d00667848f8b1cda433c04c893101c20324b1682d1004e027c3b781f1209e1efc83c82e70215004e01080590e3a004c1b980e2802700e4135801318ce25040b140138072008402c871d0036000400181190236020403c802d07e211cc00980191615016601c8089011e0a1c9238058811f022401c826b011e4d8c0fe408f819a01e408c408984d65174044815d0511022601c945e810b001400d407b8c2e5aac4258745026627248c48a64804300540104043939e076c4db40218086002c1d68021276a01ec5858b391562076c58d407b84d6005c0218021276a002c1d68109072a1bd400d807b010a2ab455a83ed070a118c4db4085810a2c7c30982b0810b1424360407b960e2aac3888b0e80b746b403d40218a4a010c005805b0e420eb400d826b002e003c1c08021022600da010c26b0036008415480c30ed6538404286e0804309ac4ee846b01120084555408988d609ac0448b0702224a1c946876a811311ac135802080b7005c02d870513b1016e135801b022600dc1538155070a006c18589cb047a5e9499f89c480870e1404480150036003c13581f7008600dc15387832f4a016c0ad83572a7e26da044c01504d6005c4ec837f007b006c0fb803d00860c2c01b86170d1a1e0c1548c0f08fe08f202fc14700bd021e28f87ee806319fc018407f8a9a057a026c1890099016e00f805a80fb000c0b7406f88861b5a034c67f0355019634682ec80230ebc008406180de02fa02fd19f06d217943b2404f8a221d3a021c0b3055d00c6341820880531bc4030401b80522b541c080290062006c0dc8b5914da) (ReplayFast.packedGroup 6 0x19c934875b101e1f6c3b688d1086e10ec27998952a92092cb1682f0804b050c2dd827b0466060c138833d002e1cfc00f875b048a18b4c4a82f68047011c0fc85ad00460c94358820b0b5e09ec9a791ef0041008e35287070dd207e431e85ad000a060c0a284790846008c218934f04f61a5c2d785bf04161ac437186dd051e1c24be184710b3614bc442888309ea050411383630d1630144078205049a0b04163878d070a45ac1be81e1057e034caa1829706324102011c7070046148c01f402383f2051421186a50e0e00140c180250046066429681ed010e081412080ed001200d4013807e804700840fc852f0c321aec352863d0b5a001413882510e1247bc0118887041608343f686b1115a0e1c1a186e307ce127406b85a9025e035476e85451dad00960fc863d0b5a117410581e707ce21f401240478e0e07e425684bd008e2584295803e808f0524bdd88850fe61a948c6814524c6108c0b2847080874d3c9dc85ad041606ec42e403f88d6061200ac52f09960a3c5fe8014807713fc2978007051e005201bca590d2a27fc05c8ac88067051c275883501e900a60df83eb004200a401986190a4a5b1c07d40359e8e491ca2f87d31f5a40a40b38df480670fac0a28029006600d428684f9040500d610384fb043100ce0508021006e00d4210802904661abc0a49357100e1fb40108619048207e40198651007d00de010802902924d5c405928f0542051c1024035849a00842108205073200d2014c0550052008430c802b049a014c1ca8011000600da01ac6ad0222010c01a4037814200240a286ad00861444210803580c6050c40288188057015400883b101f500a600880210c3203fa010c25900522c140158ac7010a297c162803515ee008402a8af5072a144401b8596804300ac563803515ee051c00d8af90096008201ac02900222c12015c029000e2c12014c01b04b200a401583a714720e0452f8aa90d2a512c8b5815515fa2bdc351851712ad00ae0028029005616e427b8259006a1a5452f403586ea0962015c0352fca220c3a2800504b257dc52f4029805200ac27b800d006b145c57b402b958e0964041810e80532b1c1d0808504b22b1c01480f314bd00a62858af8804f4884343400b8e321c84005402583f2096404d82408027004c37d401995b6286cb298a72801b00340ae95ba801b00ac00c8353004e0094b0d800d018e0554014855700060ee2014c01906a6009c012961b00560d22012c559000600641a980270056033c0638029001900660128353004e032c072855900321552012c02b06a6031c0068155004a59dc01a4025804a00ac48180c702aa02bc12d819f2531009601580c702aa00343798025006a11fc4e04035876e01f400d4025805602740158d5f2cde0144ae1804705be031c0aa8285001a0d4c01380030a960edc17e965b2cee07a40e18137038e070433e86b32ac24ef426f80a90636067c090825d05c65aec01d8035022a10d40838af50a3a00943a64051acde0d4c01383150056031c0aa800d0aae000c1db81e904661acc0b4833280570d4c01594cf29cd013e34a9398809b02f403b86570a4d010e288814708f21a7c164806302220e64a1387af0fe2129a01fc63d0fda20ec9d6403d828600f459e8b3109d600fc0a38020807f001c56b403d9662001c56b8b2300aa0e5401c814304860e2c438812a8073001c03a403789da610c563804f14bd00d6b57874302e205d4650402f8d6a1692006c02f001900ce050820b03f221b412c4031801e0a3a017c039009a35840ba8ed0801b00342be402d916e09ea014c1550771009601e810d1ff900364a68598800302f402c8061001a009400083cb08a600a497d828f2fbe1b72014c2bb05d21f02000c05b000216b4124818280030164006800105660ad4318802504b601841c28633064a1b8c36e828f00520bd41ae8545069e0ba409a806f13360a3414092db062e15f2014c00d00c2016400082b3056a18c43718325070a02f431984532ef200b2000c00d00c2016405e8633289a00a401780010dbe00fc2db93b308a65de444984250f8900a6012800d054a0e1402d85ad0ba64ecc20e8a35005100be02c8385001a5134801802504aa018405e86330dc61b7410f8093051e0d742aa9489112628741554025801a0954152805b0c66009480180ab0c2a00bc32d884b0e8a4bfc0c1402f8b5a16bc17f8a6a805318542ae82490cb6084c11c860b109100960068059001e1bc40308385016e02f415982b513c219444d78429004a000c01486e3092600b629383dd012600d2014c429263e114c1ee92d103d6149a012c6f10ca226bc4f0800f0c660094432935b00520d54368819700a10036016806100b202dc05e8633001a08c40f2864f04d2074c0ff802f0b490036016806100b2016c05b80bd0c6600340ff8031078e115a018c1b10796010a006c385017a06f44cc8657006601dc1eb860d046e01ac3bb8101249e123415580010ff2003403485cb044900b6030838500b202dc05e802d037a266432b807707ae1834118823700d626e4080924f091a041415581a7001e00041bc83b5001a0c0416d402d80c20e1402c805b016e02f43198245036207fc12b802d00620194053845708a659b40e4841d085210941d1924f090600dc00086e3069e085c147806d0762))) (q (ReplayFast.packedGroup 6 0x20dcc0940038016002430b86e70996005c00a8013003e2b3c00e8adb000a003c52c8acb08f2000c01e80750d3e02dc56882e110ee09fa001cacb08f201541ca8ac90006503491c84810b5a0ce4267882d0e422b4c017819d03b20c645688aa10aba1ab4452401d802e004c565801d001218ec00b8013003e185cc09401d802e5fec009c00700160024373883700262c5c211838513ae00145398695003a286cc2a822907062d2c250918a803b001c009800909960c5c58b838513ae00145398b2708f2108c373918910ee21c492684d90282512c55e987305e61a2c5a98b4b0c9e0102009c0050012001c2658317106e185c01086a50f8611e444288830fe61d140118a610002108c00e847113d60504a258a4d022212ac1f68a6b0c9e07ec00980410d25008e0048007106e1f0c44187452bed00861c28009000e132c18b8837160e271c53184230d2a4624010887912ae050433686a70c02047a00fc0090d2a028a00ac0150076002200ac015002e2b2200ac009002e00540038005267e296200bc009002e001400f80090c2e008c5858a6100aa1a541ca81472731008e0028361004609140574023800a000400f84cb0012185c3338027141e008c1cc80731561009e00280270003002c00089b4804f007c02a83950047051c0048617009d007e401801e804300843348665245e1362010d82512ae0564438401f8016002458b801f0c2e00845ae81c510f202dcbd097ae8043002c004801516822c5c00f8617000a000405b84bd2bee2d2c24088790aba5ebc5f885ad0b5e286c5a986b110fa338c371987f07e1007e1b08074802f13fc019400b80460014004801f002e002c01084ed028e009c28a805f0fae0e5402a8a66804f298406287d6803f0084004800b09da008c003805315962b249f585de802f0084004800b000a008c0038017036a00da00bc0090042002c2768be910e24934a00400b8046001c00b80210012185c0738acd0d2a2c2431e800b00962ca42358701020621e400f83c08017005c00280230de201540078003163200ac357940d2472009c0a883e506322cb400582cd046900ae00b8b0900462c640038acd0a3601541ca8021083e002400280e70c2e00f40099653117621e45068b2d0ca2117a013c023002e0084584841f0a3604c451240238012009c01180170042215c07389c900534624438916f2faa2c62013c021002e2cd401189d7001213b40028a7327fe21c49269301164d008e1c28023002e2cd4010800909da001453986950c2e1c04438924d15b6051c26a8b1680470e1400b80090c2e00140118a65159a0096a71887122de1e22011c00910ae008200fc20d083e002430b87e3130610f4202801f0aba157c2b08c8d07a608cc3ec86bb1025007e20f863d0c2e1b9cbc3899d011a0b7200bc01700420014008800d09ee478441b80090c2e004c43c88710fda45bc00f8343070e030c1f3802330e603bc8b48a1a8047185cbd495b51645007e58b97a9160d005e00280210012185c00b8b1b14c613bcafb88790fc6007c01893a727f62c1a00fc3130041005e00b800500420024235801f16822c2c28d8a67001257dc43c87ed10760f0c2d6838707ce0fb4b898b38803f4b3c01894e6802f0014383828f0d4a0024010846b259e299c4068b0a8013007c0df80a10012052428197bb110e20ec00b80210046541a00bc0a1003e06fc00481492f76221c28180268013005c0048145000a060c0fc801f037e0284a70820505960b14bc68844802f07e400f81bf0142008420f80170be2082a00bc009028a007c0df80a10d4a07e4010841f010e09040028183002e1ac4012826d04c608140aa88a918c900960048145003e06fc05086a503f2008420f80870482193c00b86b1000a060c01f863b070a00941029829058a221c44288450fda1ec40a08387254e0f9c12686070b55002600280a1003e06fc0c181ed040a0e1400f81bf014200fc0c1826d003e06fc05081ed040a11e4352863b0dd2005c0fc801d048200a412682d500120b0c8ce88850f621fcc01692770956076497881ba80530284359944b22d60b4c1d585e1029a082a013c1f91062028400f81bf002e008c02182a32f5d00961c282ca803f001c1f58145001e00143838029014200e405b82a304f615740c184790902081437681f90c7a108c2868023144a082c326802f23d6013415281f50cba08b442682410d16596c1264017802e1c1c00380290286001403a8183016e09ec15185bb003e0934b2c88692f5e07e200fc143002e1c1c0038029046601d405b827b0b760a8c00281830d222194120863f014200ac8dc8148802f050c00281830d2206fc34d863b0dd208cc05080270292009444388851076208c01a86c7002e007c1c28205058a480c105803f03da05140fc840107860904bcb8020807f13dc287800d028900d605081bf03f2146401140278142050c00281830d2206fc28197bb110a208c0118246804b489c0fc40238b5a001401181bf000e003c014934f04f616ec2d7814304161abc24097132d9e1b8c1f8957923d6102cc3f8293091659c422980b500d5008e0fc863d0b5a00140c1827104a21c1c352802302861a44ba985bb0b8617044438885110609ec3f187ed10761ea44119233269e008430c841f070e0d0cbce80d7004a1b2460184b12b66) (q (ReplayFast.packedGroup 4 0x361c28001801600240098011001a01d41228005292a000427b8082801b003c0068074801f005400780090c2e0de40028018801b002c00893d32cda104431980bd001e00540068427123616cc02e4015801e002c008801516ba01d4b3683cb002e286c31f8a2d272a2d2a00bc00b002201d4007801516ba0024bcb804916a5005600a8075001e0034008800b00124f4cb368231079610442d992150362110400b4015801e005400880130012185c3e783b900ae006200bc5a11695003603a8017001e20dc00980090c2e0e2c539800d16ba0114b9880490b5a286c6718b52801b005c0058011001a4f4c29f801c802f003c593801525b62af41db80c0802b0044007801300160a3c1198169001a20dc2a2854127a6005458b89d7002e21e4438879b1062465cb978a1b003e4fd455e401f964e007c8c992a729ca03bc5a988251935007e379814109b64f3c3bc8a72803b49ac240815301b9005e00780150012185ca7185fa802b002c008800f051e00342a293d309ee20dc00980091066020c00289b48023003c0098003166a000c0048617004a039a007c0090c2e004400180e729c621e4584807510764b7c00480030016001430b80b716565ebc2d7800f165a15b4b5582a50099004e0058003159a525427b801f0012185c0088acb15b6) (ReplayFast.packedGroup 0 0x6c0068001000e000c004800500162cd44e4802914c9002e00094e10015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38086 : (runProg 6 (evenMask 217) (s38086,get4 s38086 0) p38086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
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
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h40 h64 h74 h78 h79 h94 h96 h103 h106 h107 h110 h120 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38086 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R Z7443 u64 64),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),Z5229,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),(R Z6112 u74 74),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2742 117),(R Z7031 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3881,Z7586,(R u68 Z172 68)⟩,⟨Z1157,(R (R Z5386 u107 107) u120 120),Z1157,Z1157⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6578 u40 40),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2940 121),(R Z7143 u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4436 u32 32) u96 96) u107 107),(R Z7727 u110 110),(R u65 Z430 65)⟩,⟨Z1346,(R (R Z5595 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2406,(R Z6828 u64 64),Z2406,Z2406⟩,⟨(R Z3183 u30 30),Z7230,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u15 Z720 15),Z4628,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u94 (R u78 Z1532 78) 94),(R Z5738 u103 103),(R u94 (R u78 Z1532 78) 94),(R u94 (R u78 Z1532 78) 94)⟩,⟨Z2605,Z6930,Z2605,Z2605⟩,⟨Z3489,Z7332,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,Z7472,(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),Z5251,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),(R Z6210 u40 40),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2760 53),(R Z7051 u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4204 u32 32) u96 96),(R Z7639 u110 110),(R u65 Z218 65)⟩,⟨Z1180,(R (R Z5418 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2207,Z6714,Z2207,Z2207⟩,⟨(R u57 Z3003 57),(R (R (R Z7162 u40 40) u64 64) u74 74),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4454 u32 32) u96 96) u120 120),(R Z7791 u110 110),(R u4 Z551 4)⟩,⟨Z1377,(R (R (R (R Z5621 u32 32) u96 96) u107 107) u120 120),Z1377,Z1377⟩,⟨Z2430,Z6861,Z2430,Z2430⟩,⟨Z3257,Z7258,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z817 1),Z4704,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u15 Z1569 15),(R (R Z5812 u107 107) u120 120),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2659,(R Z6953 u40 40),Z2659,Z2659⟩,⟨Z3546,Z7367,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3805,Z7489,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),Z5290,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1950 u40 40),(R Z6346 u64 64),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u53 Z2817 53),(R (R Z7076 u40 40) u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z281,Z4290,(R Z7672 u64 64),Z281⟩,⟨Z1235,Z5488,Z1235,Z1235⟩,⟨(R u106 Z2282 106),(R (R Z6744 u74 74) u110 110),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3068,(R Z7184 u110 110),Z3068,Z3068⟩⟩,⟨⟨Z599,(R Z4478 u107 107),(R Z7826 u64 64),Z599⟩,⟨Z1418,(R (R Z5637 u32 32) u96 96),Z1418,Z1418⟩,⟨Z2486,(R Z6887 u74 74),Z2486,Z2486⟩,⟨Z3321,(R Z7277 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z892,Z5113,Z892,Z892⟩,⟨(R u65 Z1689 65),Z5866,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2683,Z6979,Z2683,Z2683⟩,⟨Z3587,Z7400,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3858,(R Z7546 u40 40),(R u4 Z154 4)⟩,⟨(R u94 Z1117 94),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u94 Z1117 94),(R u94 Z1117 94)⟩,⟨(R Z2001 u40 40),(R Z6448 u64 64),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z7109 u74 74),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4370 u32 32) u96 96),Z7703,(R u68 Z365 68)⟩,⟨Z1290,(R (R Z5555 u107 107) u120 120),Z1290,Z1290⟩,⟨(R Z2344 u110 110),Z6782,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3101 u122 122),(R Z7201 u64 64),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R Z4542 u103 103),(R (R Z7851 u64 64) u110 110),(R u94 (R u78 Z692 78) 94)⟩,⟨Z1447,(R (R Z5659 u103 103) u120 120),Z1447,Z1447⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6908,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3382,Z7296,Z3382,Z3382⟩⟩,⟨⟨Z941,Z5133,Z941,Z941⟩,⟨(R u106 Z1752 106),(R Z6028 u64 64),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2723 53),(R Z7010 u40 40),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3672,Z7426,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,Z7456,(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),(R Z6126 u74 74),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),(R Z7035 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3885,Z7603,(R u1 Z176 1)⟩,⟨Z1163,Z5398,Z1163,Z1163⟩,⟨(R u106 Z2164 106),(R Z6662 u40 40),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2944 121),(R Z7150 u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4440 u32 32) u96 96),(R Z7731 u64 64),(R Z464 u42 42)⟩,⟨Z1358,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1358,Z1358⟩,⟨(R u15 Z2410 15),(R Z6833 u40 40),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R Z3232 u64 64),Z7235,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z724 15),Z4644,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u94 (R u78 Z1536 78) 94),(R Z5744 u103 103),(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩,⟨(R Z2610 u122 122),Z6934,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3498,(R Z7339 u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3783,(R Z7476 u40 40),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R Z5260 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),(R Z6270 u40 40),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2784 117),(R Z7059 u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4228,Z7652,(R Z249 u14 14)⟩,⟨Z1192,(R (R Z5431 u32 32) u96 96),Z1192,Z1192⟩,⟨Z2214,(R Z6725 u40 40),Z2214,Z2214⟩,⟨(R u57 Z3013 57),(R (R Z7166 u64 64) u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4458 u32 32) u96 96),(R Z7797 u40 40),(R u4 Z560 4)⟩,⟨Z1386,(R (R Z5625 u32 32) u96 96),Z1386,Z1386⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6869 u40 40),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3261,Z7263,Z3261,Z3261⟩⟩,⟨⟨(R u65 Z849 65),Z4724,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u15 Z1573 15),Z5823,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2663,Z6959,Z2663,Z2663⟩,⟨Z3566,(R Z7382 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3826,(R Z7506 u40 40),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1079,(R Z5308 u120 120),Z1079,Z1079⟩,⟨Z1962,(R Z6377 u40 40),Z1962,Z1962⟩,⟨(R u53 Z2821 53),(R Z7080 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4318 u32 32) u96 96),(R Z7676 u40 40),(R Z328 u79 79)⟩,⟨(R u57 Z1248 57),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2293 u107 107),Z6752,(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨(R Z3075 u64 64),Z7188,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z618,(R Z4498 u120 120),(R Z7834 u40 40),Z618⟩,⟨Z1423,(R (R Z5641 u32 32) u96 96),Z1423,Z1423⟩,⟨Z2490,(R Z6893 u74 74),Z2490,Z2490⟩,⟨Z3339,(R Z7281 u40 40),Z3339,Z3339⟩⟩,⟨⟨Z903,(R (R Z5119 u32 32) u96 96),Z903,Z903⟩,⟨(R u65 Z1700 65),Z5962,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2700,Z6985,Z2700,Z2700⟩,⟨Z3594,(R Z7405 u40 40),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3862,(R (R Z7553 u40 40) u110 110),(R u68 Z160 68)⟩,⟨Z1125,(R (R Z5346 u32 32) u96 96),Z1125,Z1125⟩,⟨Z2071,(R Z6490 u64 64),Z2071,Z2071⟩,⟨(R u57 Z2917 57),(R Z7113 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4394,(R Z7711 u64 64),(R u68 Z372 68)⟩,⟨Z1304,(R Z5573 u120 120),Z1304,Z1304⟩,⟨Z2350,(R Z6787 u40 40),Z2350,Z2350⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7211 u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4552 u103 103),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1471 u30 30),(R (R Z5717 u103 103) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6913 u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3413,(R Z7303 u110 110),Z3413,Z3413⟩⟩,⟨⟨Z954,Z5184,Z954,Z954⟩,⟨Z1770,Z6046,Z1770,Z1770⟩,⟨(R u53 Z2728 53),(R Z7016 u40 40),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3682,(R Z7430 u110 110),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3749,(R Z7460 u64 64),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),(R (R Z5241 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),(R (R Z6148 u40 40) u74 74),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2752 117),(R Z7041 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4137 u32 32) u96 96),(R Z7620 u40 40),(R u1 Z186 1)⟩,⟨Z1167,(R Z5404 u120 120),Z1167,Z1167⟩,⟨(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),Z6677,(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122)⟩,⟨(R u57 Z2950 57),(R (R Z7154 u74 74) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4444 u32 32) u96 96),(R Z7782 u40 40),(R u15 Z512 15)⟩,⟨Z1367,(R (R (R (R Z5604 u32 32) u96 96) u103 103) u120 120),Z1367,Z1367⟩,⟨(R u15 Z2414 15),Z6837,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3237,Z7240,Z3237,Z3237⟩⟩,⟨⟨Z758,Z4672,Z758,Z758⟩,⟨(R u94 (R u78 Z1546 78) 94),(R (R Z5792 u107 107) u120 120),(R u94 (R u78 Z1546 78) 94),(R u94 (R u78 Z1546 78) 94)⟩,⟨Z2634,(R Z6940 u40 40),Z2634,Z2634⟩,⟨Z3527,(R Z7347 u40 40),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,Z7481,(R u65 Z34 65)⟩,⟨(R u117 Z1053 117),(R (R Z5264 u103 103) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,Z6302,Z1924,Z1924⟩,⟨(R u117 Z2788 117),(R (R Z7067 u64 64) u74 74),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z256 78),(R (R Z4261 u32 32) u96 96),(R Z7659 u64 64),(R u78 Z256 78)⟩,⟨(R Z1208 u32 32),(R (R Z5436 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2252,(R Z6733 u74 74),Z2252,Z2252⟩,⟨(R u121 Z3027 121),(R (R Z7171 u64 64) u74 74),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4462 u32 32) u96 96),(R Z7806 u40 40),(R u4 Z566 4)⟩,⟨Z1390,(R (R Z5629 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2455,Z6876,Z2455,Z2455⟩,⟨Z3296,(R Z7268 u110 110),Z3296,Z3296⟩⟩,⟨⟨Z864,Z5070,Z864,Z864⟩,⟨Z1597,Z5838,Z1597,Z1597⟩,⟨Z2668,(R Z6965 u40 40),Z2668,Z2668⟩,⟨Z3575,(R (R Z7387 u40 40) u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3830,Z7510,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1101 u30 30),Z5321,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1971 u110 110),(R Z6400 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2847 117),(R (R Z7089 u40 40) u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z334,(R Z4334 u107 107),Z7680,Z334⟩,⟨(R u121 Z1271 121),(R (R Z5515 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2316,(R Z6758 u40 40),Z2316,Z2316⟩,⟨Z3087,Z7193,Z3087,Z3087⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4520 u103 103) u107 107),(R (R Z7838 u40 40) u110 110),(R u78 Z633 78)⟩,⟨Z1435,(R (R Z5645 u32 32) u96 96),Z1435,Z1435⟩,⟨Z2500,(R Z6898 u74 74),Z2500,Z2500⟩,⟨Z3355,(R Z7286 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z913,(R (R (R Z5123 u32 32) u96 96) u120 120),Z913,Z913⟩,⟨(R Z1734 u42 42),Z5978,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2713 u120 120),Z6990,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3620,Z7412,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3873,Z7564,(R u68 Z164 68)⟩,⟨Z1132,(R (R Z5350 u32 32) u96 96),Z1132,Z1132⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6510 u40 40),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u57 Z2922 57),(R (R Z7117 u64 64) u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4422 u32 32) u96 96),(R Z7718 u40 40),(R u68 Z379 68)⟩,⟨(R Z1314 u30 30),Z5586,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z6792 u64 64),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7216,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4598 u107 107),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u94 Z1475 94),(R (R Z5724 u103 103) u107 107),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2576,Z6917,Z2576,Z2576⟩,⟨Z3420,Z7308,Z3420,Z3420⟩⟩,⟨⟨Z964,Z5201,Z964,Z964⟩,⟨(R (R Z1813 u103 103) u107 107),Z6094,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u53 Z2734 53),(R Z7022 u40 40),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3718,Z7435,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,Z7466,(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R (R Z5245 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),(R (R Z6166 u64 64) u74 74),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2756 53),(R (R Z7047 u40 40) u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4154 u107 107),(R Z7631 u64 64),(R u65 Z208 65)⟩,⟨Z1176,Z5409,Z1176,Z1176⟩,⟨Z2194,(R Z6705 u64 64),Z2194,Z2194⟩,⟨Z2999,(R (R Z7158 u40 40) u74 74),Z2999,Z2999⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R (R Z4449 u32 32) u96 96),(R (R Z7786 u40 40) u64 64),(R (R Z544 u79 79) u107 107)⟩,⟨Z1372,(R (R (R Z5617 u32 32) u96 96) u107 107),Z1372,Z1372⟩,⟨Z2418,Z6856,Z2418,Z2418⟩,⟨Z3245,(R Z7244 u110 110),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z799 78),Z4690,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u15 Z1565 15),(R (R Z5798 u107 107) u120 120),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2646,Z6944,Z2646,Z2646⟩,⟨Z3534,(R Z7352 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3799,(R (R Z7485 u64 64) u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5278 u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1946 u40 40),Z6322,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u53 Z2807 53),(R Z7071 u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4272 u103 103),(R Z7666 u64 64),(R u78 Z268 78)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5440 u32 32) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2268 u42 42),(R Z6740 u74 74),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3040 121),Z7177,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4466 u32 32) u96 96),(R (R Z7819 u40 40) u110 110),(R u68 Z589 68)⟩,⟨Z1394,(R (R Z5633 u32 32) u96 96),Z1394,Z1394⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6883 u64 64),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7272 u40 40),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z888,Z5094,Z888,Z888⟩,⟨(R (R Z1603 u79 79) u96 96),Z5855,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2673,Z6973,Z2673,Z2673⟩,⟨Z3582,(R Z7396 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3837,(R Z7535 u110 110),(R u4 Z147 4)⟩,⟨(R u94 Z1110 94),(R (R Z5327 u32 32) u96 96),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z1976 u110 110),(R Z6425 u40 40),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z2880 u40 40) u64 64),(R (R Z7101 u40 40) u74 74),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u4 Z345 4),Z4352,(R (R Z7684 u64 64) u110 110),(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),(R (R Z5519 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2321,Z6771,Z2321,Z2321⟩,⟨Z3097,Z7197,Z3097,Z3097⟩⟩,⟨⟨Z645,(R Z4534 u103 103),(R (R Z7842 u40 40) u64 64),Z645⟩,⟨(R Z1443 u96 96),(R (R (R Z5649 u32 32) u96 96) u120 120),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2504 u110 110),Z6902,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3373,Z7290,Z3373,Z3373⟩⟩,⟨⟨Z917,(R Z5127 u103 103),Z917,Z917⟩,⟨Z1744,(R Z6006 u40 40),Z1744,Z1744⟩,⟨(R Z2717 u120 120),Z7004,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3639,(R Z7417 u40 40),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3877,Z7575,(R u68 Z168 68)⟩,⟨Z1146,(R Z5368 u103 103),Z1146,Z1146⟩,⟨(R u57 Z2095 57),(R Z6529 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2929 57),(R (R Z7124 u74 74) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4426 u32 32) u96 96) u103 103),(R (R Z7722 u40 40) u64 64),(R u1 Z392 1)⟩,⟨(R u94 Z1325 94),(R (R Z5591 u32 32) u96 96),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2402,Z6804,Z2402,Z2402⟩,⟨(R Z3179 u64 64),Z7224,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4618 u107 107),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1485,(R Z5731 u103 103),Z1485,Z1485⟩,⟨Z2585,(R Z6926 u40 40),Z2585,Z2585⟩,⟨Z3470,(R Z7319 u64 64),Z3470,Z3470⟩⟩,⟨⟨Z969,Z5207,Z969,Z969⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z6100 u64 64),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u117 Z2738 117),(R (R Z7026 u40 40) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3726,Z7439,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3735,Z7453,(R u1 Z9 1)⟩,⟨(R u4 Z980 4),(R Z5231 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),(R Z6114 u74 74),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2744 117),(R Z7032 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3882,(R Z7587 u64 64),(R u68 Z173 68)⟩,⟨Z1158,(R Z5389 u107 107),Z1158,Z1158⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6600 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2941 121),(R (R Z7144 u64 64) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4437 u32 32) u96 96),(R Z7728 u110 110),(R u65 Z431 65)⟩,⟨Z1347,(R (R Z5596 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2407,Z6830,Z2407,Z2407⟩,⟨(R u94 Z3199 94),(R Z7232 u40 40),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u15 Z721 15),Z4630,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u94 Z1533 94),(R (R Z5739 u103 103) u120 120),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2607 u122 122),(R Z6931 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3491,Z7334,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3778,(R Z7473 u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),Z5253,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1885 53),Z6226,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2761 53),(R (R Z7052 u64 64) u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4212 u103 103),Z7640,(R u65 Z219 65)⟩,⟨Z1181,(R Z5420 u103 103),Z1181,Z1181⟩,⟨Z2209,Z6716,Z2209,Z2209⟩,⟨(R u57 Z3010 57),(R (R Z7163 u74 74) u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4455 u32 32) u96 96) u120 120),(R (R Z7793 u64 64) u110 110),(R u4 Z554 4)⟩,⟨Z1378,(R (R (R Z5622 u32 32) u96 96) u107 107),Z1378,Z1378⟩,⟨(R (R Z2448 u103 103) u107 107),Z6864,(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨Z3258,(R Z7259 u40 40),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z840 65),(R Z4714 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u15 Z1570 15),(R (R Z5813 u107 107) u120 120),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2660,Z6956,Z2660,Z2660⟩,⟨Z3548,Z7368,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z88,Z3806,Z7501,Z88⟩,⟨Z1070,Z5293,Z1070,Z1070⟩,⟨Z1951,(R Z6348 u64 64),Z1951,Z1951⟩,⟨(R u53 Z2818 53),(R Z7077 u74 74),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z301 15),Z4291,(R Z7673 u40 40),(R u15 Z301 15)⟩,⟨(R u57 Z1239 57),Z5494,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2284 106),(R Z6746 u74 74),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3072,Z7185,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z612 15),Z4482,(R Z7831 u64 64),(R u15 Z612 15)⟩,⟨(R Z1419 u32 32),(R (R Z5638 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2487,(R Z6889 u74 74),Z2487,Z2487⟩,⟨Z3323,(R Z7278 u40 40),Z3323,Z3323⟩⟩,⟨⟨Z895,(R (R Z5115 u32 32) u96 96),Z895,Z895⟩,⟨(R u65 Z1692 65),(R Z5869 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2684,Z6980,Z2684,Z2684⟩,⟨Z3589,Z7402,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3859,Z7547,(R u4 Z156 4)⟩,⟨(R u94 Z1119 94),(R (R (R Z5343 u32 32) u96 96) u107 107),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2002 u40 40),Z6450,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z7110 u74 74),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4371 u32 32) u96 96),(R Z7704 u64 64),(R u68 Z366 68)⟩,⟨Z1291,(R Z5562 u120 120),Z1291,Z1291⟩,⟨(R Z2345 u110 110),Z6784,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3102 u122 122),Z7203,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R Z4544 u103 103),(R Z7852 u64 64),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1464,Z5685,Z1464,Z1464⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6909,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3384,Z7298,Z3384,Z3384⟩⟩,⟨⟨Z945,(R Z5134 u120 120),Z945,Z945⟩,⟨(R u106 Z1755 106),(R Z6030 u74 74),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2724 53),Z7013,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3675,Z7427,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R Z7457 u110 110),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R (R (R Z5238 u32 32) u96 96) u107 107),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),(R Z6142 u74 74),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2749 117),(R Z7036 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3886,(R Z7604 u64 64),(R u1 Z180 1)⟩,⟨Z1164,Z5401,Z1164,Z1164⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6666 u40 40),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R (R u121 Z2945 121) u122 122),(R (R Z7151 u64 64) u74 74),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z4441 u32 32) u96 96),(R Z7732 u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨Z1363,(R (R (R Z5601 u32 32) u96 96) u103 103),Z1363,Z1363⟩,⟨(R u15 Z2411 15),Z6834,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3233 u64 64),Z7236,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z725 15),Z4650,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u94 (R u78 Z1543 78) 94),(R (R Z5748 u103 103) u120 120),(R u94 (R u78 Z1543 78) 94),(R u94 (R u78 Z1543 78) 94)⟩,⟨(R Z2611 u122 122),Z6935,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3500,Z7340,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R Z7477 u40 40),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R Z5261 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1914 117),Z6286,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2785 117),(R (R Z7062 u40 40) u74 74),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4236,Z7653,(R Z250 u14 14)⟩,⟨Z1198,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1198,Z1198⟩,⟨Z2215,Z6728,Z2215,Z2215⟩,⟨(R u57 Z3014 57),(R (R Z7168 u74 74) u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4459 u32 32) u96 96),(R Z7802 u64 64),(R u4 Z561 4)⟩,⟨Z1387,(R (R Z5626 u32 32) u96 96),Z1387,Z1387⟩,⟨(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R Z6870 u40 40) u110 110),(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R (R Z2452 u79 79) u103 103) u107 107)⟩,⟨Z3263,(R Z7264 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z851 65),Z4732,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1590,(R Z5828 u120 120),Z1590,Z1590⟩,⟨Z2665,Z6960,Z2665,Z2665⟩,⟨Z3568,(R (R Z7384 u40 40) u110 110),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3827,Z7507,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,Z5312,Z1088,Z1088⟩,⟨Z1963,(R Z6378 u40 40),Z1963,Z1963⟩,⟨(R u53 Z2822 53),(R (R Z7081 u64 64) u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4320 u32 32) u96 96),(R (R Z7677 u40 40) u64 64),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1265 121),(R (R (R Z5512 u32 32) u96 96) u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2295,Z6753,Z2295,Z2295⟩,⟨Z3076,Z7189,Z3076,Z3076⟩⟩,⟨⟨(R Z624 u14 14),Z4502,(R Z7835 u40 40),(R Z624 u14 14)⟩,⟨Z1424,(R (R Z5642 u32 32) u96 96),Z1424,Z1424⟩,⟨Z2497,(R Z6894 u74 74),Z2497,Z2497⟩,⟨Z3341,(R (R Z7282 u40 40) u64 64),Z3341,Z3341⟩⟩,⟨⟨Z905,(R (R Z5120 u32 32) u96 96),Z905,Z905⟩,⟨Z1712,Z5966,Z1712,Z1712⟩,⟨Z2701,(R Z6986 u40 40),Z2701,Z2701⟩,⟨Z3595,Z7408,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3863,(R Z7555 u40 40),(R u68 Z161 68)⟩,⟨Z1129,(R (R Z5347 u32 32) u96 96),Z1129,Z1129⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6492 u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u57 Z2918 57),(R (R Z7114 u74 74) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4406 u120 120),(R Z7712 u40 40),(R u68 Z373 68)⟩,⟨(R Z1310 u30 30),Z5574,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2351,Z6788,Z2351,Z2351⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7213,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4590 u107 107),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1472 u30 30),(R (R Z5718 u103 103) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6914,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3415,Z7304,Z3415,Z3415⟩⟩,⟨⟨Z956,(R (R Z5195 u32 32) u96 96),Z956,Z956⟩,⟨Z1773,Z6074,Z1773,Z1773⟩,⟨(R u53 Z2729 53),Z7019,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3683,Z7431,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,Z7461,(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R (R Z5242 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),(R Z6157 u74 74),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,(R Z7042 u74 74),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4138 u32 32) u96 96),(R (R Z7622 u40 40) u64 64),(R u65 Z202 65)⟩,⟨Z1169,Z5405,Z1169,Z1169⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R Z6688 u64 64),(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122)⟩,⟨(R u57 Z2951 57),(R Z7155 u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z517,(R (R Z4445 u32 32) u96 96),(R (R Z7783 u40 40) u110 110),Z517⟩,⟨Z1368,(R (R (R Z5605 u32 32) u96 96) u103 103),Z1368,Z1368⟩,⟨Z2415,(R Z6838 u64 64),Z2415,Z2415⟩,⟨Z3242,Z7241,Z3242,Z3242⟩⟩,⟨⟨(R u15 Z765 15),(R Z4678 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u94 Z1548 94) u96 96),(R Z5794 u107 107),(R (R u94 Z1548 94) u96 96),(R (R u94 Z1548 94) u96 96)⟩,⟨Z2635,Z6941,Z2635,Z2635⟩,⟨Z3528,(R Z7349 u110 110),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z35,Z3791,(R Z7482 u64 64),Z35⟩,⟨(R u117 Z1056 117),(R Z5266 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1931,Z6306,Z1931,Z1931⟩,⟨(R u117 Z2789 117),(R Z7068 u74 74),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4262 u32 32) u96 96),Z7660,(R u78 Z262 78)⟩,⟨Z1209,(R (R Z5437 u32 32) u96 96),Z1209,Z1209⟩,⟨(R Z2264 u42 42),(R Z6734 u74 74),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3029 121),(R (R Z7172 u64 64) u74 74),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4463 u32 32) u96 96),(R (R Z7807 u40 40) u64 64),(R u68 Z577 68)⟩,⟨Z1391,(R (R Z5630 u32 32) u96 96),Z1391,Z1391⟩,⟨Z2458,(R Z6877 u64 64),Z2458,Z2458⟩,⟨Z3302,Z7269,Z3302,Z3302⟩⟩,⟨⟨Z882,Z5071,Z882,Z882⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5839 u120 120),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2669,Z6968,Z2669,Z2669⟩,⟨Z3577,Z7389,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3832,(R Z7511 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1102 u30 30),Z5322,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1972 u110 110),Z6402,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7093 u74 74),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u4 Z335 4),Z4338,(R Z7681 u64 64),(R u4 Z335 4)⟩,⟨(R u121 Z1274 121),(R (R Z5516 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2318,Z6761,Z2318,Z2318⟩,⟨Z3088,Z7194,Z3088,Z3088⟩⟩,⟨⟨(R u78 Z634 78),(R Z4522 u103 103),(R (R (R Z7839 u40 40) u64 64) u110 110),(R u78 Z634 78)⟩,⟨Z1436,(R (R Z5646 u32 32) u96 96),Z1436,Z1436⟩,⟨(R Z2501 u110 110),(R Z6899 u74 74),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3357,(R Z7287 u110 110),Z3357,Z3357⟩⟩,⟨⟨Z914,(R (R Z5124 u32 32) u96 96),Z914,Z914⟩,⟨(R Z1736 u42 42),Z5982,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2714 u120 120),(R Z6991 u64 64),(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3633,Z7414,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3874,(R Z7565 u64 64),(R u68 Z165 68)⟩,⟨Z1134,(R (R Z5351 u32 32) u96 96),Z1134,Z1134⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6512 u40 40),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u57 Z2926 57),(R Z7120 u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z384,(R (R Z4423 u32 32) u96 96),(R (R Z7719 u40 40) u110 110),Z384⟩,⟨(R u94 Z1315 94),(R (R (R Z5587 u32 32) u96 96) u103 103),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R (R Z2371 u14 14) u42 42),Z6794,(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7219,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4602 u107 107),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u94 Z1476 94),(R Z5725 u103 103),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2581,Z6920,Z2581,Z2581⟩,⟨Z3422,Z7313,Z3422,Z3422⟩⟩,⟨⟨Z966,Z5202,Z966,Z966⟩,⟨(R Z1814 u103 103),(R Z6097 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2735 53),(R (R Z7023 u40 40) u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3719,Z7436,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R Z7467 u64 64),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R (R Z5246 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),(R (R Z6168 u64 64) u74 74),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2757 53),(R Z7048 u74 74),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4166,(R Z7632 u64 64),(R u65 Z212 65)⟩,⟨Z1177,Z5410,Z1177,Z1177⟩,⟨Z2196,(R Z6708 u64 64),Z2196,Z2196⟩,⟨(R u57 Z3000 57),(R (R (R Z7159 u40 40) u74 74) u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R (R Z4450 u32 32) u96 96),Z7788,(R (R Z545 u79 79) u107 107)⟩,⟨Z1373,(R (R (R Z5618 u32 32) u96 96) u107 107),Z1373,Z1373⟩,⟨(R u15 Z2419 15),(R Z6857 u40 40),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3246,Z7245,Z3246,Z3246⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4692,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1566,(R Z5800 u107 107),Z1566,Z1566⟩,⟨Z2647,(R Z6945 u64 64),Z2647,Z2647⟩,⟨Z3540,(R Z7364 u40 40),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3800,Z7486,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5283 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1947 u40 40),(R Z6326 u40 40),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u53 Z2808 53),(R Z7073 u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4278 u107 107),(R Z7667 u40 40),(R u78 Z269 78)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5441 u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u106 Z2279 106),(R Z6741 u74 74),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3052,Z7179,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4467 u32 32) u96 96),(R Z7820 u40 40),(R u68 Z590 68)⟩,⟨Z1398,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1398,Z1398⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z6884 u74 74),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨(R (R Z3315 u96 96) u120 120),Z7273,(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨Z889,(R (R Z5102 u32 32) u96 96),Z889,Z889⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5858 u120 120),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2677,(R Z6976 u40 40),Z2677,Z2677⟩,⟨Z3583,(R Z7397 u64 64),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3839,Z7537,(R u4 Z151 4)⟩,⟨(R u94 Z1113 94),Z5334,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1995,(R Z6426 u40 40),Z1995,Z1995⟩,⟨(R Z2881 u64 64),(R Z7105 u74 74),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4354 u120 120),(R Z7686 u64 64),(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),(R (R Z5520 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,(R Z6773 u40 40),Z2334,Z2334⟩,⟨Z3098,(R Z7198 u110 110),Z3098,Z3098⟩⟩,⟨⟨(R Z651 u79 79),(R Z4536 u103 103),(R Z7847 u64 64),(R Z651 u79 79)⟩,⟨Z1444,(R (R Z5650 u32 32) u96 96),Z1444,Z1444⟩,⟨(R Z2506 u110 110),Z6903,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3375,(R Z7291 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z935,(R Z5129 u107 107),Z935,Z935⟩,⟨(R u106 Z1746 106),Z6021,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2718 u120 120),(R Z7005 u110 110),(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3641,Z7421,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3878,Z7576,(R u68 Z169 68)⟩,⟨Z1151,(R Z5370 u103 103),Z1151,Z1151⟩,⟨(R u57 Z2097 57),(R Z6530 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2936 121),(R Z7126 u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4428 u32 32) u96 96) u103 103),Z7724,(R u65 Z424 65)⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R Z5592 u32 32) u96 96),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2403,Z6816,Z2403,Z2403⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7226 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4620 u107 107),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1487,(R (R Z5734 u103 103) u120 120),Z1487,Z1487⟩,⟨Z2598,Z6927,Z2598,Z2598⟩,⟨Z3471,Z7320,Z3471,Z3471⟩⟩,⟨⟨Z970,(R (R Z5209 u32 32) u96 96),Z970,Z970⟩,⟨Z1818,(R Z6102 u74 74),Z1818,Z1818⟩,⟨(R u117 Z2739 117),Z7028,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3729,(R Z7440 u110 110),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3737,Z7454,(R u1 Z10 1)⟩,⟨(R u4 Z982 4),Z5233,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),(R Z6118 u74 74),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2745 117),(R (R Z7033 u64 64) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3883,(R Z7599 u40 40),(R u68 Z174 68)⟩,⟨Z1160,Z5390,Z1160,Z1160⟩,⟨(R u121 Z2126 121),(R Z6630 u40 40),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2942 121),(R (R Z7146 u40 40) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4438 u32 32) u96 96),(R (R Z7729 u64 64) u110 110),(R Z436 u74 74)⟩,⟨Z1349,(R (R Z5597 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u15 Z2408 15),Z6831,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R (R Z3205 u110 110) u122 122),Z7233,(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4634 u120 120),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u94 (R u78 Z1534 78) 94),(R Z5740 u103 103),(R u94 (R u78 Z1534 78) 94),(R u94 (R u78 Z1534 78) 94)⟩,⟨(R Z2608 u122 122),Z6932,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3493,(R Z7337 u40 40),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,(R Z7474 u40 40),(R u65 Z28 65)⟩,⟨Z1018,Z5256,Z1018,Z1018⟩,⟨(R u117 Z1903 117),(R Z6230 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2762 53),(R Z7053 u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z225,(R Z4220 u107 107),Z7641,Z225⟩,⟨Z1182,Z5424,Z1182,Z1182⟩,⟨Z2210,Z6719,Z2210,Z2210⟩,⟨(R u57 Z3011 57),(R Z7164 u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4456 u32 32) u96 96) u120 120),(R Z7795 u64 64),(R u4 Z555 4)⟩,⟨Z1381,(R (R (R Z5623 u32 32) u96 96) u107 107),Z1381,Z1381⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),Z6867,(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,⟨Z3259,(R Z7261 u110 110),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z843 65),(R Z4716 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1571,(R Z5819 u120 120),Z1571,Z1571⟩,⟨Z2661,Z6957,Z2661,Z2661⟩,⟨Z3550,(R Z7369 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3808,Z7503,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,Z5296,Z1076,Z1076⟩,⟨Z1954,Z6350,Z1954,Z1954⟩,⟨(R u53 Z2819 53),(R (R Z7078 u74 74) u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z304,(R Z4298 u120 120),(R (R Z7674 u40 40) u110 110),Z304⟩,⟨(R u57 Z1242 57),Z5497,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2285,(R (R Z6747 u64 64) u74 74),Z2285,Z2285⟩,⟨(R Z3073 u64 64),Z7186,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z614 15),Z4486,(R Z7832 u64 64),(R u15 Z614 15)⟩,⟨(R Z1420 u32 32),(R (R (R Z5639 u32 32) u96 96) u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2488,(R Z6890 u74 74),Z2488,Z2488⟩,⟨Z3331,(R (R Z7279 u40 40) u110 110),Z3331,Z3331⟩⟩,⟨⟨Z897,(R (R (R Z5116 u32 32) u96 96) u103 103),Z897,Z897⟩,⟨(R u65 Z1694 65),Z5954,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2690,(R Z6981 u64 64),Z2690,Z2690⟩,⟨Z3591,Z7403,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3860,(R Z7551 u64 64),(R u4 Z157 4)⟩,⟨(R u94 Z1120 94),(R (R Z5344 u32 32) u96 96),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2003,(R Z6470 u40 40),Z2003,Z2003⟩,⟨(R u57 Z2914 57),(R Z7111 u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4372 u32 32) u96 96),(R Z7706 u40 40),(R u68 Z367 68)⟩,⟨Z1296,Z5564,Z1296,Z1296⟩,⟨(R Z2346 u110 110),Z6785,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3104 u122 122),Z7207,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4548 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1469 u30 30),(R Z5689 u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6910,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3385,(R Z7301 u40 40),Z3385,Z3385⟩⟩,⟨⟨Z950,(R (R Z5161 u107 107) u120 120),Z950,Z950⟩,⟨Z1761,Z6041,Z1761,Z1761⟩,⟨(R u53 Z2725 53),Z7014,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3677,(R Z7428 u40 40),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3743,Z7458,(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R (R Z5239 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),(R (R Z6145 u40 40) u74 74),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),(R Z7037 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3914,(R Z7606 u40 40),(R u1 Z181 1)⟩,⟨Z1165,Z5402,Z1165,Z1165⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R (R Z6669 u40 40) u64 64),(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122)⟩,⟨(R u57 Z2947 57),(R (R Z7152 u40 40) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4442 u32 32) u96 96),(R Z7770 u40 40),(R (R Z466 u14 14) u42 42)⟩,⟨Z1364,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1364,Z1364⟩,⟨Z2412,(R Z6835 u110 110),Z2412,Z2412⟩,⟨(R Z3234 u64 64),(R Z7237 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z729 15),Z4656,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u94 Z1544 94),(R Z5789 u107 107),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2613,Z6937,Z2613,Z2613⟩,⟨Z3501,(R Z7342 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,(R (R Z7478 u40 40) u64 64),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R Z5262 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1917 117),(R Z6290 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2786 117),(R Z7065 u74 74),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z251,(R Z4240 u120 120),(R Z7654 u40 40),Z251⟩,⟨(R Z1203 u32 32),(R (R (R Z5434 u32 32) u96 96) u107 107),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2242,(R Z6730 u64 64),Z2242,Z2242⟩,⟨(R u57 Z3015 57),(R (R (R Z7169 u64 64) u74 74) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4460 u32 32) u96 96),(R (R Z7804 u40 40) u110 110),(R u4 Z563 4)⟩,⟨Z1388,(R (R Z5627 u32 32) u96 96),Z1388,Z1388⟩,⟨(R (R (R Z2453 u79 79) u103 103) u107 107),(R Z6872 u40 40),(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R (R Z2453 u79 79) u103 103) u107 107)⟩,⟨Z3291,Z7265,Z3291,Z3291⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5060 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1592,(R Z5833 u120 120),Z1592,Z1592⟩,⟨Z2666,Z6962,Z2666,Z2666⟩,⟨Z3570,(R Z7385 u40 40),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3828,(R Z7508 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1097 u30 30),(R (R Z5314 u32 32) u96 96),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1966,Z6394,Z1966,Z1966⟩,⟨(R u117 Z2843 117),(R Z7083 u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4322,(R Z7678 u110 110),(R (R Z332 u79 79) u103 103)⟩,⟨(R u121 Z1268 121),(R (R Z5513 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2299,Z6755,Z2299,Z2299⟩,⟨Z3084,Z7190,Z3084,Z3084⟩⟩,⟨⟨(R u78 Z631 78),Z4506,(R (R Z7836 u40 40) u64 64),(R u78 Z631 78)⟩,⟨Z1429,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1429,Z1429⟩,⟨Z2498,(R (R Z6895 u40 40) u74 74),Z2498,Z2498⟩,⟨Z3352,Z7284,Z3352,Z3352⟩⟩,⟨⟨Z908,(R (R Z5121 u32 32) u96 96),Z908,Z908⟩,⟨Z1715,Z5970,Z1715,Z1715⟩,⟨Z2706,(R Z6988 u110 110),Z2706,Z2706⟩,⟨Z3596,Z7409,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3866,(R (R Z7556 u40 40) u64 64),(R u68 Z162 68)⟩,⟨Z1130,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1130,Z1130⟩,⟨(R Z2078 u103 103),Z6497,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2920 57),(R Z7115 u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4416,Z7713,(R u68 Z377 68)⟩,⟨(R Z1311 u30 30),(R Z5582 u120 120),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2356,Z6790,Z2356,Z2356⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7214 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4594 u107 107),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1473,(R (R (R Z5721 u103 103) u107 107) u120 120),Z1473,Z1473⟩,⟨Z2560,Z6915,Z2560,Z2560⟩,⟨Z3417,Z7305,Z3417,Z3417⟩⟩,⟨⟨Z958,(R Z5197 u103 103),Z958,Z958⟩,⟨Z1782,(R Z6077 u40 40),Z1782,Z1782⟩,⟨(R u53 Z2731 53),Z7020,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3684,Z7432,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R Z7462 u40 40),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),(R Z6162 u74 74),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),(R Z7044 u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4139 u32 32) u96 96),(R Z7626 u64 64),(R u65 Z206 65)⟩,⟨Z1172,Z5406,Z1172,Z1172⟩,⟨Z2191,(R Z6689 u110 110),Z2191,Z2191⟩,⟨(R u57 Z2953 57),(R Z7156 u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4446 u32 32) u96 96),(R Z7784 u40 40),(R Z540 u79 79)⟩,⟨Z1369,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1369,Z1369⟩,⟨(R u15 Z2416 15),Z6854,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3243,(R Z7242 u40 40),Z3243,Z3243⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4682,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1553,(R Z5795 u107 107),Z1553,Z1553⟩,⟨Z2639,(R Z6942 u110 110),Z2639,Z2639⟩,⟨Z3530,Z7350,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3792,(R Z7483 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5267 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1942,Z6314,Z1942,Z1942⟩,⟨(R Z2805 u120 120),(R Z7069 u74 74),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4264 u32 32) u96 96),(R Z7661 u40 40),(R u78 Z263 78)⟩,⟨Z1211,(R (R Z5438 u32 32) u96 96),Z1211,Z1211⟩,⟨(R Z2266 u42 42),(R Z6736 u74 74),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3036 121),Z7173,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4464 u32 32) u96 96),(R Z7816 u64 64),(R u68 Z580 68)⟩,⟨Z1392,(R (R Z5631 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2461,(R (R Z6880 u64 64) u110 110),Z2461,Z2461⟩,⟨(R Z3311 u120 120),Z7270,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z885,(R (R Z5075 u32 32) u96 96),Z885,Z885⟩,⟨(R Z1601 u96 96),(R Z5848 u120 120),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2671,(R Z6970 u64 64),Z2671,Z2671⟩,⟨Z3579,(R (R Z7394 u64 64) u110 110),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3833,(R Z7516 u40 40),(R u4 Z145 4)⟩,⟨(R u94 Z1104 94),Z5325,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R Z1974 u110 110),Z6406,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2866,(R (R Z7094 u64 64) u74 74),Z2866,Z2866⟩⟩,⟨⟨(R u4 Z339 4),Z4342,(R Z7682 u110 110),(R u4 Z339 4)⟩,⟨(R u121 Z1276 121),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2319,Z6762,Z2319,Z2319⟩,⟨Z3095,Z7195,Z3095,Z3095⟩⟩,⟨⟨(R u78 Z635 78),(R Z4526 u103 103),(R Z7840 u40 40),(R u78 Z635 78)⟩,⟨(R Z1441 u96 96),(R (R (R Z5647 u32 32) u96 96) u120 120),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2502 u110 110),(R (R Z6900 u64 64) u74 74),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3359,(R Z7288 u110 110),Z3359,Z3359⟩⟩,⟨⟨Z915,(R (R Z5125 u32 32) u96 96),Z915,Z915⟩,⟨(R Z1737 u42 42),Z5986,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2715 u120 120),Z7002,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3635,Z7415,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3875,(R Z7566 u64 64),(R u68 Z166 68)⟩,⟨Z1135,(R Z5359 u120 120),Z1135,Z1135⟩,⟨(R Z2082 u120 120),Z6526,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2927 57),(R (R Z7122 u40 40) u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z387,(R (R Z4424 u32 32) u96 96),(R Z7720 u40 40),Z387⟩,⟨Z1316,(R (R (R Z5589 u32 32) u96 96) u107 107),Z1316,Z1316⟩,⟨(R (R Z2374 u14 14) u42 42),Z6798,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7220,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4610 u107 107),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u94 Z1479 94),(R (R Z5728 u103 103) u120 120),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2582,Z6921,Z2582,Z2582⟩,⟨Z3441,Z7317,Z3441,Z3441⟩⟩,⟨⟨Z967,Z5203,Z967,Z967⟩,⟨(R Z1815 u107 107),(R Z6098 u64 64),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u53 Z2736 53),(R Z7024 u40 40),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3721,Z7437,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R Z7468 u40 40),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R Z5247 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,Z6174,Z1871,Z1871⟩,⟨(R u53 Z2758 53),(R (R Z7049 u74 74) u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4174 u120 120),Z7634,(R u65 Z213 65)⟩,⟨Z1178,(R Z5412 u120 120),Z1178,Z1178⟩,⟨Z2198,(R Z6710 u64 64),Z2198,Z2198⟩,⟨(R u57 Z3001 57),(R (R Z7160 u40 40) u74 74),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z546,(R (R Z4452 u32 32) u96 96),Z7789,Z546⟩,⟨Z1374,(R (R (R Z5619 u32 32) u96 96) u107 107),Z1374,Z1374⟩,⟨(R u15 Z2420 15),(R Z6859 u110 110),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3247,Z7246,Z3247,Z3247⟩⟩,⟨⟨Z811,(R Z4694 u120 120),Z811,Z811⟩,⟨(R u15 Z1567 15),(R Z5801 u107 107),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2649,Z6947,Z2649,Z2649⟩,⟨Z3542,Z7365,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3801,(R Z7487 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),Z5285,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1948 u40 40),Z6341,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u53 Z2809 53),(R Z7074 u74 74),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z274 78),Z4282,Z7668,(R u78 Z274 78)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5442 u32 32) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u106 Z2280 106),(R (R Z6742 u40 40) u74 74),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3061,Z7181,Z3061,Z3061⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4468 u32 32) u96 96),(R Z7821 u40 40),(R u68 Z592 68)⟩,⟨Z1410,(R (R Z5635 u32 32) u96 96),Z1410,Z1410⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6885 u74 74),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7274 u110 110),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z890,Z5103,Z890,Z890⟩,⟨Z1659,Z5860,Z1659,Z1659⟩,⟨Z2678,Z6977,Z2678,Z2678⟩,⟨Z3585,Z7398,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3841,(R Z7538 u64 64),(R u4 Z152 4)⟩,⟨Z1114,Z5338,Z1114,Z1114⟩,⟨(R Z1998 u40 40),Z6430,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2882 u40 40),(R (R Z7106 u64 64) u74 74),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u4 Z351 4),Z4364,(R Z7687 u64 64),(R u4 Z351 4)⟩,⟨Z1282,Z5530,Z1282,Z1282⟩,⟨Z2336,Z6777,Z2336,Z2336⟩,⟨(R Z3099 u122 122),Z7199,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R (R Z4538 u103 103) u120 120),(R Z7848 u64 64),(R u94 (R u78 Z681 78) 94)⟩,⟨(R Z1445 u96 96),(R (R Z5651 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6905,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3376,(R Z7292 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z938,Z5130,Z938,Z938⟩,⟨(R u106 Z1749 106),Z6022,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2721 53),Z7006,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3651,Z7423,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3879,(R Z7577 u64 64),(R u68 Z170 68)⟩,⟨Z1153,(R Z5382 u107 107),Z1153,Z1153⟩,⟨(R u57 Z2099 57),(R Z6532 u64 64),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2937 121),(R (R Z7127 u64 64) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4433 u32 32) u96 96) u107 107),Z7725,(R u65 Z427 65)⟩,⟨Z1341,(R (R Z5593 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2404,Z6818,Z2404,Z2404⟩,⟨(R (R Z3181 u30 30) u64 64),Z7227,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u15 Z718 15),Z4622,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1499,(R Z5736 u103 103),Z1499,Z1499⟩,⟨Z2599,(R Z6928 u110 110),Z2599,Z2599⟩,⟨Z3472,Z7325,Z3472,Z3472⟩⟩,⟨⟨(R u4 Z973 4),Z5220,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),(R Z6106 u74 74),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),Z7029,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3730,Z7441,Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3738,(R Z7455 u40 40),(R u1 Z11 1)⟩,⟨(R u4 Z984 4),(R (R Z5235 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),(R Z6122 u74 74),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),Z7034,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z175,Z3884,Z7602,Z175⟩,⟨Z1161,Z5396,Z1161,Z1161⟩,⟨(R u121 Z2128 121),(R Z6654 u40 40),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2943 121),(R (R Z7148 u74 74) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4439 u32 32) u96 96),Z7730,(R (R Z462 u14 14) u42 42)⟩,⟨Z1351,(R (R (R (R Z5599 u32 32) u96 96) u103 103) u107 107),Z1351,Z1351⟩,⟨Z2409,Z6832,Z2409,Z2409⟩,⟨Z3211,(R Z7234 u110 110),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z723 15),Z4638,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u94 Z1535 94),(R (R Z5743 u103 103) u120 120),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2609,Z6933,Z2609,Z2609⟩,⟨Z3495,Z7338,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3782,(R (R Z7475 u40 40) u110 110),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z5259 u103 103) u107 107),Z1023,Z1023⟩,⟨(R u117 Z1905 117),Z6266,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2763 53),(R Z7056 u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z228,Z4224,(R Z7642 u64 64),Z228⟩,⟨Z1186,Z5429,Z1186,Z1186⟩,⟨Z2212,Z6722,Z2212,Z2212⟩,⟨(R u57 Z3012 57),(R Z7165 u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4457 u32 32) u96 96),(R Z7796 u64 64),(R u4 Z557 4)⟩,⟨Z1384,(R (R (R Z5624 u32 32) u96 96) u107 107),Z1384,Z1384⟩,⟨(R (R Z2450 u79 79) u107 107),(R Z6868 u64 64),(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3260,Z7262,Z3260,Z3260⟩⟩,⟨⟨(R u65 Z845 65),Z4722,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u15 Z1572 15),Z5822,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2662,(R Z6958 u64 64),Z2662,Z2662⟩,⟨Z3563,Z7380,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3823,Z7504,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1077,Z5305,Z1077,Z1077⟩,⟨Z1957,Z6354,Z1957,Z1957⟩,⟨(R u53 Z2820 53),(R Z7079 u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z310,Z4303,(R Z7675 u40 40),Z310⟩,⟨(R u57 Z1244 57),(R (R Z5509 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2287,Z6749,Z2287,Z2287⟩,⟨(R Z3074 u64 64),(R Z7187 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z615 15),Z4490,(R (R Z7833 u40 40) u110 110),(R u15 Z615 15)⟩,⟨Z1422,(R (R Z5640 u32 32) u96 96),Z1422,Z1422⟩,⟨Z2489,(R Z6892 u74 74),Z2489,Z2489⟩,⟨Z3337,(R Z7280 u40 40),Z3337,Z3337⟩⟩,⟨⟨Z899,(R (R (R Z5118 u32 32) u96 96) u107 107),Z899,Z899⟩,⟨(R u65 Z1698 65),(R Z5958 u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2694,Z6983,Z2694,Z2694⟩,⟨Z3593,Z7404,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3861,(R Z7552 u40 40),(R u4 Z158 4)⟩,⟨(R u94 Z1122 94),(R (R Z5345 u32 32) u96 96),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2067,Z6486,Z2067,Z2067⟩,⟨(R u57 Z2916 57),(R (R Z7112 u40 40) u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4374,Z7710,(R u68 Z371 68)⟩,⟨Z1302,Z5566,Z1302,Z1302⟩,⟨Z2347,Z6786,Z2347,Z2347⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7209 u40 40),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4550 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1470 u30 30),(R Z5703 u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6911 u40 40),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3412,Z7302,Z3412,Z3412⟩⟩,⟨⟨Z952,Z5167,Z952,Z952⟩,⟨Z1765,Z6042,Z1765,Z1765⟩,⟨(R u53 Z2726 53),(R Z7015 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3680,Z7429,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3745,Z7459,(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R (R Z5240 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),(R (R Z6146 u40 40) u74 74),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),(R Z7038 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z3922 u32 32) u96 96),(R Z7617 u64 64),(R u1 Z182 1)⟩,⟨Z1166,Z5403,Z1166,Z1166⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R Z6670 u40 40) u64 64),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u57 Z2948 57),(R Z7153 u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z493,(R (R Z4443 u32 32) u96 96),(R Z7781 u64 64),Z493⟩,⟨Z1365,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1365,Z1365⟩,⟨Z2413,Z6836,Z2413,Z2413⟩,⟨(R Z3235 u64 64),Z7239,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4658 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u94 (R u78 Z1545 78) 94),(R Z5790 u107 107),(R u94 (R u78 Z1545 78) 94),(R u94 (R u78 Z1545 78) 94)⟩,⟨Z2623,Z6938,Z2623,Z2623⟩,⟨Z3505,Z7344,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,Z7480,(R u65 Z33 65)⟩,⟨(R u53 Z1041 53),(R Z5263 u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1919 u103 103),Z6298,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2787 117),(R Z7066 u74 74),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4244,Z7657,(R Z254 u14 14)⟩,⟨(R Z1207 u32 32),(R (R Z5435 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2248,(R Z6731 u74 74),Z2248,Z2248⟩,⟨(R u121 Z3026 121),(R Z7170 u74 74),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4461 u32 32) u96 96),(R Z7805 u40 40),(R u4 Z564 4)⟩,⟨Z1389,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1389,Z1389⟩,⟨Z2454,(R (R Z6873 u40 40) u64 64),Z2454,Z2454⟩,⟨Z3293,(R Z7266 u40 40),Z3293,Z3293⟩⟩,⟨⟨Z859,Z5065,Z859,Z859⟩,⟨Z1594,Z5837,Z1594,Z1594⟩,⟨Z2667,Z6964,Z2667,Z2667⟩,⟨Z3574,(R Z7386 u40 40),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3829,Z7509,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1098 u30 30),Z5320,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1969,(R Z6398 u64 64),Z1969,Z1969⟩,⟨(R u117 Z2845 117),(R Z7087 u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4328 u103 103),Z7679,(R (R Z333 u79 79) u103 103)⟩,⟨(R u121 Z1270 121),(R (R Z5514 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2304,Z6756,Z2304,Z2304⟩,⟨Z3086,Z7191,Z3086,Z3086⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4518 u103 103) u107 107),(R (R Z7837 u40 40) u110 110),(R u78 Z632 78)⟩,⟨Z1430,(R (R Z5644 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2499,(R Z6896 u74 74),Z2499,Z2499⟩,⟨Z3353,Z7285,Z3353,Z3353⟩⟩,⟨⟨Z911,(R (R Z5122 u32 32) u96 96),Z911,Z911⟩,⟨Z1724,Z5974,Z1724,Z1724⟩,⟨Z2707,Z6989,Z2707,Z2707⟩,⟨Z3613,(R Z7410 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3868,(R Z7560 u64 64),(R u68 Z163 68)⟩,⟨Z1131,(R (R Z5349 u32 32) u96 96),Z1131,Z1131⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6509 u40 40),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z2921 57),(R Z7116 u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4421 u32 32) u96 96),Z7715,(R u68 Z378 68)⟩,⟨(R Z1313 u30 30),(R Z5583 u120 120),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2362,Z6791,Z2362,Z2362⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7215,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4596 u107 107),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u94 Z1474 94),(R (R Z5723 u103 103) u107 107),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2575,(R Z6916 u64 64),Z2575,Z2575⟩,⟨Z3418,(R Z7306 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z961,Z5200,Z961,Z961⟩,⟨Z1788,(R Z6078 u40 40),Z1788,Z1788⟩,⟨(R u53 Z2732 53),(R Z7021 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3686,(R Z7433 u64 64),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,Z7465,(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R (R Z5244 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),(R Z6164 u74 74),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2755 53),(R Z7045 u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4140 u32 32) u96 96),Z7630,(R u65 Z207 65)⟩,⟨Z1174,(R Z5408 u120 120),Z1174,Z1174⟩,⟨Z2193,(R (R Z6700 u64 64) u110 110),Z2193,Z2193⟩,⟨(R u57 Z2955 57),(R (R Z7157 u64 64) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R (R Z4448 u32 32) u96 96),(R Z7785 u40 40),(R (R Z541 u79 79) u107 107)⟩,⟨Z1370,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1370,Z1370⟩,⟨(R u15 Z2417 15),(R Z6855 u64 64),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3244,Z7243,Z3244,Z3244⟩⟩,⟨⟨(R u78 Z797 78),Z4683,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1564,(R Z5796 u107 107),Z1564,Z1564⟩,⟨Z2645,Z6943,Z2645,Z2645⟩,⟨Z3531,Z7351,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3797,(R Z7484 u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5277 u107 107),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1945 u40 40),Z6316,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2806,(R Z7070 u74 74),Z2806,Z2806⟩⟩,⟨⟨Z264,Z4266,Z7665,Z264⟩,⟨(R Z1229 u96 96),(R (R (R Z5439 u32 32) u96 96) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2267,(R Z6737 u74 74),Z2267,Z2267⟩,⟨(R u121 Z3038 121),Z7176,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4465 u32 32) u96 96),(R Z7818 u40 40),(R u68 Z581 68)⟩,⟨Z1393,(R (R Z5632 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2467,(R Z6882 u64 64),Z2467,Z2467⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7271 u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z887,(R (R Z5089 u32 32) u96 96),Z887,Z887⟩,⟨(R (R Z1602 u79 79) u96 96),Z5854,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2672,Z6971,Z2672,Z2672⟩,⟨Z3581,Z7395,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3835,Z7520,(R u4 Z146 4)⟩,⟨(R u94 Z1107 94),Z5326,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R Z1975 u110 110),Z6422,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2872,(R Z7095 u74 74),Z2872,Z2872⟩⟩,⟨⟨(R u4 Z340 4),Z4344,(R Z7683 u110 110),(R u4 Z340 4)⟩,⟨(R u121 Z1277 121),(R (R Z5518 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2320,(R Z6763 u64 64),Z2320,Z2320⟩,⟨Z3096,(R Z7196 u40 40),Z3096,Z3096⟩⟩,⟨⟨Z644,(R Z4530 u103 103),(R (R Z7841 u40 40) u64 64),Z644⟩,⟨(R Z1442 u96 96),(R (R (R Z5648 u32 32) u96 96) u120 120),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R Z2503 u110 110),Z6901,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3372,(R (R Z7289 u64 64) u110 110),Z3372,Z3372⟩⟩,⟨⟨Z916,(R (R Z5126 u32 32) u96 96),Z916,Z916⟩,⟨(R u106 Z1743 106),Z6002,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2716,(R Z7003 u40 40),Z2716,Z2716⟩,⟨Z3637,Z7416,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3876,Z7567,(R u68 Z167 68)⟩,⟨Z1137,(R Z5367 u103 103),Z1137,Z1137⟩,⟨Z2083,Z6528,Z2083,Z2083⟩,⟨(R u57 Z2928 57),(R Z7123 u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4425 u32 32) u96 96) u103 103),(R Z7721 u40 40),(R u1 Z389 1)⟩,⟨(R u94 Z1319 94),(R (R Z5590 u32 32) u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2401,(R Z6800 u40 40),Z2401,Z2401⟩,⟨Z3158,(R Z7221 u40 40),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z715 15),(R Z4616 u107 107),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u94 Z1481 94),(R Z5730 u103 103),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2583,Z6923,Z2583,Z2583⟩,⟨Z3462,Z7318,Z3462,Z3462⟩⟩,⟨⟨Z968,Z5206,Z968,Z968⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z6099 u64 64),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u117 Z2737 117),(R Z7025 u40 40),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3722,(R Z7438 u40 40),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,Z7469,(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),Z5250,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),Z6206,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2759 53),(R Z7050 u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4202 u32 32) u96 96),(R Z7637 u40 40),(R u65 Z214 65)⟩,⟨Z1179,(R Z5413 u120 120),Z1179,Z1179⟩,⟨Z2204,(R Z6712 u64 64),Z2204,Z2204⟩,⟨(R u57 Z3002 57),(R (R Z7161 u40 40) u74 74),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4453 u32 32) u96 96) u120 120),(R Z7790 u64 64),(R u4 Z548 4)⟩,⟨Z1375,(R (R (R Z5620 u32 32) u96 96) u107 107),Z1375,Z1375⟩,⟨(R u15 Z2421 15),Z6860,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3256,(R Z7247 u64 64),Z3256,Z3256⟩⟩,⟨⟨(R u1 Z814 1),Z4698,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,(R Z5802 u107 107),Z1568,Z1568⟩,⟨Z2658,Z6951,Z2658,Z2658⟩,⟨Z3543,(R Z7366 u110 110),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3803,(R Z7488 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5288 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1949,Z6342,Z1949,Z1949⟩,⟨(R u53 Z2810 53),(R Z7075 u74 74),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z277,Z4286,Z7671,Z277⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5476 u107 107),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u106 Z2281 106),(R Z6743 u74 74),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3067,(R Z7182 u40 40),Z3067,Z3067⟩⟩,⟨⟨(R Z595 u74 74),(R Z4470 u103 103),(R (R Z7822 u40 40) u64 64),(R Z595 u74 74)⟩,⟨(R Z1415 u32 32),(R (R Z5636 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2485,(R Z6886 u74 74),Z2485,Z2485⟩,⟨Z3317,Z7275,Z3317,Z3317⟩⟩,⟨⟨Z891,Z5107,Z891,Z891⟩,⟨(R u1 Z1663 1),(R Z5864 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2679,(R Z6978 u110 110),Z2679,Z2679⟩,⟨Z3586,Z7399,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3854,(R Z7540 u40 40),(R u4 Z153 4)⟩,⟨(R u94 Z1116 94),(R (R Z5340 u32 32) u96 96),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R Z2000 u40 40),Z6442,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7107 u74 74),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4369 u32 32) u96 96),(R Z7699 u40 40),(R u68 Z361 68)⟩,⟨Z1288,(R (R Z5538 u103 103) u120 120),Z1288,Z1288⟩,⟨(R Z2342 u110 110),Z6781,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3100 u122 122),Z7200,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R Z4540 u103 103) u120 120),(R (R Z7850 u64 64) u110 110),(R u94 (R u78 Z686 78) 94)⟩,⟨(R Z1446 u96 96),(R (R Z5652 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6906,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3378,Z7295,Z3378,Z3378⟩⟩,⟨⟨Z940,Z5131,Z940,Z940⟩,⟨Z1750,(R Z6026 u64 64),Z1750,Z1750⟩,⟨(R u53 Z2722 53),(R Z7008 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3671,Z7425,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3880,(R Z7582 u40 40),(R u68 Z171 68)⟩,⟨Z1155,(R Z5383 u107 107),Z1155,Z1155⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6577 u40 40),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2938 121),(R (R Z7139 u40 40) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4434 u32 32) u96 96) u107 107),(R Z7726 u64 64),(R u65 Z428 65)⟩,⟨Z1344,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1344,Z1344⟩,⟨(R u15 Z2405 15),(R Z6823 u40 40),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7229,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4626,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u94 Z1531 94),(R Z5737 u103 103),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2602,Z6929,Z2602,Z2602⟩,⟨Z3488,Z7330,Z3488,Z3488⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5222 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),(R Z6110 u74 74),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2741 117),(R Z7030 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3732,Z7442,Z3732,Z3732⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38086 ok38086)
