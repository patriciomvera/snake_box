import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s39123 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 3825541157) (lf 1144031962157006934) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 9371954913417183887446) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642341) (lf 9530228750) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1253521) (lf 3375473) (lf 1253521) (lf 1253521)) (node (lf 97318524477583) (lf 927853678659469340) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300615) (lf 9932922900) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941709) (lf 990900779739562006) (lf 1941709) (lf 1941709))) (node (node (lf 5570207763) (lf 131950455947292) (lf 5570207763) (lf 5570207763)) (node (lf 134702859493557) (lf 8412679163596036030510) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973254165) (lf 1044959920871243838) (lf 5973254165) (lf 5973254165)) (node (lf 8121147479) (lf 96768029491236) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537319477269) (lf 1008908580038639674) (lf 33537319477269) (lf 33537319477269)) (node (lf 1548469) (lf 8486430117691059191866) (lf 1548469) (lf 1548469)) (node (lf 69825364418639) (lf 96766418878476) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195149) (lf 114361826410556) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1144039658738401380) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 9372026976508780085344) (lf 15638012101) (lf 15638012101)) (node (lf 136904835915945) (lf 990882087907393556) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403045515) (lf 3187075) (lf 10403045515) (lf 10403045515)) (node (lf 1369121227842846736) (lf 1026938369496236060) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 62127843434573) (lf 10335576090) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718439) (lf 101165404979226) (lf 17114718439) (lf 17114718439))) (node (node (lf 83417800140907063963435012) (lf 963865983540641797) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228276263) (lf 9150666020136072118318) (lf 4228276263) (lf 4228276263)) (node (lf 103367511432038939215052822) (lf 120960775381080) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1693419988264484952) (lf 7674701309857208188966) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1297054836503805968) (lf 1144016568389681157) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12819341489) (lf 8855464078357723643962) (lf 12819341489) (lf 12819341489)) (node (lf 15101296848) (lf 972854491634925580) (lf 15101296848) (lf 15101296848)) (node (lf 3277079) (lf 120959030509630) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1220741) (lf 3227993) (lf 1220741) (lf 1220741)) (node (lf 12684976293) (lf 1144050653720461432) (lf 12684976293) (lf 12684976293)) (node (lf 42336231399437) (lf 1022401787203895308) (lf 42336231399437) (lf 42336231399437)) (node (lf 893003) (lf 990896381558767636) (lf 893003) (lf 893003))) (node (node (lf 9961448974183116652550) (lf 112159246352389) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174686377) (lf 1144040757645852700) (lf 16174686377) (lf 16174686377)) (node (lf 132505178595533) (lf 1044959919126413348) (lf 132505178595533) (lf 132505178595533)) (node (lf 132506789224625) (lf 120958090608672) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825410071) (lf 837768490630152197) (lf 3825410071) (lf 3825410071)) (node (lf 11511308765289616048152) (lf 8855355988668131672116) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510288983) (lf 990869992742436876) (lf 6510288983) (lf 6510288983)) (node (lf 1121531562716496056) (lf 7305793455477668479024) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8338730055520019054755) (lf 1026933971449659397) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 8855401037858544992332) (lf 14161600707) (lf 14161600707)) (node (lf 134705812644037) (lf 82472901722126) (lf 134705812644037) (lf 134705812644037)) (node (lf 3309861) (lf 936857580453101638) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598021) (lf 3506533) (lf 598021) (lf 598021)) (node (lf 1062952877562298508) (lf 963869282075574300) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 121509793800333) (lf 1022431474152505358) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859787) (lf 693636808134836246) (lf 1859787) (lf 1859787))) (node (node (lf 3288473613) (lf 102258473926663) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286629) (lf 8264979110216524578862) (lf 33538930286629) (lf 33538930286629)) (node (lf 8855378520966094717072) (lf 11811971120) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007251) (lf 13153894432) (lf 2007251) (lf 2007251))) (node (node (lf 32437539397651) (lf 1116991671687872519) (lf 32437539397651) (lf 32437539397651)) (node (lf 105016045559963) (lf 9371972909123995729972) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867454570648) (lf 6936669403027247153164) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 17114775742) (lf 108863999754296) (lf 17114775742) (lf 17114775742))) (node (node (lf 6912532515) (lf 1008923970718318599) (lf 6912532515) (lf 6912532515)) (node (lf 98531217785703672605851654) (lf 9371909873022863589454) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 101164599672846) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424565) (lf 127557845188696) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155655) (lf 3195205) (lf 155655) (lf 155655)) (node (lf 7046897705) (lf 1144037459580928096) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 8855473100950141190230) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738601) (lf 82473304375316) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1646745) (lf 3482023) (lf 1646745) (lf 1646745)) (node (lf 96218744414351) (lf 1035940071326973980) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967695) (lf 1022425977131155478) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211023) (lf 936831192174034966) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 139646432673797) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 9371909855430677545006) (lf 103915996881045) (lf 103915996881045)) (node (lf 186922480205844) (lf 1022435875957178438) (lf 186922480205844) (lf 186922480205844)) (node (lf 1040503) (lf 108862657576996) (lf 1040503) (lf 1040503))) (node (node (lf 10478020865789331144716) (lf 1026922978682372154) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 69823216705583) (lf 8265105217603160948794) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018385) (lf 990895281510252556) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211535) (lf 120958896291900) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3375445) (lf 1335435) (lf 1335435)) (node (lf 1433771) (lf 1117019159478976517) (lf 1433771) (lf 1433771)) (node (lf 1663051) (lf 9371981942711529554020) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 6936768486617095995412) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702673) (lf 1144031961552699420) (lf 11879702673) (lf 11879702673)) (node (lf 53331750395977) (lf 124807857881120) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718383) (lf 108861986488346) (lf 17114718383) (lf 17114718383))) (node (node (lf 810731505810817156) (lf 1008901982968873006) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512784544570687526) (lf 7600896326860307644468) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 135804250415303) (lf 15235481688) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693419987324829752) (lf 891803991993270310) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 1297089471455625232) (lf 927853678659469319) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 104466222612656) (lf 9150620990736868098106) (lf 104466222612656) (lf 104466222612656)) (node (lf 843875) (lf 14765096972) (lf 843875) (lf 843875)) (node (lf 3375389) (lf 7674737355146901635140) (lf 3375389) (lf 3375389)))) (node (node (node (lf 188423) (lf 3244383) (lf 188423) (lf 188423)) (node (lf 11879620749) (lf 837765192095219740) (lf 11879620749) (lf 11879620749)) (node (lf 12249124497688531386380) (lf 1022418279878557708) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 909355) (lf 107762072190996) (lf 909355) (lf 909355))) (node (node (lf 13892722831) (lf 126452897726469) (lf 13892722831) (lf 13892722831)) (node (lf 3959857203) (lf 6862999539014284247086) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353743) (lf 1022420480646676518) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919390896) (lf 12348489760) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972893717) (lf 927840484519739397) (lf 5972893717) (lf 5972893717)) (node (lf 136901614280873) (lf 8486430114392524308532) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526963769431) (lf 5682263784414951669772) (lf 66526963769431) (lf 66526963769431)) (node (lf 3113020) (lf 8560181059691454447664) (lf 3113020) (lf 3113020))) (node (node (lf 10773132748219717271556) (lf 1035941172919189582) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6778626117) (lf 9371954907919625748556) (lf 6778626117) (lf 6778626117)) (node (lf 9003074085041039229092) (lf 120955808776206) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162411) (lf 120959567380550) (lf 3162411) (lf 3162411)))) (node (node (node (lf 335897) (lf 3457383) (lf 335897) (lf 335897)) (node (lf 34637904994347) (lf 1080962874132037660) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707800064226900869260) (lf 81370504495124) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 10066591766) (lf 1941613) (lf 1941613))) (node (node (lf 5436219409) (lf 112159246352412) (lf 5436219409) (lf 5436219409)) (node (lf 11363464596172608782372) (lf 9150422825756193669166) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1728595) (lf 1022431476971077688) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 13959299104) (lf 2023603) (lf 2023603))) (node (node (lf 12550627467) (lf 1144013270459334708) (lf 12550627467) (lf 12550627467)) (node (lf 855787295844155546) (lf 9372062981116543303732) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832787611) (lf 846753699786391564) (lf 14832787611) (lf 14832787611)) (node (lf 3293443) (lf 14765457464) (lf 3293443) (lf 3293443))) (node (node (lf 127005338427555) (lf 1026938371845161046) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007486189767) (lf 8486529207877977800782) (lf 127007486189767) (lf 127007486189767)) (node (lf 8781695141208057757862) (lf 7231979438893234110478) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424567)))) (node (node (node (node (lf 548875) (lf 3227975) (lf 548875) (lf 548875)) (node (lf 15637749927) (lf 1080989262411497477) (lf 15637749927) (lf 15637749927)) (node (lf 7047094345) (lf 9372026971011221946454) (lf 7047094345) (lf 7047094345)) (node (lf 108807751456828358694338600) (lf 84672327663636) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1812045835) (lf 3473779) (lf 1812045835) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 963883575726948380) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 936862535504150670) (lf 15234940950) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7449927727) (lf 14765178902) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161207443) (lf 810743599364210734) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 9150593962542034059310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775720983) (lf 13288366150) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114800375) (lf 6789194543922755797030) (lf 17114800375) (lf 17114800375))) (node (node (lf 12819030159) (lf 1035930177937129530) (lf 12819030159) (lf 12819030159)) (node (lf 17114325179) (lf 9150548933142830039098) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457315920) (lf 855760901323079692) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195157) (lf 127555966140476) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3490133) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 1144040758115811430) (lf 11745452195) (lf 11745452195)) (node (lf 1679563) (lf 9150666050922397696102) (lf 1679563) (lf 1679563)) (node (lf 9150666052579048063176) (lf 101165002326036) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9887580933094851559428) (lf 3539325) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879702673) (lf 1117015860944044060) (lf 11879702673) (lf 11879702673)) (node (lf 62127843418129) (lf 811040) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129454063665) (lf 14765211674) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256777027746147745798) (lf 1035923580733145134) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1515577) (lf 8486340042399976734772) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 811102) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238745) (lf 14765309990) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2885984291) (lf 1117004865827602437) (lf 2885984291) (lf 2885984291)) (node (lf 12617973936) (lf 9372062984415078187066) (lf 12617973936) (lf 12617973936)) (node (lf 1892579) (lf 990873291411587086) (lf 1892579) (lf 1892579)) (node (lf 3211553) (lf 936856480941473860) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1237127) (lf 3375457) (lf 1237127) (lf 1237127)) (node (lf 15906250893) (lf 1026916379263352860) (lf 15906250893) (lf 15906250893)) (node (lf 114912724082829) (lf 1022431474018287628) (lf 114912724082829) (lf 114912724082829)) (node (lf 13355938164704931299370) (lf 990906277163565076) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 13892968591) (lf 95666437472284) (lf 13892968591) (lf 13892968591)) (node (lf 12550840499) (lf 8412526041208705155118) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579145) (lf 1022431475763118118) (lf 132505178579145) (lf 132505178579145)) (node (lf 974931) (lf 120958896013344) (lf 974931) (lf 974931))) (node (node (lf 10268893333) (lf 1008905279020367877) (lf 10268893333) (lf 10268893333)) (node (lf 1116994424494424216) (lf 8265105214304626065460) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930391) (lf 7010429357724455305228) (lf 136904298930391) (lf 136904298930391)) (node (lf 2089087) (lf 118759067680816) (lf 2089087) (lf 2089087))) (node (node (lf 15369281699) (lf 1080977169327194190) (lf 15369281699) (lf 15369281699)) (node (lf 918844288368394372) (lf 9371981929517390020684) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 7674593210272011567118) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 972891875030270032) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187975) (lf 3228009) (lf 1187975) (lf 1187975)) (node (lf 34637904994319) (lf 927843783054671900) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784583) (lf 1022418280415428628) (lf 52232238784583) (lf 52232238784583)) (node (lf 893029) (lf 91269531746326) (lf 893029) (lf 893029))) (node (node (lf 11879456909) (lf 117656804573212) (lf 11879456909) (lf 11879456909)) (node (lf 11363464596172608667668) (lf 9150503890549486485550) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 5839151171) (lf 1022421581634715708) (lf 5839151171) (lf 5839151171)) (node (lf 1108019663920054450) (lf 1802272) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12550627467) (lf 918836587625283642) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504349) (lf 8412634134196832010298) (lf 33539064504349) (lf 33539064504349)) (node (lf 14765605018) (lf 76972122439692) (lf 14765605018) (lf 14765605018)) (node (lf 3383707) (lf 855787289602146364) (lf 3383707) (lf 3383707))) (node (node (lf 1035923583082487942) (lf 1080981567239487574) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023044291) (lf 9371981930616901648462) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243941) (lf 7674728318260832927758) (lf 62129454243941) (lf 62129454243941)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 1117018059967332359) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 8855473106447699329120) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803303) (lf 120956211429396) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9597722763) (lf 3375481) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 1080977167783411740) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071970524325265550) (lf 1022425977399590938) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194343) (lf 10335027226) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 837765197262700590) (lf 1220629) (lf 1220629)) (node (lf 4228325427) (lf 9150611976940543574062) (lf 4228325427) (lf 4228325427)) (node (lf 65427317907479) (lf 124808529166416) (lf 65427317907479) (lf 65427317907479)) (node (lf 17114783959) (lf 7674674288259443916838) (lf 17114783959) (lf 17114783959))) (node (node (lf 12751913102) (lf 1080966174210916410) (lf 12751913102) (lf 12751913102)) (node (lf 12819325103) (lf 8855446063959214129210) (lf 12819325103) (lf 12819325103)) (node (lf 123709890961617) (lf 990900779068473356) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326229) (lf 114361960628286) (lf 3326229) (lf 3326229)))) (node (node (node (lf 172037) (lf 3473751) (lf 172037) (lf 172037)) (node (lf 12550758539) (lf 1144046255204073477) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 1022395190134030348) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579047833768) (lf 846758100114833428) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13758472331) (lf 3441023) (lf 13758472331) (lf 13758472331)) (node (lf 16174686377) (lf 1117018059967332380) (lf 16174686377) (lf 16174686377)) (node (lf 101553901283135817486237712) (lf 1022418281489170468) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510795824) (lf 120957419438112) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 963853893275631750) (lf 1116988374025961518) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8120639529) (lf 7600977391653600460852) (lf 8120639529) (lf 8120639529)) (node (lf 9076770979996205891734) (lf 6493893502061884063756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1121531563521933528) (lf 101166881374256) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013838499) (lf 1144026464464650316) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 9371873843126332932172) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 6124994650483552600078) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178789) (lf 1044956072983199812) (lf 3178789) (lf 3178789)))) (node (node (node (lf 204807) (lf 3514795) (lf 204807) (lf 204807)) (node (lf 846773498378748044) (lf 1144009971319816220) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 114912724033677) (lf 1044959917515800588) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941675) (lf 120956211937300) (lf 1941675) (lf 1941675))) (node (node (lf 2214731791) (lf 98959536390151) (lf 2214731791) (lf 2214731791)) (node (lf 12550824083) (lf 9371756733043346669614) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353737) (lf 1022418282294476848) (lf 132506252353737) (lf 132506252353737)) (node (lf 679987) (lf 120959030247456) (lf 679987) (lf 679987))) (node (node (lf 14563877013) (lf 1035926877187244037) (lf 14563877013) (lf 14563877013)) (node (lf 11584834534455804051482) (lf 9371909858729212428340) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136904298930377) (lf 81373255860236) (lf 136904298930377) (lf 136904298930377)) (node (lf 1720444884026638398) (lf 103366441533496) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 15369412773) (lf 1144027563506122757) (lf 15369412773) (lf 15369412773)) (node (lf 1026932878649892996) (lf 8265105228598277226574) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563297027211302) (lf 8560081961807954444302) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260721) (lf 13959413840) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1187973) (lf 3391851) (lf 1187973) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 1035930175722176540) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232104501263) (lf 1022435872601735188) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177933) (lf 7010609507207108591638) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 125353386082332) (lf 1204243) (lf 1204243)) (node (lf 103915996995749) (lf 8412643134799017001006) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728707) (lf 12617277500) (lf 1728707) (lf 1728707)) (node (lf 136355885383860) (lf 91270471270436) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 15944730714125) (lf 927843786880041018) (lf 15944730714125) (lf 15944730714125)) (node (lf 1423171021246464028) (lf 9371864826031473524794) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 15034196172) (lf 990883186882166796) (lf 15034196172) (lf 15034196172)) (node (lf 3260681) (lf 891816086621175868) (lf 3260681) (lf 3260681))) (node (node (lf 3288670247) (lf 1117010363385823239) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 8412724221582542372950) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243913) (lf 114358739402766) (lf 62129454243913) (lf 62129454243913)) (lf 3506491))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 7046766629) (lf 1026943867054456839) (lf 7046766629) (lf 7046766629)) (node (lf 5436416071) (lf 8486529212276024311894) (lf 5436416071) (lf 5436416071)) (node (lf 62129454227529) (lf 127552879132686) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1384593) (lf 3408241) (lf 1384593) (lf 1384593)) (node (lf 131403519221927) (lf 963882476215304220) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300559) (lf 15234924564) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 891795195900248086) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 136347495137285) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 8486466139891008454702) (lf 101716973625493) (lf 101716973625493)) (node (lf 186922882973764) (lf 15235268670) (lf 186922882973764) (lf 186922882973764)) (node (lf 991351) (lf 8560118002699601379364) (lf 991351) (lf 991351))) (node (node (lf 33537319477261) (lf 1008908580172857402) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564735) (lf 8855364999165921312826) (lf 1564735) (lf 1564735)) (node (lf 1576312652513853518) (lf 7969822179145682452492) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3244301) (lf 990910677894496316) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (node (lf 3959808043) (lf 1080990361923141637) (lf 3959808043) (lf 3959808043)) (node (lf 14564335817) (lf 9372063005305799114848) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803301) (lf 90169885884436) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 11216124826914795094032) (lf 1035945568885194780) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 44535523155985) (lf 15234973722) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911055) (lf 846761398649716762) (lf 16040911055) (lf 16040911055))) (node (node (lf 99516071190675) (lf 963865986695086126) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228276247) (lf 9372026949020989390894) (lf 4228276247) (lf 4228276247)) (node (lf 103367511432038389123694614) (lf 124809066037336) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1693419988264484920) (lf 8560145025396877279270) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10625756950164750401552) (lf 1144016568860000314) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12819308721) (lf 9150611983537613340730) (lf 12819308721) (lf 12819308721)) (node (lf 15101264080) (lf 118756651761676) (lf 15101264080) (lf 15101264080)) (node (lf 3293463) (lf 14765506622) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1351813) (lf 3277145) (lf 1351813) (lf 1351813)) (node (lf 11476967565) (lf 1144050653250650119) (lf 11476967565) (lf 11476967565)) (node (lf 44535388872717) (lf 124803965255692) (lf 44535388872717) (lf 44535388872717)) (node (lf 892971) (lf 104463537258516) (lf 892971) (lf 892971))) (node (node (lf 9961593089371192508422) (lf 113258757996549) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686353) (lf 1117024657037197340) (lf 16174686353) (lf 16174686353)) (node (lf 114912858316945) (lf 15235055652) (lf 114912858316945) (lf 114912858316945)) (node (lf 1085498367919587536) (lf 11811553312) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5972893719) (lf 837768495663366196) (lf 5972893719) (lf 5972893719)) (node (lf 12416622761) (lf 9150503893848021368884) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 639588119208902668) (lf 5973401673) (lf 5973401673)) (node (lf 1121530463204868280) (lf 7674728336952530599984) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1351717) (lf 1026933973664432206) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 9150548943038434689100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 792711602964267022) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326245) (lf 114362497499206) (lf 3326245) (lf 3326245)))) (node (node (node (lf 204817) (lf 3359079) (lf 204817) (lf 204817)) (node (lf 1062952877964951692) (lf 1008905279020367900) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 130306960629901) (lf 1022435872199081998) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859755) (lf 84672461881366) (lf 1859755) (lf 1859755))) (node (node (lf 5435957261) (lf 102263641554972) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286613) (lf 8412553062806469427246) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855446076609906966672) (lf 15235153968) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007219) (lf 108857959956512) (lf 2007219) (lf 2007219))) (node (node (lf 32437539397643) (lf 1144013269854748677) (lf 32437539397643) (lf 32437539397643)) (node (lf 103916399648923) (lf 8855473082258443518004) (lf 103916399648923) (lf 103916399648923)) (node (lf 1117012018962432152) (lf 990876589812301836) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17114710206) (lf 114361557975096) (lf 17114710206) (lf 17114710206))) (node (node (lf 6912598055) (lf 1008923973335646294) (lf 6912598055) (lf 6912598055)) (node (lf 98531217821732469624815622) (lf 8855446074954330406990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805189808295) (lf 846754801579950094) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506485) (lf 1802334) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286727) (lf 3227973) (lf 286727) (lf 286727)) (node (lf 11342766245) (lf 1144037459715145824) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 9150621006130030886998) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642313) (lf 693635708623208468) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1646761) (lf 3359091) (lf 1646761) (lf 1646761)) (node (lf 105015105872015) (lf 1080976068271767580) (lf 105015105872015) (lf 105015105872015)) (node (lf 113813078204559) (lf 1022431474689376278) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 114359276273686) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 139646903238684) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 8412724199592309817390) (lf 134702322458773) (lf 134702322458773)) (node (lf 186922882859028) (lf 124809335324742) (lf 186922882859028) (lf 186922882859028)) (node (lf 7986798679) (lf 14765293604) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111055) (lf 1035930175722176517) (lf 10403111055) (lf 10403111055)) (node (lf 8523341871) (lf 8412679170193105797178) (lf 8523341871) (lf 8523341871)) (node (lf 53332690018337) (lf 846753702068322316) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244303) (lf 14765490236) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3391829) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 1117019160351539302) (lf 1400995) (lf 1400995)) (node (lf 5302231115) (lf 9150666049822886068324) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899561) (lf 990888684977258516) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 1026943867054456860) (lf 16174686383) (lf 16174686383)) (node (lf 62127843418185) (lf 15235514400) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040714415) (lf 114359544709146) (lf 16040714415) (lf 16040714415))) (node (node (lf 98966046916740) (lf 1026916381478387758) (lf 98966046916740) (lf 98966046916740)) (node (lf 11437512784544570687510) (lf 7896044232040197341236) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 119311441649815) (lf 1802339) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456473) (lf 108862791794726) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10625756950164750401552) (lf 963882479503720524) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12752224440) (lf 9371981919621785370682) (lf 12752224440) (lf 12752224440)) (node (lf 811075) (lf 9396011020) (lf 811075) (lf 811075)) (node (lf 3490077) (lf 891820484667686980) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3277151) (lf 319495) (lf 319495)) (node (lf 15906250917) (lf 918829986595848220) (lf 15906250917) (lf 15906250917)) (node (lf 12249124496039062568972) (lf 1022420478901846028) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811083) (lf 891794096388620308) (lf 811083) (lf 811083))) (node (node (lf 113811198713999) (lf 131950455947269) (lf 113811198713999) (lf 113811198713999)) (node (lf 3557187603) (lf 7527082325669036064814) (lf 3557187603) (lf 3557187603)) (node (lf 123709085573265) (lf 1022421580158320678) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085498367650955440) (lf 855787287454646304) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3825475609) (lf 927840488210939956) (lf 3825475609) (lf 3825475609)) (node (lf 136901614280857) (lf 8855364995867386429492) (lf 136901614280857) (lf 136901614280857)) (node (lf 8120967257) (lf 666609712812425228) (lf 8120967257) (lf 8120967257)) (node (lf 25502253116) (lf 108863462883376) (lf 25502253116) (lf 25502253116))) (node (node (lf 10773348921001831055364) (lf 1035941173053407310) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926681079912863791333380) (lf 9371972922318135263308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8707908163813707907236) (lf 9529720846) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244331) (lf 14765572166) (lf 3244331) (lf 3244331)))) (node (node (node (lf 598057) (lf 3506535) (lf 598057) (lf 598057)) (node (lf 26941189349391) (lf 1116991671687872540) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132620) (lf 124804502126612) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194661) (lf 90170020102166) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731956877) (lf 113254932381701) (lf 9731956877) (lf 9731956877)) (node (lf 11363464596172608782356) (lf 9371783754641110941742) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 712787) (lf 1022435875017654328) (lf 712787) (lf 712787)) (node (lf 1859795) (lf 118753564753952) (lf 1859795) (lf 1859795))) (node (node (lf 1269899) (lf 918836583665713157) (lf 1269899) (lf 1269899)) (node (lf 846779546229620890) (lf 7600977394952135344186) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832722075) (lf 855760899175350284) (lf 14832722075) (lf 14832722075)) (node (lf 3416479) (lf 12348801080) (lf 3416479) (lf 3416479))) (node (node (lf 783718705347707014) (lf 1035945568885194757) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127008023060679) (lf 9150611994532729618510) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076843046387410583718) (lf 8560145012202737745934) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473719)))) (node (node (node (node (lf 548899) (lf 3260743) (lf 548899) (lf 548899)) (node (lf 11879653541) (lf 1080989263820882020) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 9372062999808240975958) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205487591464) (lf 828743699054985236) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 2885787659) (lf 3506547) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959783715651750) (lf 1008919572671741980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781587041621250719886) (lf 124804904779802) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735119) (lf 10067099670) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013756563) (lf 837765192095219717) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 9371954891426951331886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 15235334214) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 8560081975002093977638) (lf 16712130791) (lf 16712130791))) (node (node (lf 10335993998) (lf 1080966172666970117) (lf 10335993998) (lf 10335993998)) (node (lf 1564847) (lf 9371909862027747311674) (lf 1564847) (lf 1564847)) (node (lf 1585320401457315872) (lf 104463000387596) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227925) (lf 990899682912272446) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 1144040758250029158) (lf 12550791339) (lf 12550791339)) (node (lf 13758980235) (lf 9372026979807314968678) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063144) (lf 7010609506107596963860) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686383) (lf 1144037459110920220) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192777) (lf 1859616) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 10335535130) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118207768879251) (lf 1080959577006932014) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639465) (lf 8855274923874838855732) (lf 3825639465) (lf 3825639465)) (node (lf 1108004270019068102) (lf 1859678) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905641238713) (lf 11140841510) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3422855203) (lf 1117004866700378188) (lf 3422855203) (lf 3422855203)) (node (lf 1597507) (lf 7896134317226884448332) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 8559955861018387841038) (lf 1859779) (lf 1859779)) (node (lf 3244321) (lf 114362363281476) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3408225) (lf 1368199) (lf 1368199)) (node (lf 12684927117) (lf 1035923578652311580) (lf 12684927117) (lf 12684927117)) (node (lf 112713566560397) (lf 1022435872064864268) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958125) (lf 114359142055956) (lf 1958125) (lf 1958125))) (node (node (lf 7600842263877932630150) (lf 95666571690012) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12148170915) (lf 8486313017503677579310) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353741) (lf 1022435873809694758) (lf 132506252353741) (lf 132506252353741)) (node (lf 974899) (lf 103360401735712) (lf 974899) (lf 974899))) (node (node (lf 12416393367) (lf 1026919677798285317) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 8486466143189543338036) (lf 1531963) (lf 1531963)) (node (lf 123709622509721) (lf 7231790286609372577804) (lf 123709622509721) (lf 123709622509721)) (node (lf 1720444884563640414) (lf 14765391920) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 125906229436579) (lf 1117005965339246597) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 9150666036628746534988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 8560036925811680657422) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178801) (lf 118761215164496) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1253511) (lf 3309929) (lf 1253511) (lf 1253511)) (node (lf 34637770743823) (lf 963872580610506780) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523106831) (lf 1022420479438716948) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693645) (lf 96767089967126) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940557) (lf 123151744991239) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447603) (lf 9371864819434403758126) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761491) (lf 1022425979681292348) (lf 1761491) (lf 1761491)) (node (lf 16712114405) (lf 770080) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143888236565) (lf 927843783054671877) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094124085) (lf 8486421110491804434490) (lf 4094124085) (lf 4094124085)) (node (lf 120960373571738) (lf 9395503116) (lf 120960373571738) (lf 120960373571738)) (node (lf 3178761) (lf 104466221613116) (lf 3178761) (lf 3178761))) (node (node (lf 1035923583015338118) (lf 1080981567373705302) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023109831) (lf 9150666037728258162766) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755045) (lf 882783598598979598) (lf 66527500755045) (lf 66527500755045)) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1335429) (lf 1335429)) (node (lf 15637815465) (lf 1144039658134208517) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 9150621011627589025888) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404873) (lf 81370168950804) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403029131) (lf 3408249) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 1117005965339246620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 1022431474957811738) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 90170288537626) (lf 17114734831) (lf 17114734831))) (node (node (lf 1946329107) (lf 918829990421299246) (lf 1946329107) (lf 1946329107)) (node (lf 4228325415) (lf 9371972905825460846638) (lf 4228325415) (lf 4228325415)) (node (lf 103367511432038939215151174) (lf 1044959922079203408) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 8560118003799113007142) (lf 16577781975) (lf 16577781975))) (node (node (lf 104463940632718) (lf 1116994970222804997) (lf 104463940632718) (lf 104463940632718)) (node (lf 17114325179) (lf 9150593969139103825978) (lf 17114325179) (lf 17114325179)) (node (lf 123709823844560) (lf 891789698342109196) (lf 123709823844560) (lf 123709823844560)) (node (lf 3162391) (lf 990910678028714046) (lf 3162391) (lf 3162391)))) (node (node (node (lf 303109) (lf 3490135) (lf 303109) (lf 303109)) (node (lf 11879669925) (lf 1144046255673950320) (lf 11879669925) (lf 11879669925)) (node (lf 1663171) (lf 666609717308719116) (lf 1663171) (lf 1663171)) (node (lf 9150666052578913616040) (lf 8560136008302017871892) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13758505101) (lf 3473791) (lf 13758505101) (lf 13758505101)) (node (lf 1450129) (lf 1144039658134208540) (lf 1450129) (lf 1450129)) (node (lf 101553901350691461298454544) (lf 1022420480512458788) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192074449) (lf 11140382752) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1253401) (lf 1144009971319816197) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 7896125296833490157620) (lf 8120639513) (lf 8120639513)) (node (lf 1108004270018969750) (lf 7010402336126691033100) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1121531563521933496) (lf 846773493277622320) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11476983971) (lf 1144026464598868044) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 8265105227498765598796) (lf 13624713411) (lf 13624713411)) (node (lf 13134568226422340206660) (lf 7305586271203111387150) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3195173) (lf 14765555780) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335879) (lf 3391845) (lf 335879) (lf 335879)) (node (lf 1062952877965000868) (lf 837768490630152220) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 130306960662733) (lf 15234859020) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958115) (lf 14765162516) (lf 1958115) (lf 1958115))) (node (node (lf 3288473615) (lf 98965106622492) (lf 3288473615) (lf 3288473615)) (node (lf 837768498751226002) (lf 7527109347266800336942) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 132506252353681) (lf 1022420481317765168) (lf 132506252353681) (lf 132506252353681)) (node (lf 1666396739890462770) (lf 12751192096) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14564139161) (lf 1035926879268028468) (lf 14564139161) (lf 14564139161)) (node (lf 11584834534455803985946) (lf 8855446060660679245876) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 136904298930329) (lf 675616912067182604) (lf 136904298930329) (lf 136904298930329)) (node (lf 14093884494345342271550) (lf 7674701319752812838968) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8412526037914533249156) (lf 1144027563976278094) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 8486466157483194499150) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 96766553096206) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309873) (lf 127557308317776) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253509) (lf 3457387) (lf 1253509) (lf 1253509)) (node (lf 97318524510375) (lf 1080966172666970140) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929465414) (lf 124809334915092) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974509) (lf 103364159832086) (lf 1974509) (lf 1974509))) (node (node (lf 1543675923) (lf 126450682527749) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 9150512897748741242926) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728659) (lf 15235252284) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 6789194542823244169252) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025429) (lf 963872580610506757) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685107381) (lf 7896134307331279798330) (lf 12685107381) (lf 12685107381)) (node (lf 53332690001999) (lf 91268860657676) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293449) (lf 108864268189756) (lf 3293449) (lf 3293449))) (node (node (lf 3825541159) (lf 1117010364392734806) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489772093574) (lf 8486511197877514797142) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243881) (lf 972855591146553358) (lf 62129454243881) (lf 62129454243881)) (lf 3522875))))) (node (node (node (node (node (lf 548869) (lf 3359043) (lf 548869) (lf 548869)) (node (lf 3825606697) (lf 1080987064931844192) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 9150611998930776129622) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227497) (lf 675621310113693716) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1646737) (lf 3441009) (lf 1646737) (lf 1646737)) (node (lf 105015240155279) (lf 1008918473160097820) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405666967751) (lf 1022408384944848918) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211047) (lf 108861718052886) (lf 7584211047) (lf 7584211047))) (node (node (lf 10134659219) (lf 136347495137287) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 8855401021365870575662) (lf 134702591025317) (lf 134702591025317)) (node (lf 186922882973716) (lf 15235317828) (lf 186922882973716) (lf 186922882973716)) (node (lf 8523800679) (lf 103365099356196) (lf 8523800679) (lf 8523800679))) (node (node (lf 33537050976269) (lf 1026922976333217797) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228341807) (lf 9150512904345811009594) (lf 4228341807) (lf 4228341807)) (node (lf 1576329145255452750) (lf 101164465455116) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 3260685) (lf 972880879913992252) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3260753) (lf 1597575) (lf 1597575)) (node (lf 3959775267) (lf 1080990363332509798) (lf 3959775267) (lf 3959775267)) (node (lf 15638077641) (lf 8855473108646722584676) (lf 15638077641) (lf 15638077641)) (node (lf 132506789388489) (lf 990883187419037716) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 1369155862660448272) (lf 1080981565829988380) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 53331750412361) (lf 124805710135328) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911023) (lf 103364428267546) (lf 16040911023) (lf 16040911023))) (node (node (lf 810731505810817156) (lf 963865983540641799) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3422871575) (lf 9372062977818008420398) (lf 3422871575) (lf 3422871575)) (node (lf 119311441748167) (lf 1044959922616074328) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693419988264353848) (lf 104464745218086) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1297089471455658008) (lf 1144016568994218042) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 12685090993) (lf 9371972912422530613306) (lf 12685090993) (lf 12685090993)) (node (lf 123709823844560) (lf 120955675066380) (lf 123709823844560) (lf 123709823844560)) (node (lf 3326231) (lf 12751454270) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1613957) (lf 3342681) (lf 1613957) (lf 1613957)) (node (lf 12684976269) (lf 1144050653854679160) (lf 12684976269) (lf 12684976269)) (node (lf 12249124497688531386436) (lf 1022407284762116108) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909411) (lf 990899680093700116) (lf 909411) (lf 909411))) (node (node (lf 9961593105863934074886) (lf 117656804573189) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1466419) (lf 1144046255204073500) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 1022413883576811558) (lf 123709085573321) (lf 123709085573321)) (node (lf 1085498367919587504) (lf 972878680487821344) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214797333) (lf 918833285130780677) (lf 2214797333) (lf 2214797333)) (node (lf 12416622745) (lf 9371864822732938641460) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 78074720927756) (lf 8120901719) (lf 8120901719)) (node (lf 3113068) (lf 8560172052492199690288) (lf 3113068) (lf 3113068))) (node (node (lf 55528894275619) (lf 1026933971449659399) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 9371909871923351961676) (lf 1613893) (lf 1613893)) (node (lf 134705543946405) (lf 936826793187606542) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162407) (lf 972886377472131142) (lf 3162407) (lf 3162407)))) (node (node (node (lf 335889) (lf 3408231) (lf 335889) (lf 335889)) (node (lf 1433647) (lf 1026919677798285340) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 15234875406) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1663147) (lf 828744798566613014) (lf 1663147) (lf 1663147))) (node (node (lf 3288604689) (lf 112155286536197) (lf 3288604689) (lf 3288604689)) (node (lf 31339638464533) (lf 8486340039101441851438) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855446076609906933904) (lf 1022420481854636088) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023651) (lf 1044943972181000224) (lf 2023651) (lf 2023651))) (node (node (lf 1270030489893355530) (lf 1144013270325116980) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 855787295844221098) (lf 9371981916323250487348) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 9150593986187843141784) (lf 84671790792716) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 140204243271870) (lf 118759604551736) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 88859811084653856798556166) (lf 1026938369496236037) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768226848774) (lf 9150593980134220103758) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394310) (lf 8560136005003482988558) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522869) (lf 15571058792) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548871) (lf 3293509) (lf 548871) (lf 548871)) (node (lf 11879653543) (lf 1035953265466703877) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 9371981935014948159574) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642281) (lf 6936669407425293664276) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7379454317793767374980) (lf 3391859) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131404458746023) (lf 1117004865827602460) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532684431) (lf 1022435872735952918) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735143) (lf 118757322850326) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403111059) (lf 139646432673799) (lf 10403111059) (lf 10403111059)) (node (lf 6936804533563976614036) (lf 8486511175887282241582) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 124807858077766) (lf 1761367) (lf 1761367)) (node (lf 974951) (lf 11006623780) (lf 974951) (lf 974951))) (node (node (lf 12819062935) (lf 1035930177802911802) (lf 12819062935) (lf 12819062935)) (node (lf 12819325103) (lf 8486466146488078221370) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 103363488743436) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260687) (lf 1044938474623057980) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (node (lf 1532075) (lf 1117019159478976519) (lf 1532075) (lf 1532075)) (node (lf 13893214411) (lf 9372026978707803340900) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803273) (lf 96766955749396) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 42333143932939) (lf 3473789) (lf 42333143932939) (lf 42333143932939)) (node (lf 11879702697) (lf 1035951066443415580) (lf 11879702697) (lf 11879702697)) (node (lf 62128917192781) (lf 15234482208) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762097385646) (lf 118757591285786) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 98966248267908) (lf 1026916381612605486) (lf 98966248267908) (lf 98966248267908)) (node (lf 11437512781245633052694) (lf 8264979113515059462196) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 135804250415255) (lf 1859804) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775456441) (lf 114360350015526) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1335331) (lf 1035940071326973957) (lf 1335331) (lf 1335331)) (node (lf 12752224432) (lf 9150666026733141884986) (lf 12752224432) (lf 12752224432)) (node (lf 811043) (lf 127552744914956) (lf 811043) (lf 811043)) (node (lf 3522845) (lf 8560181070686570725444) (lf 3522845) (lf 3522845)))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (node (lf 12685025421) (lf 963865983540641820) (lf 12685025421) (lf 12685025421)) (node (lf 12249124497688531337228) (lf 1022421578413490188) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 811051) (lf 8560181044298291658772) (lf 811051) (lf 811051))) (node (node (lf 11745222795) (lf 131950321729543) (lf 11745222795) (lf 11745222795)) (node (lf 483379) (lf 7600869301964008489006) (lf 483379) (lf 483379)) (node (lf 132505178595473) (lf 1022425978204897318) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085497268139327664) (lf 936852081955274784) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5972959257) (lf 927840484519739399) (lf 5972959257) (lf 5972959257)) (node (lf 16711622825) (lf 9150512901047276126260) (lf 16711622825) (lf 16711622825)) (node (lf 103972048137830297584074776) (lf 6051198665889813790732) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 25502253116) (lf 8560226095687728234544) (lf 25502253116) (lf 25502253116))) (node (node (lf 88255274414891845003001860) (lf 1080977167783411717) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840311491) (lf 8855473095452583051340) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003056068993060733092) (lf 8560027918612425900046) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309867) (lf 13288325190) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79791760605869320014184452) (lf 3178857) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 1144013269854748700) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898083468) (lf 1022407285298987028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 925805) (lf 7674593214670058078230) (lf 925805) (lf 925805))) (node (node (lf 11879456911) (lf 113258757996572) (lf 11879456911) (lf 11879456911)) (node (lf 11363446580124630417428) (lf 7896125293534955274286) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 680003) (lf 1044959920468590648) (lf 680003) (lf 680003)) (node (lf 1859763) (lf 14496235552) (lf 1859763) (lf 1859763))) (node (node (lf 1532059) (lf 918836587491065914) (lf 1532059) (lf 1532059)) (node (lf 855786745484361882) (lf 7896125300132025040954) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14765670602) (lf 936825693675978764) (lf 14765670602) (lf 14765670602)) (node (lf 3482023) (lf 7305766440476973973564) (lf 3482023) (lf 3482023))) (node (node (lf 8486285992611741450374) (lf 1035945571099918422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211393151171) (lf 9371972923417646891086) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870067985174806694) (lf 104463134605326) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227961)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 1117018059967332357) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 8486529217773582450784) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404901) (lf 846758097832902676) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5033271307) (lf 3539315) (lf 5033271307) (lf 5033271307)) (node (lf 8781442908838841073806) (lf 1026933971449659420) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074416656526) (lf 1022418280818081818) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8523735087) (lf 127553416003606) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161240211) (lf 837765197128482862) (lf 14161240211) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 8486529190285791756334) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641470487) (lf 1022435876628267088) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130775) (lf 96768163708966) (lf 16712130775) (lf 16712130775))) (node (node (lf 12751945878) (lf 1080966174076698682) (lf 12751945878) (lf 12751945878)) (node (lf 17114325167) (lf 8412724206189379584058) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457250336) (lf 990899679556829196) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277077) (lf 882809986878046270) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 1117024657909678192) (lf 11745452171) (lf 11745452171)) (node (lf 13893198019) (lf 9372063008604333998182) (lf 13893198019) (lf 13893198019)) (node (lf 8855486620552901755048) (lf 7674692292762348781588) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887797105876965343236) (lf 3383707) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 132503030849681) (lf 1035953265466703900) (lf 132503030849681) (lf 132503030849681)) (node (lf 62128917192721) (lf 1022408385884373028) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510992432) (lf 127553684439066) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14429659287) (lf 1080959577141149742) (lf 14429659287) (lf 14429659287)) (node (lf 3825639449) (lf 9150422829054728552500) (lf 3825639449) (lf 3825639449)) (node (lf 972895731106496662) (lf 15571116136) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136905641107641) (lf 127554489745446) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3422904355) (lf 1117004866834595916) (lf 3422904355) (lf 3422904355)) (node (lf 4765294659) (lf 8412643151291691417676) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 81373390077966) (lf 1859747) (lf 1859747)) (node (lf 3277089) (lf 118760409858116) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3440993) (lf 1630343) (lf 1630343)) (node (lf 15906349221) (lf 1080959575597105180) (lf 15906349221) (lf 15906349221)) (node (lf 121509793849485) (lf 124809334849548) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941731) (lf 972858889681436692) (lf 1941731) (lf 1941731))) (node (node (lf 1187857) (lf 98959536390149) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 8855247898978539700270) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 1044959919260631078) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 1044938474622779424) (lf 811091) (lf 811091))) (node (node (lf 14563877015) (lf 1026919680013271092) (lf 14563877015) (lf 14563877015)) (node (lf 34638710399003) (lf 8855401024664405458996) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043081) (lf 990873291277369356) (lf 136903762043081) (lf 136903762043081)) (node (lf 1720444884563640382) (lf 11811930160) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12148088997) (lf 1117005965339246599) (lf 12148088997) (lf 12148088997)) (node (lf 1026930679425286276) (lf 9372026965513663807564) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798918) (lf 91268994875406) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211569) (lf 120960238469200) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384583) (lf 3342697) (lf 1384583) (lf 1384583)) (node (lf 34637770711055) (lf 1008908577555300380) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784527) (lf 1022425976996937748) (lf 52232238784527) (lf 52232238784527)) (node (lf 893005) (lf 7674674279463350894614) (lf 893005) (lf 893005))) (node (node (lf 14027202705) (lf 123154362794012) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740197) (lf 7896134300734210031662) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134467) (lf 1022431477239513148) (lf 14430134467) (lf 14430134467)) (node (lf 16712114357) (lf 15570108448) (lf 16712114357) (lf 16712114357))) (node (node (lf 18143888236557) (lf 927843786745823290) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094124061) (lf 8855355991966666555450) (lf 4094124061) (lf 4094124061)) (node (lf 14094516378) (lf 7231862344203410636812) (lf 14094516378) (lf 14094516378)) (node (lf 3211529) (lf 990899682778054716) (lf 3211529) (lf 3211529))) (node (node (lf 1384489) (lf 1117010363385823237) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 9372026966613175435342) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498697) (lf 107761669537806) (lf 57731273498697) (lf 57731273498697)) (lf 3440955)))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 15637881001) (lf 1144039658604183652) (lf 15637881001) (lf 15637881001)) (node (lf 14027399365) (lf 9371981940512506298464) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404841) (lf 9932374036) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476770955) (lf 3424633) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 1144027563506122780) (lf 1450033) (lf 1450033)) (node (lf 44535523156041) (lf 1022435873004388378) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194319) (lf 91269800181786) (lf 16175194319) (lf 16175194319))) (node (node (lf 1946361877) (lf 927837189676056622) (lf 1946361877) (lf 1946361877)) (node (lf 4228325399) (lf 8855473078959908634670) (lf 4228325399) (lf 4228325399)) (node (lf 103367511432038939215151126) (lf 13959454800) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 101166210285606) (lf 2039929) (lf 2039929))) (node (node (lf 53328528777241) (lf 1116994971095728186) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325167) (lf 9371954898024021098554) (lf 17114325167) (lf 17114325167)) (node (lf 123709823844560) (lf 108861046964236) (lf 123709823844560) (lf 123709823844560)) (node (lf 3211543) (lf 972881979425620030) (lf 3211543) (lf 3211543)))) (node (node (node (lf 565253) (lf 3178841) (lf 565253) (lf 565253)) (node (lf 12685025451) (lf 1144046255808168048) (lf 12685025451) (lf 12685025451)) (node (lf 1663115) (lf 1022398488668962828) (lf 1663115) (lf 1663115)) (node (lf 909421) (lf 103364025614356) (lf 909421) (lf 909421))) (node (node (lf 918813498284261508) (lf 3506559) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1974449) (lf 1080990361923141660) (lf 1974449) (lf 1974449)) (node (lf 114912858317001) (lf 1022431475628900388) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507191877809) (lf 846773490995822624) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677910037) (lf 1144009971790233646) (lf 1677910037) (lf 1677910037)) (node (lf 66524279119913) (lf 8412634130898297126964) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108003719927611542) (lf 7305550241306580729868) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1121531563521802424) (lf 103365904662576) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013854883) (lf 963883575726948357) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 8412679180088710447180) (lf 14161584323) (lf 14161584323)) (node (lf 13134568226422340206628) (lf 990874390923231246) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3227941) (lf 13154107460) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598023) (lf 3424613) (lf 598023) (lf 598023)) (node (lf 1062946280492531852) (lf 918833285130780700) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 121510062301325) (lf 1022420479036063758) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958091) (lf 9932881940) (lf 1958091) (lf 1958091))) (node (node (lf 5435957263) (lf 102258473926661) (lf 5435957263) (lf 5435957263)) (node (lf 1482805) (lf 7600896323561772761134) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906966728) (lf 124809335144496) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2023669) (lf 891820483057057824) (lf 2023669) (lf 2023669))) (node (node (lf 972878684850667668) (lf 1080962875541815348) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11584825526706189451290) (lf 9371954894725486215220) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1117015867454570696) (lf 82472767504396) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17114775790) (lf 107764488110136) (lf 17114775790) (lf 17114775790))) (node (node (lf 1368103) (lf 1144027564110495822) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 8855401038958056620110) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777063) (lf 7674674275065304383502) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375413) (lf 14765719640) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1384581) (lf 3539307) (lf 1384581) (lf 1384581)) (node (lf 97318524510351) (lf 1116994970222805020) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364581849158054887438) (lf 124804502634516) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906676941) (lf 7674701301061115166742) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 126452897726492) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447589) (lf 9371873826633658515502) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973368901) (lf 1022431477373730878) (lf 5973368901) (lf 5973368901)) (node (lf 8523817079) (lf 7674638258362913259556) (lf 8523817079) (lf 8523817079))) (node (node (lf 33537051025421) (lf 963872580610506759) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548475) (lf 8265069188806141919290) (lf 1548475) (lf 1548475)) (node (lf 69825498701911) (lf 7674638245168773726220) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326217) (lf 7969930291925018607676) (lf 3326217) (lf 3326217))) (node (node (lf 7046766631) (lf 1144031961552699397) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489704943750) (lf 8855446079352376918102) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755017) (lf 118756785979406) (lf 66527500755017) (lf 66527500755017)) (lf 3195197))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 90119) (lf 90119)) (node (lf 7046832169) (lf 1117015860944044039) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 9371972927815693402198) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738633) (lf 6789077440436839301140) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1384601) (lf 3457393) (lf 1384601) (lf 1384601)) (node (lf 131403519221903) (lf 1026932871938015260) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858267791) (lf 1022420479572934678) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751535) (lf 990906277297782806) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403094675) (lf 136348502523932) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 9150548926545760272430) (lf 134702591025301) (lf 134702591025301)) (node (lf 1531272257321074708) (lf 1022431477910601798) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 8523800663) (lf 8560181053094384680996) (lf 8523800663) (lf 8523800663))) (node (node (lf 10478020867438799962132) (lf 1026922978548154426) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8523341883) (lf 9371873833230728282170) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 7010609501709550452748) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 118759872987196) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3342673) (lf 1204363) (lf 1204363)) (node (lf 10994520702000933650442) (lf 1080990363466727526) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15638143177) (lf 9150621013826612281444) (lf 15638143177) (lf 15638143177)) (node (lf 132506789388457) (lf 91269397528596) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (node (lf 1450159) (lf 1117010363385823260) (lf 1450159) (lf 1450159)) (node (lf 62128917192783) (lf 124807186710560) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718415) (lf 891797394923503642) (lf 17114718415) (lf 17114718415))) (node (node (lf 83572884127876) (lf 963865986829303854) (lf 83572884127876) (lf 83572884127876)) (node (lf 4228177943) (lf 7527109350565335220276) (lf 4228177943) (lf 4228177943)) (node (lf 119311441748119) (lf 14496325720) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543862660726840) (lf 990900780813303846) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1297089471455658000) (lf 927853678659469317) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 104466222612656) (lf 8855473085556978401338) (lf 104466222612656) (lf 104466222612656)) (node (lf 827491) (lf 1044956069225103372) (lf 827491) (lf 827491)) (node (lf 3162395) (lf 127556100358206) (lf 3162395) (lf 3162395)))) (node (node (node (lf 122887) (lf 3162463) (lf 122887) (lf 122887)) (node (lf 12685025445) (lf 810743593928343580) (lf 12685025445) (lf 12685025445)) (node (lf 12248998395249496195084) (lf 1022408384273760268) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 909387) (lf 882786897133862932) (lf 909387) (lf 909387))) (node (node (lf 11745239183) (lf 125353386082309) (lf 11745239183) (lf 11745239183)) (node (lf 434227) (lf 1144050653250650140) (lf 434227) (lf 434227)) (node (lf 132505178595529) (lf 1022418281623388198) (lf 132505178595529) (lf 132505178595529)) (node (lf 8892402629997261095088) (lf 120958627545120) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825410069) (lf 918833288956182580) (lf 3825410069) (lf 3825410069)) (node (lf 16711622837) (lf 7896134304032744914996) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 5534689831825006821388) (lf 5973401625) (lf 5973401625)) (node (lf 25502253116) (lf 107763951239216) (lf 25502253116) (lf 25502253116))) (node (node (lf 55528894308389) (lf 1035941170838618117) (lf 55528894308389) (lf 55528894308389)) (node (lf 5167980613) (lf 9150593979034708475980) (lf 5167980613) (lf 5167980613)) (node (lf 9003074085041039229124) (lf 972855590743441422) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309863) (lf 118760544075846) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598033) (lf 3424615) (lf 598033) (lf 598033)) (node (lf 26941189349415) (lf 1035926877187244060) (lf 26941189349415) (lf 26941189349415)) (node (lf 8117504253868195217548) (lf 1022401787740766228) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1071986468854513834) (lf 120956345647126) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 5436088337) (lf 112159112134684) (lf 5436088337) (lf 5436088337)) (node (lf 33538661720085) (lf 8855274920576303972398) (lf 33538661720085) (lf 33538661720085)) (node (lf 8855446076609772716176) (lf 1022425979412856888) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023635) (lf 13288128544) (lf 2023635) (lf 2023635))) (node (node (lf 1269907) (lf 1144013269854748679) (lf 1269907) (lf 1269907)) (node (lf 855787295844221082) (lf 9372026952319524274228) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1117015867454455960) (lf 792710503452639244) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3162371) (lf 120958627856440) (lf 3162371) (lf 3162371))) (node (node (lf 96218610196643) (lf 1026938369496236039) (lf 96218610196643) (lf 96218610196643)) (node (lf 118211393167559) (lf 9371954909019137376334) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266394278) (lf 103363622961166) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408183) (lf 15570108510) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 155659) (lf 155659)) (node (lf 12416524455) (lf 1035953267547095140) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 9150666042126304673878) (lf 5973352521) (lf 5973352521)) (node (lf 108807456308923179341512744) (lf 990876590349172756) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1006739467) (lf 3424627) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 1144026463994478620) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071971074416656582) (lf 124804636852246) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7449927759) (lf 120956346155030) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013723795) (lf 139647037456412) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 8855446057362144362542) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775721031) (lf 1044959921408114758) (lf 52232775721031) (lf 52232775721031)) (node (lf 974935) (lf 127554355527716) (lf 974935) (lf 974935))) (node (node (lf 12819062927) (lf 1035930175722176519) (lf 12819062927) (lf 12819062927)) (node (lf 1564859) (lf 8855401027962940342330) (lf 1564859) (lf 1564859)) (node (lf 53332287299617) (lf 990896381021896716) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326223) (lf 12617236540) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3473749) (lf 1597587) (lf 1597587)) (node (lf 1400971) (lf 1144040757645852677) (lf 1400971) (lf 1400971)) (node (lf 13758980291) (lf 9372063007504822370404) (lf 13758980291) (lf 13758980291)) (node (lf 136905372803241) (lf 7969822183543728963604) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 42333143965709) (lf 3506557) (lf 42333143965709) (lf 42333143965709)) (node (lf 132503030849705) (lf 1080987063388209180) (lf 132503030849705) (lf 132503030849705)) (node (lf 53331750395921) (lf 127558583386144) (lf 53331750395921) (lf 53331750395921)) (node (lf 1974385) (lf 120956614590490) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 1035923578652311557) (lf 1237015) (lf 1237015)) (node (lf 11437512784544167936022) (lf 8412553066105004310580) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 118211661586583) (lf 127558583386206) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775325369) (lf 118758396592166) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2617548835) (lf 1080976069681348684) (lf 2617548835) (lf 2617548835)) (node (lf 12752191664) (lf 9372026955618059157562) (lf 12752191664) (lf 12752191664)) (node (lf 1876195) (lf 7969660050658608447502) (lf 1876195) (lf 1876195)) (node (lf 3178785) (lf 108864805060676) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1171591) (lf 3342687) (lf 1171591) (lf 1171591)) (node (lf 15906349233) (lf 1008901980485435420) (lf 15906349233) (lf 15906349233)) (node (lf 121510062301387) (lf 1022425976460066828) (lf 121510062301387) (lf 121510062301387)) (node (lf 614443) (lf 108861583835156) (lf 614443) (lf 614443))) (node (node (lf 13892706443) (lf 139647037456389) (lf 13892706443) (lf 13892706443)) (node (lf 417827) (lf 7896017207143898185774) (lf 417827) (lf 417827)) (node (lf 123709085556937) (lf 936839988602601510) (lf 123709085556937) (lf 123709085556937)) (node (lf 974947) (lf 972880879511109664) (lf 974947) (lf 974947))) (node (node (lf 5973155865) (lf 963869282075574277) (lf 5973155865) (lf 5973155865)) (node (lf 16711622809) (lf 9371873829932193398836) (lf 16711622809) (lf 16711622809)) (node (lf 123709622509769) (lf 6936642381429482881036) (lf 123709622509769) (lf 123709622509769)) (node (lf 25502253116) (lf 114361021104176) (lf 25502253116) (lf 25502253116))) (node (node (lf 12148056227) (lf 1080977169192976462) (lf 12148056227) (lf 12148056227)) (node (lf 125907840344261) (lf 9150621000632472748108) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 90169483231246) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408175) (lf 127556637229126) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (node (lf 26941189316623) (lf 918836583665713180) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 1022408384810631188) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 8560036930209727168534) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940559) (lf 117653515763717) (lf 14026940559) (lf 14026940559)) (node (lf 11363464594523139899412) (lf 8412634127599762243630) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 679955) (lf 15235219512) (lf 679955) (lf 679955)) (node (lf 1728691) (lf 14764720160) (lf 1728691) (lf 1728691))) (node (node (lf 12550627475) (lf 918836583665713159) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 8265060181606887161914) (lf 1548349) (lf 1548349)) (node (lf 14765670554) (lf 120955674558476) (lf 14765670554) (lf 14765670554)) (node (lf 3514795) (lf 7674701321951836094524) (lf 3514795) (lf 3514795))) (node (node (lf 1035920284480454790) (lf 1080981565829988357) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127007486173379) (lf 8855473096552094679118) (lf 127007486173379) (lf 127007486173379)) (node (lf 1908841) (lf 7305793436785970806798) (lf 1908841) (lf 1908841)) (lf 3277113)))) (node (node (node (node (lf 1138821) (lf 3375437) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 1117018060839911524) (lf 15637749925) (lf 15637749925)) (node (lf 14027399367) (lf 9371972933313251541088) (lf 14027399367) (lf 14027399367)) (node (lf 136904835916005) (lf 855765297221861396) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1812062219) (lf 3252619) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715651726) (lf 1035941170838618140) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074416623758) (lf 1022420479841370138) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7449731119) (lf 846761396367786010) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 837765192095219719) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 8855464071760653877294) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641372183) (lf 120960238510160) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783975) (lf 7231952430489609371686) (lf 17114783975) (lf 17114783975))) (node (node (lf 12751945870) (lf 1080966172666970119) (lf 12751945870) (lf 12751945870)) (node (lf 2089151) (lf 8486511182484352008250) (lf 2089151) (lf 2089151)) (node (lf 1585320401054597152) (lf 107761535320076) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293461) (lf 891817186132803646) (lf 3293461) (lf 3293461)))) (node (node (node (lf 106501) (lf 3424599) (lf 106501) (lf 106501)) (node (lf 12550758563) (lf 1117024658043895920) (lf 12550758563) (lf 12550758563)) (node (lf 1695947) (lf 9372063014101892137072) (lf 1695947) (lf 1695947)) (node (lf 9150634525732254580904) (lf 990895282047123476) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9887797112474236461060) (lf 3408255) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1450153) (lf 1080989262411497500) (lf 1450153) (lf 1450153)) (node (lf 101553310987325458780586000) (lf 1022413883442593828) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 111225344864161882050265136) (lf 11006148640) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14429642899) (lf 1116988373152940037) (lf 14429642899) (lf 14429642899)) (node (lf 8120639541) (lf 9371783757939645825076) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270019068054) (lf 639588115048153100) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136904835801273) (lf 8560118009296671146032) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11208532131) (lf 1144026463994478597) (lf 11208532131) (lf 11208532131)) (node (lf 97322144410151951708749891) (lf 9150512914241415659596) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1876069) (lf 675618011578810382) (lf 1876069) (lf 1876069)) (node (lf 3326241) (lf 120959433162820) (lf 3326241) (lf 3326241)))) (node (node (node (lf 139271) (lf 3490145) (lf 139271) (lf 139271)) (node (lf 15906349197) (lf 1116988373152940060) (lf 15906349197) (lf 15906349197)) (node (lf 121510062301381) (lf 124803965763596) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941707) (lf 118757188632596) (lf 1941707) (lf 1941707))) (node (node (lf 1140973581) (lf 98964972404764) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 9150395804158429397038) (lf 12550824099) (lf 12550824099)) (node (lf 132505178579089) (lf 15235072038) (lf 132505178579089) (lf 132505178579089)) (node (lf 811059) (lf 12616957984) (lf 811059) (lf 811059))) (node (node (lf 12416393365) (lf 1026919677798285319) (lf 12416393365) (lf 12416393365)) (node (lf 11584834534455804051498) (lf 9150548929844295155764) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 136903762043033) (lf 666609716973174796) (lf 136903762043033) (lf 136903762043033)) (node (lf 1720444884563509310) (lf 127555160834096) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 15369314469) (lf 1117005966346223694) (lf 15369314469) (lf 15369314469)) (node (lf 1026932878448541828) (lf 9372062994310682837068) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798886) (lf 7674638246268285353998) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244337) (lf 14765654096) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1646727) (lf 3359083) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169894) (lf 1026922976333217820) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 43435743043599) (lf 1022431474555158548) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177957) (lf 101165136543766) (lf 16175177957) (lf 16175177957))) (node (node (lf 936845489248256140) (lf 125351036682245) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101716973740181) (lf 8265069182209072152622) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 1044959920737026108) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 6789149506826970382372) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537319477275) (lf 927843783054671879) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094074909) (lf 9150503897146556252218) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 990882087370522636) (lf 15101305037) (lf 15101305037)) (node (lf 3227913) (lf 107764756545596) (lf 3227913) (lf 3227913))) (node (node (lf 2751782949) (lf 1117010364258517078) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 9372062995410194464846) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642343) (lf 108861181181966) (lf 66528037642343) (lf 66528037642343)) (lf 3473723)))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 1138823) (lf 1138823)) (node (lf 8560118009301034123428) (lf 1144039658134208519) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564270277) (lf 9150666047623862812768) (lf 14564270277) (lf 14564270277)) (node (lf 136904835915977) (lf 7231862348601457147924) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688745) (lf 1008923970718318620) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750412365) (lf 1044959918455324698) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194287) (lf 96767358402586) (lf 16175194287) (lf 16175194287))) (node (node (lf 3557007381) (lf 927837189810274350) (lf 3557007381) (lf 3557007381)) (node (lf 3825524759) (lf 9371981913024715604014) (lf 3825524759) (lf 3825524759)) (node (lf 103367511405016791359471638) (lf 15235416144) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 66527500640313) (lf 103365233573926) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 53328528777233) (lf 1116994971229945914) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819341497) (lf 8486529196882861523002) (lf 12819341497) (lf 12819341497)) (node (lf 15101296856) (lf 114358605185036) (lf 15101296856) (lf 15101296856)) (node (lf 3227927) (lf 118760007204926) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1155205) (lf 3211609) (lf 1155205) (lf 1155205)) (node (lf 11879669901) (lf 1144050653250650117) (lf 11879669901) (lf 11879669901)) (node (lf 1679437) (lf 1022399588180606988) (lf 1679437) (lf 1679437)) (node (lf 893027) (lf 7231979442191768993812) (lf 893027) (lf 893027))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 1117019159478976540) (lf 16174686353) (lf 16174686353)) (node (lf 123709085573325) (lf 972867686110003236) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057660081) (lf 936845484885409824) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214797335) (lf 1144009971924451374) (lf 2214797335) (lf 2214797335)) (node (lf 66524279119897) (lf 8486421107193269551156) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777753) (lf 7969633027961332547596) (lf 1777753) (lf 1777753)) (node (lf 9187586568371679461560) (lf 104465416306736) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013887651) (lf 963883579015348302) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 8486466156383682871372) (lf 13624729795) (lf 13624729795)) (node (lf 13134568224772871192612) (lf 675618015739559950) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3260709) (lf 127556503011396) (lf 3260709) (lf 3260709)))) (node (node (node (lf 204805) (lf 3457381) (lf 204805) (lf 204805)) (node (lf 1062952877965000844) (lf 927840484519739420) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 130306155323533) (lf 936826794463068174) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958059) (lf 127553281785876) (lf 1958059) (lf 1958059))) (node (node (lf 2214731789) (lf 102263507337244) (lf 2214731789) (lf 2214731789)) (node (lf 29140480991253) (lf 7896044228741662457902) (lf 29140480991253) (lf 29140480991253)) (node (lf 8265082710607389065360) (lf 1044959919931719728) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007267) (lf 1044942872669356064) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 1116991672560844852) (lf 1269787) (lf 1269787)) (node (lf 11584834533905444192282) (lf 8486529193584326639668) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1008925627905540248) (lf 693631310576697356) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 140204243271870) (lf 891813887597920312) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6912548903) (lf 1008923970718318597) (lf 6912548903) (lf 6912548903)) (node (lf 98530627489893313900199942) (lf 9150548944137946316878) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608413863) (lf 8560117990604973473806) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391797) (lf 14496284760) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1646725) (lf 3285391) (lf 1646725) (lf 1646725)) (node (lf 105015240155303) (lf 1144016568389681180) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644899552838074382) (lf 1044959918052671508) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941733) (lf 107762206408726) (lf 1941733) (lf 1941733))) (node (node (lf 3422724115) (lf 131950321729564) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447573) (lf 8265105211006091182126) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973368853) (lf 972881979761164350) (lf 5973368853) (lf 5973368853)) (node (lf 8121147495) (lf 8560081973902582349860) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888187405) (lf 963872583899070522) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107381) (lf 8412643141396086767674) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701903) (lf 990888684440387596) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178765) (lf 936852082894962748) (lf 3178765) (lf 3178765))) (node (node (lf 3288670245) (lf 1144031962022789206) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 9150593984532266614870) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 14765113358) (lf 66527500754985) (lf 66527500754985)) (lf 3244349))))))
set_option maxRecDepth 524288 in
private def p39123 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x210644b8840a2671ebc3c3c8a10f0d44c60d1912f908244b644b87b2a257440c3fb512991461e02893c4230e7144961c183aea2470f1428151219052141288fc7bb0ee91f9e80487e6a237446c3bb511d9082446e44b8822a2330e9436247bd912e1ef2510ca1d1442023288bc0ef011944560ad808ca2270b0c160808ca2230aac34f8296a21f13cc1e083f4a21b08ac019510b8e2e1a843af5109870e215a112c225039120de44f8836a20f03d404647fb90061fea882c2a70525440e4448868a20315047ef5091870e4242459c8b30fe21d543698356a1ff20cc45250fd8aea1b9c3b250fb9152214a87cc3dd1a25424e2d49092a1ef1c143468752a1eb0f742ea50f38982124a878c42d08c942be210808c9fdf17bc361423984720dac7f782d7215d43be3d787a791421e9a7f5c7b50ef31de403642398cca08dc11c8fea8fdb225c3f650ed864a09e2875c5df0c6d43a633c86c2a1cf1a1c3a950e58d3e1b2243dc87b0ca1438e34d875ca1c319ec21b90c2a1bf1c643ae50ab8dde0b5c16c90ab0ae91dae3b588a6a1bb128435c47718ee222943a350db84660e341b450d98466199a86bc0d1092943068608836a1ab1ba43b250d3847205c41b547598d261d62868c69b0ec5433e34e906a90af1c243ab476f8ede215a3f7c06d0fde0d02866c687204115862a0851c8abb15740448560a1970e443b050c982da3fea863c29d0d7114ee0f3829a8a6b14ec3738534a18b1a54384838b0ea9430e34e8666a183227c45c4439887210d401950bf86a20ec285ec7450eda42ee382868d0ea917662d485d8a17310b484a50b78422082c2e450b58b6216d40f648778ee221dc32850b38e9a42c632888a5116a21da857c2d9215b10f4855c43b006542a6219842f0065429e2f885d6a14b219c45c50a38b6616d401950a1871e0db284fc7070b021d4a84ec8ad1033222440c509b8d6a426645388a91105425e7f88880a12b1a0483547f38d0e1d523e7cedb1c8605fc6c9476da10a22ca23bc5a90fe61fdc3b5876d0f9e219443d82790bb211dc3284867913e219a43cc8790ca1424e1ee85d8907321a44448838a1230b341ab508f84460b341af508d89d6146a845c4f30ad9422624d86b2a10f13cc29e5085916a2292841c8890fa14206111838904f21d6c3e88889117541fe02981eb0d4a41423f7c7ef0ef321fc3bc507d87720fda18bc043041606dc0ed430d861a1b8c18b427f80a6083413f81eaa0f7051407e8121034a41e63c8907791461ec283ac4f30add042e06f81a08213042c08486f0a0e70b441b2507180821bd4096506f8dd21bbc299505d8082055c0464ee58bbe106c82e45e18b62178433343bf80aa0efc21683f49dbf0834105825a9dbb3b7477284011dbd3b76203840d1db941b620a841708c941ae1168666a0d31a8c2168666a0bb014c82e506780a6083c0464125820e0492832c10702ae0492831c0bd20c308a4340905f8862199a82ec1ef00620fe282dc0550836023282ccef50d623ba282bc03f20ab041c1818124a0a702f4340825a8f77228c3dd504d80a64132828c20b00a606dc0f7504f84fe412a826c1ef00360232825c053041a07c2000c011000e000403683df0ee6203e450880ea0931c4482344cf899e0232823c6a9072a1d7a822c34d069e0232821c4250119410638384eb207f40fc3a688a50ee21fc444583570c9a1b6a81fc63f0c861b6c1ab888f113e1fd281ac16d20670e3c8124c09820a04aa5f7c0810abd2c7627585410a35138e55e8c3309c60e0c3848b1d181215f43ab88b30ee222941c7902d174d2c766198b1d09c52f363558498963b13cc1c18587071e0e4c5d38b1d0d2a088c81d815f1ffa15d45f784311799400e0b3816b00653fb62798ffd0aea289e21d83f6906722d43f844e3957a161c6198a27144a20cc0af816702d605b45d384e3206a3fb4801857d181240cc58e903d87121a54111903b859a1c241af9039a0161d52819c0d10d56125424c841707da00cc2da82310cce0a5c22d82b109cd400e55e9003106540c6459877120613fb67f69032a06b2af44198bef0afe400e0b68ba702be0dd48015033870e3e825e6c4dd179a127c2bf8fd8a04f404c2c844e38b0e10c421b856b179a2fbc2bf849f1faa137626e808509c520ce8198771106622cc81390350aea10dc5f790378d26408281ad02709d213cc60487070a821d4c28e86930d2a04bc5f78b1d01a2066a819d025174e40c6452902ca05f127c2158448a05b0dd43a4502b86da199411b82391fd33fa42ba502987da00ca2cac49f0b29409e2bf857d17de3ff46045025845a0df41b45003870e400a811c3890d2a088c3ac900b06b540863848752a03f0b4418a501d832a0a140c9501b8a82164280cc5af0b8d405e1a38310a02b107c39c50139fe221423a5c74b0c860d5a808c3cd0065403e279900d886e15b2803c4370ae9400e8038771114a400c3f9876b116e1d6431e8746a01722dc804c8a90fe5401e3f888b306b21b4c3ab500585920d5a801c35b2003190c3a34fff884218e240fc7871142207a7fec4371ff713cc2ba4879915221e27fcc6750e8d3fde1cb87629feb0b341ae4ff38772105437983d49fe322d44594fef8ae61bbc1b54fed8afa15b42798c089fd715cc7f4c4f909f600ca319c3bf07f918c6318808b0c65) (ReplayFast.packedGroup 6 0x79602581e487c301341f043e3809a0f8a1efc04d07bd0f9602683e48baf16a42eb482b915220aa42dc8a910b51f2645a87c8876f22d41db4859916a218a3dfc87f0f7d1e1643f87848fb321fc3ec478d90fe1e32412c87f1049204e43f88129023225c438480b912e202a3cfc8970f3d1e4e44b87929007225c40847e590061f923d6c8030f5920ee42c883a90632164418481b90b2206a3d5c8590f5521d6444887a90e72224443485d913e22723f0c89f0fc120b644f882c909f227c42e48019002213a426c80110e921164008844904f20044134815900220523bec84d0ef9211e42688728fb721343ed47c7909a1f1a3e0c84d0f81202645188088ffb228c3fe42279142089a3b3c8a10ecd201645088468f8b22843e246db912a1b6a3e6c8930db51f2e44886da8f93222c36d465190fa19421dbc805076d089e3e482268efb1f34113477b8f96089a036c77d00d91dd63bd806c8ee71dd403647698ee601b200ac769002947061e48673089602ac13081c30b7d429e34285a9214d16f62d385bc8b7f169c2df4a2780aa289a240c0550901405633d9014a34f16cc8d3515d8b6245728cfc4c1233d465633c9194a21f015488751bf8452444283fc20b20fd42de2d790b6a0fb015483e509f8d26427a832c04120c93b961088ee4824b0104092505782ae415a0f5c05303d507b602981ec83df014c0f741f380a607ca1fcc05507f10ff602a83fc87ef01541fb43f580aa0fd21fdc05507f518ce02a863283e3014c0f840bd807e02f20e0c5b503810f0e2d983c28257010409541278082049a069c04f01a517b62d885ec98130104604413980a204e2094c041025104b6020812c8b9316bc2e445cd8b5e17322f5c5b10bd517a62d885e88bcf16c42f345e58b6217920edc04303b50f4e02283d287a301141e843d7808a0f5a1eac04507a90f6602283d88b9716bc2e545cf8b5e173a8abc67722ad45ce33d9172a16b014c85a4ff3808a3fca8dec4370ccd1d9e3b38014a37702943334e6183c617dc79a43c187f216cc1e086f09ab7356c70281791cc113de27a84f7006546e634685d6a36f08a407780f3052a414412e44818902289a8dac04f00a60a528d9c6f30c461ce23a1c7432363015429a51af8b6a198c0ed825ca02b0afc8be4ded9bda09bc79245c78de640542e351ad9d3e05d46c051ab8e2a14dc370873ca35304d42ab91a88e871c5429a87430a6d46a638a85350a6e105c3a1c3c107ed1d063a086dd0e8539068a285a49b1f363c720817f1db1469e20c841f078545162ac91449ac705cc0bf8d62a347156c2d1519f8d3a10b424a519b8ab2168a8cac69d09821b228bec69d099a1b223f4c69d0c5a131c361406fa2e60104021916f00dd1f462d486910e1a46a2037d19b008a455c8d187d10fd201bc4888955128625943388869844621a2037c7d1234601ba434c389233d01be3f4919b008a455c037892b130e287415e916107121a548bf85ef200a283c3fb85a90e0a222443491a880df1fa48cd803f00de006c021807d0ce207ac8c5917d122a24f449882bd04ba0e1c34682211d2d45f68cd917d070a0e2c4d1517d80de01f400d81eb2316466c01f804322f943ee2cb88a7a1f6229a3e8d19b234601148ab806f003601f41c181eb2316465448889551286256c2d3867104460b341ab81e30e1a1a443fb847711121f444a55195a346469a3e8c7d110d21a7413b91950bad469e037807d003607ac8c58383233601148ab91a71256261c5079005057a16a40f1870d0d221fdc8b088890bde21a42eb51a7858e0e0c8cd803f008619c48d38915057a097411087f0a34f01bc03e801b03d6462c1c1919b007e010c8d2917da2fa0af412e82210d2a19c474b91a6a353078c2eb51a7a17a26328d2c71121c5468e01f804306de468615e8262a33f1a5474b519d8dc2149c39e517d808a455c8be8a1ca337010c01f9196a33319c43a3518b8b62462a8cbc2bd045a09723f4c71122c50cae3fa889f0fd20caa8cac5ef053a1b128c9cf051c7a0b947ac519182f2324a8c7c69d0992125a802c2232009463670e81791ae5462e30c871322b9462611e8666a30f077414e8276a30b38748c1cd7302f23a628c0c69d09921b228bfc619210b1a643624e978e8e22ce84288b2903b222440e4d699ac235a40bc8e969ac305cc0bf8d60a2fb19c44d1893d044645ee16487f186ae1dc63b887f0a2f31494378517785b61bc28bac223070a0d5a8b9c03f00860aac114825ca2e31f74174516f868e45b61c0830ca2d7197c36451698b7234d28b3c1f719a945060369141016d459634e84c90d85458e34d875ea2c300fc02186c50cbe09728afc2bd0d893c5e15e825c9def010c0228ef71e3616e478b515d8d32179a8adc7150aa21ce28acc69f05661b128abc5af0de6188c2e35155868e0c4a42fc88910bd030e02380c2a2a71ed40d451518d1a17523bbc8970eee01b23dbc827034620043db511ba23601b288fc06d223e07228a7c747229b217444f88aaa297054c04651498a560662897c1a9225e15328a3c83d0f3722843cd51458ab60232446c8a9111a1b6a8a1c1a3225b44b43cf479191461e428a0d1290ee944fe3d981aaa27b03ec098507783421e0683b8780a277156c89cc4db011944de44f87e8911f227c44786da8fbf22a43ef51358f16)) (q (ReplayFast.packedGroup 6 0x4d6e0e8867f0b914d660a9820f06a14d5e01b80e30ed14d560bf80b6a6a70c0c09453518e6e109c31b85cf26731cdc99c86770c6d4d3e2cc86c8a69b1bdc2e74497902a1e92248c491092d4d2e2c78fdea6933d2c23c8ddaa68f03d42735345810215929a1c45d09cd4d0607984e4a67f106c1fd529f8d024a7a746c5171d194cf63588fe6a67717c41e553398e6e18e299bd2cd024e159c37a8108a66b19b484d53339eaa16347a75331880e1dda997c6570cca096a996c45108be199a995c201007601240a08778a653121c0695327804a0232992d1030f954c8e2e183d4a643044c378531f8372076a98ec5990abd4c6e10581eaa633048400780b0a62f14ac09c53158a1a157a989c107024d4c4639b83508f8b026c05e47b98f8a1ee23cbc7c10f2d4c3e1dc90630c2e0f52986c08f018602cc985d1290f114c2633f866704861722961c121258604c2983c7190ebd1e9e04880b102ca1e9c3bf53058d9e1b5c981c75520160d5a980c09d25ff03cc05e5029826e40a297ec21303b5426e84d8744a5f710e43be52f9827e4ba4081878b0f3e04c2857c045215d4bde2e183d8a5eb13cc29b4f7d90ba1c8a767cf851efa163476752f38c7a1d52978c7c911314bbe166903ea5db45342dd52eb81b6036475f52e9812e030a973c0e701ba370a972c039007a00ec70f52e3881e346a970d1f10e914b7e27b8536a5bb1c1485d90a510fd4b6e37486ef0a6d418e20a9062a5b308ac33352d790ba22e296ac1af03914b4e80c91f520c54b462f78740a59f13ac55252cd82b204b2965c76d0e914b262a0811f258f13ac28252c5878a14fc28552c38f221e723bec6a30ccd00563be8014a5831f8417552bf823e0baa95ec49f17814aee1018778a57319cc94e52b78d2a2c3a95ac6fd0ead4ace2a0854b181d4ac63389294a55f2e0c24f8b74a55b1bf494a52ab8d461c6c1f985e4a553047c56252a78b4e223a952c37320094a8e1be923ea54308a414b529f8452199a94ec3c90b7d4a6e0ec8314a5330d8c37852978872199a8eec6f723b94a563a2876d0ead4a4e13084610b9d4a462a89280a51f1c6c378528d885a48be351922ea51719f437b9018a4131bcc9045289905620d2943c1e306514a163888760a5071c4c93c5073871a41ca940c71524f149fe3889278a4fb151428e525f859a497a93dc5450a0549e637a83470e7949de0ec85c8a4eb42943e852738b521c344475271859a49be1ba8358a0e708cc839526d86ee1d22935c63f0e891ffe3ff8793024149a63e488a4a4cf3fac0d052658116021c2b3526383c63c92930c3db0a4115862758560a4bf0b1c59950178dea405a92ec2cd06b1496e1bb83751665496610781f0a4af1b74371875f0cbe0d9292ac6450ea5494e1f78032a4a30204273524f85a20c4212ac2550ccd47ee27591faa49b0764925c67f0b9d49261c89234a48f0b241ae52458d56199a921c4eb0a0549068098592a47f08b41b2523d85a21bc288dc411041212e688d84b8a47722dc91cc76b0e8948de3388744a46b08b48395233839e096a8dbc431236d48c625f85770b4148263899208a45f0fcc247522d8d461b8436e83f30bca1cc4299522b8e0e1504914d21b0b2541ce1bd9072a44f185c39c5225877a0f42911c7170d421d72910c38d23c1487e1a3873aa10322ac1ed9080a43b200c411521b90a621443b58ff124331d1431e8752a42f17bc1ed85e4a413185c85bc5e50bd6194c35290b7241207aa90ac5ef0a7e1c82909c775108e183a908c76d0e8d483e35285e4a41b047c1bb85090e9a482e41888aea41306dc2e4520787720fd28e1d1cd093e470c45752058e8e43fc1ac52038ab2187c39c5201842207aa8ffc5011cb947f61bb874ca3f7151428d51f9913a47de39088591131171e31485c6a3eb19f41e79018a3e70cc418751f18ed6226a859c42b216547be26585a2a3db056c2b3447b893611ea8f5c21d0c6947a62f98722a3cf087431c51e5852e0a6411881ee8fb71f6c3ba51e382ae04a28f0c23306c90a8e3ba87db0545477e2f991418ce645028eec1d9061d476e3cd8768a2a31c5404385570e82454439e51d98e221d728ebc2b1055a02328eac53f0e81474e1ca91d18d521d8a8e7c5bb0a0620c443051cd8cea1d128e5c719208d472611183750e9a471e87f835aa38b1a9c86f51c38ede16428dcc5990ad946de2bb856ca167088c1ba90b2a35f086c31a51a985760adc04651a18a961c828cec7750fb60a928cbc675217945463798634a2830f242dd513d8a921c8289dc22306bd43d610d8638a11f1c4482a5081906e146a248c65d092141ee7b5871f1fbd418e1dc83f890f321e443250558d4e1d72829c7670ed140ee2a2872088ef1a5c23b4fed806e4502154c2a9236d35862d791ae916b01cc8d448a989b244ea451c17320f5228601f9062913f00fc82945c78b5e171a44ec70b21e9225e34a9080912b01547f64893870e40ea448c5a92371222e373919c911306046b04887809244f243fc5a922a121f633d91a090f719ec8cb42258076089229dc2310a7521c61c2908e90c7055c82a45bb8b4e16ea090c039024117562d485d4839700ec0e541cd807607320e4c03b03910f2e01e83ca816b00dc05a40b1806e02c2059c037016502de01b80b68263012409840c1808e0302062c0470189) (q (ReplayFast.packedGroup 6 0x39c62853198f224c62a1fc46107ad4eae9d58c4b02fe31ca9d5c181275550f600f8071017950ee1819316a873346c2c78d24a86f02640694edf9dbe07ba9d5c1831879337e9d586b4998b331466f81f919a9331610381fd19893466a1b8d150b163462a1bc58f0b1a348aa1ac15b0832159aa19c7a1026150c636091eaa85f041c095542d8bee180455a542b8f0e0302a14c78103454c5e2d785b5262d509e09f8130a84b01340248c88a8471b943758536a843109c31b541fa016401255ecabd0be62adaa0ec0c90929506e2d785b5042e076a8e7c6730792473a694cd050a0234a215fc2bf0d9150662d785b307a9358603c808301e603d46b048dba25202c246bc8d711b60232468c8d111a60232a0bcd291a3e163c659541588ae504e20e83d2a8230ae410e86c4a4ef010493b540f95722b0c2f88abea81b055c096540b883a03cc22c84e698f716bc2d8807700ea18d262acc5502fe31eaa04caad0be22aba9a1c0f32685501e3bb86108fb71f6c15053fd81e6137a893c6e50dbe1094893536182d6059c8515317842a076a686c8b92175323e6868d230a26323a93bc1070136428a875c5af0b6237f604480870c69286662d817f1905281e07a84e494071a1c37e875492c31bdc93b4009809200246e049578ca6196414b45c5837a0b6a2e0c67f20310c2e0aa931680bb0554295805b8832158a004c009009a37dc02d852b1bfa01741858db512ae37d47f983b90bc61bdc2e085c51c05255e1858db5009a37dc02d852b0a0237f2185c05d009a37dc02d852b1bfa00240258dd518120c2c18386f50dee373c6f085e31bea255c701821121d5255e38f85b91431178e1dc83d480bb01346fb805b0a5637f47008009009637541f5841b082e10548288e031bf237d46e785890b7214046da8c090dee168c501405b809a37dc02d8dfd00ba022420a81391bea04142808db480bb016c6fe804d1bee012c6ea8ee51c06017409c815102a636d46f087410e3e27e428085411bea37fc50383b907a2115c2d1405d801200bc0828db50bc6171437b83d500b91716004804b1baa4d646f0871f12c214041728df51b9e17141ea45e3809a37dc7f9805d8a0237d202dc04d1bee012c6ea8ee51c0600240aa84190272158c08286f51fe61cd43798db51bea378418b8dcf05ca16e44ab4009809637540268df718ca00240aa852b083204e401793610bc60fe2004c0091b95016621b84948013012c6ea804d1bee319402d852f0a621bc40de800903de07cc106820f00af0e4c1d74009809a37dc63285310a5e1bc42868dfd27fa012c6ea800900ae01642ef93ff1c06017438f8de126b20b7417982f71bce36d40d48181280b1ec43c8812080bb015c02c805d225d2046420861080b737f40258dd5009a37dca0285d10bbe178c9ff805b1c0518463d981a880b731949b093fd009637540268df700ae016402e805b280e378438f8139011205446da81a90a021ecc6fa8811077218442db83d4a80f054c9ac813905aa044437854059bfa012c6ea804d1bee418c6fa940520a23b946e785cd1c0616e44f3854514315016772940502a61d02a02c1391dca00b43a09403841e07baa00c10502a204e29ffc5df0bc61ce29fec58b1c010b5e0ed8317042e179a11bc2d7046e0d92900c5ed240217929fdc5cf042e40629fcc67d079a173a9fbc68104c104960ac8124a77b1c449de53f581ea0eb29f9c0f101ea11a2809c54b0dfa404c2c946bf8d7e1af433353f180a2013c0cd53ef91a623449f6c38f27d705b4855902aa7d310c42bb8570a05705b481550ab8dde42aa9f3d045011a18bc3a053e58e121d529f1c42d098248ba9f0c4310ad94f7e01681daa7bb1a6430c86c2a7b748443a953d98ab61b3688986cb8d9a194c36553d78cf2134c361489d8b5222729eac74527a747c439053d1858e1c3c3e453cf8e321d828fcc6890b5217dc8fc53cd90b222929e5c8ad10e61aca855c575087a42aa9e4c4f30a654f1e1f9871b0a654f162fb86b2a27f1ddc89f53c3a19205b4332836ca783180439053bf85c216f2834c5b120d147fe7de91ff1fbd4ef61c8875ea77722e442e8720a77310c47fd53b782da401a9dac437091d4ece07082a1016244a43ea47df8fbe226a9d8c7550c920d5a9d7c7e110ba223c17584ff0e494eb639193ab90ba22129d4c71b0bc94e9e2a985a2a74b1a6c86f53a38e3e140a3e5c8750f954e8644d8722a73f16ec222881b10c14e7621083d8a7370b1c3e453998c2e1cfa9cbc49f09ba3f5a9cac3310a7e1cf29c9c5ef053a1ad29c8c1d9271f096c13082bb017943c625f90f0a3e722ec45c885f10ba16f439181c323e54e3637391b6a7171ba4187538785a24e1a9c4c16f270f407c1878157024d4e160ec867f04b54e0e42d88829efb3df445c53818c0216ea9bfcff10ea94df61ba874ea6f71b9c39f53798cda1d129bbc3730e8d404e8098752a6eb174c7f2537389e61bc293bc67f24ed4dc684b86b29833138c60c536f8c5e01bc046536d89ba139c0778498a6d7043c08892df8e621cac3784133805a009c09992dea6d303640d0536785ca07229b2c1530e6a1cbc9b1c13926c3044408786f0a6bf10b4355929e8f1f20543c7446d8ca61974234446788da195c233535d88c6115433347b781ce1edc25b428f851e4a7a0f2c5d303c9) (ReplayFast.packedGroup 6 0xeb41d5829d06624eb435a554f805208ac9c7554da5ae280aaa5d2110ea944e626c9138aa934ddc87f92a4aa8f0e4c1d65545866e1c0c391548d8b5252329b7c62d26dd4bee2d892faaa8719b4aa1529f8cda4a7a949c67d25254c9e02293269043038c41042f782ae0bda65dc655197500160268004a6cb16c49b253098b5e4c221e0c055078140e63849038a287040c8a155378dfa4f6a131c13f04c504ce03d8132a6d3052c9b45351843a4d42969c67d25a54c163229304a2a302248a848a38072228aa66c68727c9519e0a39466a8eb0374a3a547781ba51daa38c40d28e151a60a19468a5ab07dc96a54118cf65042986c0d7261907960fe81e4a6cf08049b35339884e4ce2987c421261d480e3899202a3d31bfc8f443b78b560edaa64c1552a6d10ce10b94cc815310cc0545483842a520a988c21d2621521e10894c8a89b107ca434d618caa35829c0c66b27014fbe0ba944ca6a7055c9a9489d8d1e2272975c0dd25d54b9e07492e691231c144484887827a221a43fc70510fd218e020886294934fbc5244009808e00222f1c4150bc550de0759436a49b107ca0c52078dee4932848c415240d120620b8480a0ff06dc83f507d882a41f214dc6ab01a20a6a81cc38720724242aa1d23b27c9543e16a950ea53f48449f24453a53e114c12e55418ff622c43a451f58c4a47d2a9fc63d0c864c0aa9ec4270acd54ee218908aa22b086488a5539884a1b0410d863aaa6f14b409c4d4982ae3522a73c3d129ce0f52a9ac40f01d21da2a99c4230ac5533621094cc9a93352418255318e3617aaa97c08b011207ac0168138aa5b01240a18776aa5707f42dc81af0395516637985c8a37703b40699459237554a632b8494aa4f154429a55258d56124a97bc42125ed4c9e26984db264e0f42a91c14f0eed548633d86c6903f035c04784750b1a51dc40f84b6aa3f197c3328498aa3b1e04085551b81e611743e254dd82b2537409355198ca6197c12d5517854a54563ec87b4aa271c5429e551181de034a821c21b2085534e07994d2aa1f0b4c019531b836e4c6aa86c3b928ad542e07784deaa131a7421686790ccd1f9e166832f0fce0d5aa83c71922c5541616982d50871540e2158444aa03426435c54ffa3fa0b1c93454fd8dc21b9c39e488b8a6a1c544458532a9f716cc2d886eb0dca14cc9a2c41707ed184606c8610853302149a242918532197c14854f9a0124972a7bc6190e8153d63408464a9e707440e054f1915a217c2df51f98e1615148fc4fc58cda4dda054c0b9045e02a26fdcdfb1fa211cc7e254ef8d321792a76c4310ae1528620483b508e25282410d49308e22082a75c77910861532a3ec0e7227d4c861fa947d07f1045608a9320a9d3023c06b80b2a9cf19f42e440138026072aa72c3b52961538e23894b0a9c310343bc532da65a02f2a6fc03d08121de2a6ec02100320564211808ca85350a405954db8b1e06a2a6cc419011951d604b9474a91f05d401b80e7027e523aa6bc04d227d535621f84b6a9a7116405e54d18f6a068aa23c0f3288d098e0b981a284b3096432c8262878f023c0bf806722520f1c05954cf892e0f8aa66c5c30c6d532e0bf931983564c643d8531182b64c42a64c5df03dd5016a0281a2a98f509ca62d12d0351530e21083d4a983106c1fc54bf8b82076aa5ec461017952ee0ad8737084e158a83cc12120f20682a5cc3b9082a0f42a5bc45909bd52d620f855ea967038c22180b2a93702440594821904620844019129293652c620183dea28704fc8a18130a95f087404654ad811e035c06154ab8c4652a633b86c4a94f10641fa54a5821a04e2a51c09901d602f2a50c51707bd527e082830aa93b1a9c3b1549b802202ca44fc09b113d5266083945ca6630134998549780320084046549583720b6a838d071024d0c16084812685eb0c1417a86f0a927100c23884b6a63344a498c5491810202142b3548f8092499aa46c88d10ca1762a45c00f016552260949071a0e20422a43c46107a1521638a871307f1520e17a81daa903087431b42f782520bdc18386f0a8ff132c8a2547d8d46179aa3dc2ff23c551e617f9064813b027404f8666a8ef11d4061532388424c8aa3ac473018551ce53b837314c951c61da85d307c10afe33d82be8907120c2448666a8df1a9c3b2546d877a0f5aa35c67722c90a1e245848d0ccd09f613e82870ccd51a62898130a8cf03f41728120a8cb021c04485df0c71289e20d85df144d518e042808307aa00c40ed54618076050c02484132575517e01580d2a8bb05640934bef810a2fbaa2dc1f7035e0732002c8130ef200141ef540781ca501aa2cc0a304fa034a821c0f52085515e20e845707a1515604b80c09a930c1ca064889911235240bb8d4e9897312c0c181771881216e42d8864a6ab037c9aa4d2f9a4a162c69754538142428aa04d40915554be606c92f8a88b036463051678886038c05b4cc1a88a459c66052d585ce4b52a28c14d028a31e2625cc9702ea312aa27c043007e098265dc6630dda16bc2da86df04be096c93b8cbaa89b037ca25c09101614bf62d785b525f951260ac856699770c440ed4c7382a204140934c6d997631cc1708c6c99770b8c1728cbaa88f117405e5445840607f465a511f835e447aa21d443030205dc633544398e605cc64b544181be)))) (q (q (ReplayFast.packedGroup 6 0x58bc45c56c3915620b428252f3a5e61d12b60c5451f3d5afeac496bd879a0f0aab3d5652ace15b2b5dc8a52d733fc441993b0ad6f17cc4485215a55648549e356b58cf6097ab59c68d0bb15ac61c49686a38f471c3a456af84460d7260ac6011829485e3a292170cda2e6290bc7450e9219b41ba8aae8a371c042a284eb106e217428d9217207559d61b99674a6ef0b249349376ad5b19ac43a56abab1657bc5fd56a5ad4a04dc0c956a9817a0962ab8c2292ae15a9e845865d21bd5a96332843b087a513c01956a38cba3feab50c16d20e95a7e38c86f0ad3b16a434790b0ab2b5954aca569b85f21bc2b4cc579201d5a5e2798537031a58eeb1d8ffaad2b010c0208314ad27057c7fe569187e61c6c3519200ad1f0f6c24c55bd9032217c2d386732b7a470294dc67f25355a3672d8fdd0a023eeaabfc2290cf60aacabf439982da0e62b45c6930ea95a2634e84c10d8d5a1e34a8754acef1a54b3b56858d0e19b4aa5537fa6fe2292b41d23715555a0634f9060acff1fd4b3f46dba60a1b6c44787fb2cff22e49d853058c9a4c12b3ec11f1cb559ee343954aacf306640ca80a101a559de3498af6aceb55048025673a5961d5286cc69f21b159c67c38f770a0238f2b37c08f01ae02d2aabc69f2aad59b620f8566acd7106c29a417182e205bc85156698d524182b33cef11cb605fc6d450fd873605b487e56658982598e2168468acc302ac12c565fa46e2e526afc1851abd5976ac492008c7754f4213863aa7371c0c9cd565b8d421792978c70125e240eab2cc41f07b1595e1ce910aacab011402185ceab2b5654ada564b878a592a891c82d10ba1ca439285ef0da2448c80c565383860bbaadfc4eb2b7d50160b99404a4fb13ac93e5651836e0972b27c4d30cf215dc218846aac9b17bc81d564b905a140a9d1d14107924e8ab24c5452c8f40ecae6d61f0a054a6e0ec934d2b9a4a6ab22c5ef0d8d590e3a487e58fca22c2b20c61512c158fe124830cac7b070c2e5563ba15a58e633086f0ac2f0b34b0b5637882653aab1ac16d27d158ce2bb95c8a15b0b4c8565631aa1e1bc2b17c4eb2b8958b632686d706ad585e2759616ac57154497ac71525e94e4e0f49392ac5316e41e5537b8dc24deab13c4110eed58964b08ba4ac470f24a815621823e2592b0fc5ef078a4062ad0c4bf2b4158760e1825cac371c4c2f25619885621d2859c6750d2e42cab0bc70f207d4e0639084fd270158560b985048bdb014c02a85ecac27199412e55a98d0a56a2977c70325dd58461e285caac1f022c0f6560dac0e22ac3a4560b8bde25845d056078e06581ab04ca8b2aa62a92b03c2c7275d581634285f70dfe175ab01c85f2ba1580633f85caabff12c406f86b90c8e1122afec03d006e1132afdc0c32bf344cc0d154298122037c0ba9428abef19f480c55f5973e258459855f3a6be2922a02c0fd028a5012af8c039007a1422af7c5f70dfe1c8aaf6cadd15be4aac57255ebab862dc2af4c6890d6957162d495c4abcf057c9f455e5821204aaaf1c1750891578621b8570a2ef00bc0189176abbf1284a8155dd886e435aae5c4312b95576e06380f6abb320c43e655d78b521a3c43a55d58e36120293dc4eb24f5571e34495c6aba7206c3f151bd8d5646f2ae8c3c92701573e0af85709047208ca4955cd878a046428455cb897e1aac247503b8e0240ea31dc0870c7557269f495652005571e25086b2a7071a24300866b079212849c093830d654e3e0ec95b300564e3aac0c2292b0255fc83f825aab8b1c2c4475555825e14f266fc66b0c02337caaa55c38bde2582ab0c2d32ac1570635087170bcd56fe2a28504ab7b088443a55bb883e0f42adcc14929d55586115956088a70ef4ad943bb84520eec34082290b5e481c0ec8452877716bc33f9207077656caadbc043007e0962adad34d2b62172293ec70124f956ce90389612b6310841e8529b8dee4a6a82fc67920bd3b46215844a9b1338dc6c4817f1da156be0c28ed0ab5b055c98955ab845a0b441bf836aa1bb1a2486e55a98bee1ad2808c6f72021569e2b1859ca1fb0db432f866521f9569604e80bcab474e0c35a55a1885a435a1ddc3bb0ccd567e329865d08c956761dd83d6ab37107c1ea55998c2e565e38985e6a02319f480c90110b9156560e98032ab270eec1e8559180da209c25b558f8de6185c904958d8b92173420a83b90cfa0f42ac5c7010a8a1c92ac4c05507e200caac3c20f03d9220632e857490b32164440558583d200ca26ac4d50ad9560e2fb8c28ab03097ca518290aaff097ca5192a0aafb480432e83c2aaf701440278198a5534aa45b353fba7f618e480c55798b923ffc2e7548d8e1e16a41ee948d0f9a0c9c41d8522a023074c80850d78d56435a1ccc23307320db2abbc2bd2aeb19ec36447eb84460b340f1832904ee420c3f551878d321b1c8c3915ca7171b749c55233845648ca9c9c6a505264e4c2f3557381921242ab8c69f055619ec362825b0bde55be0e1956d8ce216f2856c6ef05aa42b42ba556b87de123aab4c56f0ae213ecab3c43d0065559627c843b0ad9558e2189094aac3073c0e0555f8cf210c48db84d58dd6199a267c4d5099d557634e8494aab7087431d55598be61f42aabc2290cf6199aaaac6012a89433e33d8437219d554e27991b6aaa3194c36e875ea75b) (q (ReplayFast.packedGroup 6 0x19cc3e588770ca213bc40b87fb2a06112c43884a30f4d5c5e34c96d2adef349c934537fadee18fc322937f0e895c46589954916b94e0633687452e0a22b4455885f10ba4e0294fc687253d4c161b99304a7130b449c457058b4e49a491b5703866e0b1c1bb92beadff0fb41e1416f85b205bc1b341df83be40960b69024adeb1a1c3498be2adb70c747d056c1866e0b1c936811f06ee4b0696088aaad570cdc1bb9606961748dc58556a987165a1ab23c5452c8d59fe1539702ac8310a4b705615a03252e485b561185a642b41f89002a51f13cc9475305866e0e1c16686fd2cfe4c14b034fffa40e56cc4b081d91ffe00ac041821b2d514f1610a951928210ca60f187f5226e0ca29d0c5ef22b12c3609a9678930317dc381886710ba581418d872283bf077c5868980834f562c18e851c834b069403181a6961b4f149d082cd21a20e1488591d315fe2c3c58685a92c815616b0a8ff4a91b1a3ca4653c5a7420e1c9e28c00ab0319dc30a9158a78b0e1c9e2902d15654f162758387059a1c0c455885d111e562c81d85a7066e17bc60b896116b94e869e793a0a72722b4455910310ba4e4a9d0d3a10e3a0e1c1c28c21162619b43a288ad1156440c439885d278a4e4c60e53c59416282438d86a51a1a0fcc1f88be70d122f6480196b8a7430e1c1c28b130e3a282450593a10d3e0accb5c96bb15664d841ba902d114a20cc7fa822120be0a5c14994a320a25b1a9d0c2b3247126069d08980a1d3130487453a1a79e43445cc910b2e2126060ef8b9d07162b844c08b89274247345b79581172e5bd434688851172427c5be80d12bba467c24d8b990cda4f12ac0cb9d03be26045c493a1239a2dbc1c58ae127c716c43529060a7431514275838b15c21c0c45588a5106e21747f8958b213e0c745be851f086e03441ed8bcca50f47343b6909e930326045ce49df86321c8a4c0c1df07162b844c0871d13be2e6490b866d0d0e22b4455910310e62174b5c816702d64a1c5cb9393abde0c6cb0252878e361a94686958917b308c49c949df83be0e2c57084f30e0626044c1871d05661a7c91c8b970d1a4a1c2bc8b6f201e15b483a95650cea47345be86570cca198421e8167006622b41498bd910be206488189df27b54a1e1c58ae11302260c2188ffb26c25a0291cc69f09e616c468683f1247215e42b690750cca10f40b39585052548e634f843120be3fec05382312db5343638d84f30a7a14cc2f28cff826a54f25ecc36f0cf65a04ac049df8d261c0c0ee81e9036e2e5c8ef96b30bae2e5423885ef2c22540a0efd6c113be4f3c16687030e3a15748858cff1f3e077c2a297050cf60af41c0869b06de1b145a8874b0bde0cdc9d049dfad82277c38e855d1f3e34342a28bd918025c2c5fe49df93be5b024f0d4a304b91d2e804876b0e95277e68182cd0e06278455989df24720af455690bb117222dc89b90090ed647343a58a8506de5a041d48a4f06624a1a4f0c375205a3e8c4528579106610c49f1835893bf2accb858aae83bf0b34b7f82cd0e060dd4816961725de22b445588a513c2277c5fe8bfb09de13b4881887310ba20cc33685f70d0a581435a86b32d561c841ac81df03c20cec0b187672a695bfe54f8aaf155a59062fb92f09a1b590416687031a1a0dd4b0b953f217a2fea686c71d0aba2a7c55696ff1a195aee0af96b99ff641d42188578ad070dd4b5d902ca7c7057c7fd4bd9a7c62f64b20cab3180240e61ba961697b31c0c38e93e30aba16c4b2085791f3640e42a286950d262bfcb838bd8ac830b3438193e30b6240e4b4086450d2a5bdc2758afea7c71a642d88703059a48e45598375205a2294419835706b208840af905f0af241d291cc2cd27c615e480790390c7a1a4c3a28a93114a0dd4b5c50398eaa40e445b864324714f8e34c85b120be088481c93e32d0259da81cc755207222dc1b983750ed6298cb209682ad835c5c5cb9719173a4f3cb60571994ea5c2c85d90bd1f462e6445b86710af21dac5ca926d0e922cb41b7920703b2118443e57178e0629d48858b9d2e165b047d18b990af25c544528ff10eaa1a4c9f18b7cae2b49b4b2f964116595c4e8ac829104224792b88c66d17122e5c2fb903b2e1f48e444d570d82a604e2b69c6772da55c1615e83a90e3a15746818f9f2e0a151457f925924c62feab85c6872a855c2611196d0ae0f10dcaab45e9a63617a2b82c69f2aae08a4997905105255c0e114938499ff1c742ae85a919fe15145fd56c18e3a1574b608b88a70318049c05701ab861f42b7fc4eb0a8a33fc44756fd8c920d7ab7dc21103e15be60f19604a15705b485593c2adef223444788b711564bcab7ac85d2c5e0c64ac556f38d261d4ab78c6fd21cd5bbe4188504addb0af48ca52f189d64bc2b75c5b10c6234d2b24c4eb2c915ba616482eeac3f2174416850b2c3e1c82b73c29d2dcb0cc41d756478f9220a444c9646adc720ac43256e182be15d2872c2b321c944863809120adbb1514275882d10ba5b7428356df85921bf4981c3890d2a088c98156ddac3e40eab6dc1670065448627585450f924482b6cc0d10d56435c3328296a53b19cc94e9141038617bca8c86c4adaf467c2bc56d58f5e06a2b69c6150d895b4634b842b10ed5b3e15e83acad9b03440cc56cb8cbe097ab64c67720315b1e33d825cad8b) (ReplayFast.packedGroup 6 0x21749c78a6d066e0dccb169606a71f19fc1c0938eaf1f5844947853f215a0b54169872102d656242f793a8af1b43fc8ba572dae5a0ebabc5c1372b111f7e3818337264e1f7c39257898d12129c3595787870a2b62bc2c8ab0bde5e0e42e91a0af0347c48d0577f8e325df61cb8760aef31c0c19b837325c34b843925729ae521b2ab1ec5ef2c7945d61669174ae8f1d148e6866d17a95d0e3e4889b10525736ae691a0a58703ec96156fd84460d5a86ec66f21b95b8638d9742a71f1c740ec8961240e4e3c7ff954f0bde52e432f82290e464804198938aad4b17bc24d9520ac1308ac0f543d387720f4aa9fc5792bc1292e5259010a56315f47ef4a898d0e1aca525c5ef234116562bf85948ca354fc1b983750ca258241c38703059a5dcc95896e12e8e0af4bbc96a50c7a19d4bbd875512c259fc45d85ef0c2a292c8818a88ad4b4a54b7e857f0afa10dc2b58a9111da5a92bbdc6750ce22a1abbcca5d0cea4a54b7e857f086e297aba3ca8b0cea4a54b7e857f086e2a62b70c2cd070e1c0c9bf84e908625bf431e86432dc2224ab7ed37f09d21d1445285751fe220ccb7e52b1870e1c0c16692b1239a4dfc45284e91fe220cc3aa86492e8e0d7a958d53f06ea19441c38703059a5decbbc854b26fe4bcc2758721150617bc807896115022a1c2bf92b0aef310c41c38703059a5de2450c2bd0d0208a412d81d50d020af4450825e95131f44544577baa7e0dcc1ba83870e060b3452e84312ef34dfc274856caeef486c2c852f3913622643b58ff125e55dd6a8a81a0adfb1d540af96fca52f1a7494b5773870e5c2abb8c2a707260e9abb7c5ef2a41228634f915921ca109407986370b622282b0cc6752c315cb61988343068a5cb29d0d3a10e451946b048650aedb0af433d9180aed71a541118874976b129c2568bb4aed315fc2c8576781ca499abb2c6930afe404abb1c3172e2e4142bb0c051026a44e299cc4c90b460ec48c086cb0cae48bc10e9338a5ff19ec15e86650cba10f412f92ff2aed5d7e1a29138a60319ec15e82592a32096c9809576aea31aacba8575d81a20e4c15386ab25415d6e2a485909a1b0fcc68657598566015ababc2290d3e0aac149573f89a65cfabaac39305255d4e3328294aea3034414a48a1813a2282ba3c15f0add5d0e1f9853ca1d31a748745239872648e2b9cc67b22b15a2e2bf84a70b21597e1e4849b2a0558261b7953f8e0621da9a7c6930b021d6a993c2cd2cbd4c1615e83af0cf6460434f9747045243949a7829329f64d64aab856b032923461c9819490ef0b341c3953f10ed194638181df059a0e1c98296830ca2234453092cf89d64dfa468c2cd070e1c0cb4188d10e060af41d8834506865d0c26c84db2b6e4dfc04684eb11e1234616683870e065a0cb8592cf26fd1946aa982cd070e1c0cb4193052c120af43288a5d239a19ec45291811fe25a2c52f4651859a0e1c38196830e3a0ec41a283432b6e5cd433d97392302136426d93272272234490388e911da1a5447c842b0ca1582616683870e065a0cb0486950d0e551c52a57278aee5c9aba7d08b2e9b195c32e86c4ae97528c14a57498e361a942f35747a116167c32b931122b15d16041808106a15d0e3659741a976168ab9fc67921c954ce2cf95330b415cf611d824b0ccd5a967fd86570cca4cbc12f81cf29465a92b9dc17d1ae55ce633d86cb2aee168c32f86990a9e4e3c31b5735845256dc33d869f21ca456412d91b52e695cb6b968722ae6f17bc36555358d6a1acca9a8720aa8f0a9caa35735842e44e2b99c3b104fe0eaab98c4d30d955cbe15e83b0a64b16a499287d0ae5b17bc89c86caae570b0489c9729a74e168c2a79112ae4f134c2d057258566551ab5dc193032a0e4ca1b5609859a0e1c28687032d761d541ba88b70ed64734b859608ad7f04dc0ca42cf8b5a0b3c3e450a989ee42a4b5f8032ae471b848db57218e3614da1b4c16d219219941b4542b8856128486e86b30892081c2f780af015a4ea415083db0fa650ac23e571f8b0229c2b08c4f30e3659dcb088532961b0204586571d8dee5922860d0c10ead5a8eb5190deae2b15e42b657018cee1bdcaca53578ece4d5ab5dd53f2a951b6e1ba92ee83bf077c1c781df072e1b6c0ef8383173a2acc1ba961718025aec92e96d38ff622c481656a98f760722b3bc5b1251d59360ec920708c209629d4c6a52751485e19b958a8db7077c1c786da90b756ac0ec86f727111b6e0ef83830e061b6c1c9885b299a5aa4587485b916e1dac90b46db83be0e3c36d870303be0e0cb2688a51fe220ccb54839315c2216c527564da39a1d24542837516dd1b6e0ef838f0db65b4c21881df0e060e0cb3b82cd2d060b343818a4f1556088c34a96a92606224c45c837302be21745318ffb12c2593454f567794ea2b845ca96a9117622dc881876b24da5c545969701172d1b6e38181df2da61b6ab2fc3371617047c1b882ea8db70e0c36d84e916151b6eb2f96a915c2293c16683750db5597e2db85a7117222dc447876b059a597a585c5b707062c2c80396770eaa5c6e45b97198ed648da585c38302be063c8cf96770eaa22dc804876b161621c4b2f56d38726077a43bd54b0c921fc242dc2cd06ea4ec240bd55910b6477a3e5c6992da6185438d827f22b91e9e33d86c48ca3088c16685a70792))) (q (ReplayFast.packedGroup 6 0xe047c1486d886215d40af93611fea088482f46db8fbe1abc3288703059a1b6c97f97052ef2560445588a5105a2174447927310660b3caf885050a061c94390864d0b560f1420683390bde183c4368a1f0cee406437b8a6d12ce046a50fcabb143e046e1ba811b06ba56ce0b18766ab0347348168a8ea5ff1f7c17586510e060b342a28aa92e0a40b41ba8c0711564bbc9398385181a560458446db8fbe0bac32887030e3a0b3433c92ff0db65de4ae7855d2b665c145368abb0dee591c2d4863f15821d1430a88ab2c964062ae7d2ff2ef21c0c16697050fbe1944ae7902d1156223c2bb8d2aab9f29b49c28aba8db74bfc3ef82eb0ca21c0c38e82cd15521b6c2ae95b3adee40b236dc6512e7e2c241c286daa5ff152c2a281df0aee10c4ad947df85d6194497f81df0a96573c2758aa90fbe2d64554854b0e3a15741ba961587023e1aae7c6510e060b34b0a888f1156573ab0ad2ff03be152c38e82eb0aba349a993c6f70a962234ba152ff85d6194438182cd25fe13a436a84eb18222aa4ae793811156301c42e96ab16b246dc9c752ff8b0e194438182cd25fe5d1c45588a5105a217444788332be2193499385452b1640ec281833b067210346958d270b32347465880e72b0a581e486913eab0b0dd4ac25327859a1c0c32892ff2e8e22ac42e87e12e0a0bac5548c07264e4e3c5ac52ff8ca21c0c166857725fe573e3a2902d0cda2b12ad9c2eb0ca21c0c1668aa9205a0dd445588a5111e20cc32695cf1fe9534e02680490a3d4bfe4558d2b111d42de416885d2c913ffe7ff923685d75dfc1754a4ba25621c2450c47710e10bae45082eb14961944381871d0cf60dd481688ab114a1f8442e8833264e45d456c839322b24c142f790b691430bac1ba902d114a20cc8ba88ab10ba22b442f8a4b0ca219ec15e8381270a33ec45092ff2aae2bcc94e8b1a914345d452586510e060b34aa988a1216f46840ef48a187020af4adb85ef12c210c438e8ffb02be22841ae8b1b127e08842f9936120be1a6458f48a187022282175c651059a42dc53683372ef20dcc29f854b0e92077c45688ab2aa620643f09607151e168c175863f0c96126c2808444a16f292c85b9385857a0e0490381d9270a546443e822f29a655da85bc65114962aec3389237115a42dc40c885f1576554c54783c923be2b0434c922f153a540c24d9576a7a70f24bca53a98bc617929cbc6150b9548e645688192f2942de0ef8a4b0ca21c0c38e890f12162aecb5c923702be22ac452885d1066468443885f314b22b045e5c2b32471292e328962d1796077c9cb854b0fbe1c0c16696b902be05ac0b390b72752292c1ba902d0cda22ac452920510ba20cc1c291a106ba17bc11093d30af25e4a9e9c5af086219f433386a515b224f449f9010949719443818375205a19b4455939310ba2f445188a3314965e829d4ca3d14762f545b3902d2f0a40429cbc43f0af2403cbc9939717e942de5e5962d2d72057c0ef854b0e3a194438182cd216e4ea4686938117da1a242538375205a19b445688ab240a21cc42e83830d725b9c3924d0d8d4634329d4c2cd17aa30b41ba8671240a0e149f18b22a16f2f2cb1696b902be077c3288703059a42dc1ba866d27024e4c61450b7985a138c8168fff8be65e025e5d78b27522f2c337962d0ca21c0cad987df1ffe48bc85b8b4f06ea40b434488ad114a206440e8873106645d4a158ad8a16f1c6c2d795530dee4a3c81688ab10ba1c842f79615216e195c02a83f129723fec2e68043200548be2798437201e4f1c2cc922e9fff58b4ad9978b2752554c381871d1ffe5e842fb93d3205956cebc593a9179619bcaa9962d09e6194429f979d2f3e1c6c29983f12b660dd481688ad1156229440c881d10e61f84419932722ea2d3cbcd8ad8af3f5e749d48bcb0cde58b4328979f2f4216a434285f7205a22b445588732d561acc2508b4eaf4319445b2902d0fca5c0abcfc71d2aa63ffcbc5579d8a7e4ea45e5866f2c5a13cc3288ffd278e057cbce837527270b34816939324093ffe1c08ffeaf3b0b341ba9205070a5d7458f578ba7522f2c337962d0ca21c0c166978b0a7e4e041ba902d115a22ac4528819103a21cc42e88330e4245d42f785f7163630a49558bed2f371a24a15578ba7522f2c337962d0ca25e2c1ba902d115a22ac4528819103a21cc419917516365e6c5f68689094250acac186b2af3713cc32882cd1ffa4f1c0af8c2913024812bc5c703059a4e025e5d3a92aa658b43288703059a40b49c088ab17961f8442e9327271e2d129d4d5532c5a19443818bd506ea40b445688ab114a217c3f0885d10664c9c8ba8b6716460e4c9d4938f18594ea651d8a3d2282477c2f78c332e924ea40f483f120063fec0ca843d2f155e668d383d907855e5e0688bccaf2b127ca815793a01e13747eb84a7095a2ee2947c6f705a64a3abc8c8732f115e3e04084e0ac5b194438182cd2c5a077c2a5890f12162b14b5c866d2ef24e040af93610e8a29b455d88ab114a1bdc42e8833234221c42fb8a592f1e2b02b16c65109e61c0c1669553121e242c5628a8f0cea473445688ab270220643f0885d157658b41c2898114b22b04bc88a6d066e0dccbbc82eb0a7e14049e395df15395e462d786f72f1d58b63288ac50e060b3454793811576473445288331156) (q (ReplayFast.packedGroup 6 0x10dc41b88ad10e619d427587070b0e263c4c58a7915ca034486b8bcd2906126c2cc83db20c62e9c34387550d661ae41c18207033204bc639851f2c52150c2a3940694f347948e649918a8a4f04b248b9e931b066c5c6909f170210dcab2898d218a2b924c6c0d121ae2f3426283f8846b066c5c6857724623f8c2c08b8083cf1bf43a9419b83362e7c2528b972aa629e45b9898d03ce08d433a899116620b1c1bb91fd11561f84b8192bf17520cc438a86f30c461cfa4c8c4a5172e5dfc5d582352aa62dcc8e688a51fe24314572929125dd26362528b9709e641d40b3856d0cae554c53c819b173e26344c88a1f025659f45984f17870256f20cdc4a5172e19c411a85a7238a066c91b88ad2aa6217c40c8b73257210acb0c83c903860884225867b01563c5a252d1c503365dfc5d5857f094a2ea48099213914a3fc481050138e8a48dc3368b9f174e188cb3295f4894b5dfc5d591c50afe066c4c7898b0dfa1d4c45c88b7117a21743b5876f0a96404c8d087250b225a2c91b80e70412052c2529212accb49b453c51c5931a26445c08ffd26c210dc80796650af247145d5967f15ca5aae86b902908b608c48de567f94f243141c588b72e161dac5d3923724da2e7c9c28b30accb2e0480781e7046a596e26485a2aca70b1c446504d8eda473229dc4230921079e0f38551175208d49d28bab0b32153c2a9853f0a7508d65d3955316e619bc11a453b8dfa26344c88675239a22ac42e87210bde1b3411ac23507062e9cbbf8bab0336550a11ac23515ca066c5d3874511561f844568873103226344c8955316e629e429d8b8121ba12842159503053a1acc22483c90bde02ac5cf82290cfe57d412e82c706ee047cb29453b81a23ff421b90290d5657745e68199046214ec20b84cb026a413414d51e5914a447e7f890c4846b5dfc5d590c5116e1dac8e681e7aaa62dca0cdc19b174e1a1c3458bab23962b920cdc68303362b9434a90df1755066e341898d1322472c5d58693170203440cd81e7086e57749b0902904621afc1c991e483cf066c8e58bab0d262e044c68991055e08d4ba881e72053034421b900307da2f3211ad1cb17561a4c5c080d1131a2644118951f07da400a0cdd1cb17561a4c5c08683131a264406882b307260a5c148819b037608d4814951e84f708340dd827b03d507de0fb911e8183023c060564b8ad21bc2b23c7350a4e1bc2b16cf511c5a14047a356299dc23bb42808e1cac1b14a424855ffadde1f8aaf8c0e7097121e643c87d0ab9f15248e155b5915a4732922c233248956ceab6914d246d56be34f822905565d2c12f53c585724f12ac2c5af2dd556061cd93eaaabb1034b14553582fe56baa41c4c92ab904ce0398132a6d305dc9b4547d870259fa9a7c707269d4e4e38296b2a64f19e4b3241b98372520a982c6790d894bfe2f98c2ca5e31dc492e52ef87265c941c093049a57088c0f188a09a43474cbbf8ff7072e19743538761075a0eac373857502ce5c3465fd67901da0662581c67327a50ca6166832922e9287e37b95650ade56d40e99002924b0ec436483432ebd1f7e09c8027021a034c0cb46db8dba438a2d6c7172cb50bae1c2961683c31304247411b85d61b6c08d84eb0fbe0784530902d06ea2294419917523a62b3a0f0c6db13e60bac38e81e103be15742a58fdd0b5a15e20f0c11b09d613a436d82eb2446474c8db8a1f115a22948818833197e34841ba9175124224940f08b029a432a8cb7c8a4c997f2a945828c0386ea45d250fd1cd205a2a0a4f9c39721a1259e044978e8fbf046c36a833706e658322d6c431023613ac27486db05d61c0c166857502be16b481683751156229442e8833234221c41ac85ef0706442c3ef93810bee258460147df93e627c458293612cd116b6552866d0e8a22ac42e9223234217dc55141e1a05a22ac42e88ad10e6440c1ba811b09da13bc381866d2bde17dc342960527260cec19c953503c256ca25ac1bb03e5046e36d82eb0e061c74166811b096a077c2ae854b2ef2349c447888d1156226c8168745234219a433685ef1a5629a225ac11b0db61c0c16684b511562294416888f24e620cc326863f143e1514bbc92231962561453344b5a39a40b43a4874506e619b452e8a69039b134c34d957682371c0c16697050db60bac38e82dd12ce077c2ae854b25de19342d4863f0b5616b469087450af222ac45288af087e20b441b885d10661dbcaf885050a06468439283c5081a17bc19d83390796203440388090f82211c0e6860f197e4a2c08d94d30fbe1dcc55a819f096a165a08dcaa113ce046a977d705111e2234455889b205a1d148d086690cda17bc9938ab71a571a6c8af49678db60bac38182cd0b0e259c32685a90c7e1d1445588a5105a20dc42e88332be234ac50f854529a6562c81d8d270a060cec19c8599081a32c468e958528f9287e3a288a510661b6c1758a1f06ea4bbc8ba83832216474c5814a1fa4462a8a4b3d705111e22343e488ab113620a481687450cd219b450f92f10bde5c74336977b12ce2ada50fcaa1270a2a924ffc2130761259e34d93d690db0394aff47df8d421c5c2f3904726351b6e17586510e061c743ef86db09d21b5427589ff14022aa481683751156229442e96ab10662d648ba8b0905661a7c1c9972d03be15742a5886d0af2) (ReplayFast.packedGroup 6 0x15e48064beba29e450258bc5411ea12c5607e8aef828a41e2543c3ef2401279e1ba87f08ba31bd44e285d1071e2ec41c98b2504460b341c187fd0ce21fc41ba8ac68ba31bd44e28a4514824fac5d887fd0ce21bd44e289e718461d144568873186e174434484a70d720a741c083ac8ba31ff437a89c5186e1bdc5638375150e17442f8863107023e42543c6f517ee308c3708c352dde304c2ae85412c29279e37a89c5148a290461b87fd0ce21bdc37086dd236e4fac5638bd72e8e2ec41e488ad06ea217c40c91412bbe17bc2f88bf7186a1a8c2f285e307023dda4e2c6dd2ef922861c98b148ffb1bd43fe86f724922e8c16688a1185e1c241c396831571228637b87fd0dea1b7445090471631228637a87fd0dee49245d186e10dba0e14111839728de27cc5f58765221630ac32e8c270cda15d438681e302be2282496c70910ed1ff637b86f50dc624b4afa8a8703be152c3fe866d0e8a22944578ff10ede2dccb4589e707325acc68697508ffb1ff449686f70dbe2c5c34c89c5239a309457795632e853096afa8a8703be27143a2863d0cd224b437b87fd162e1a64b6b86fd0a961d4c90d85911172126c42e91a10bde5c324e2c9c513cf1ff4ba549c5abea1bf454381df0a9622ac42e8725234208244168b9f115e1dbc4528ff1125a1bdc3fe8b170d32174437a86dd2dae4dc43a985910a36052c34980e70822183c426806d138a34344f34b17962e41ccb5a47fdabea2a1c0ef86950dfa30943aa88b70ed61d1433686690c861d2445e876f117220b445d90830a964bcc39291a1125a046c5cf82090bde1bdc16e86dd242a461c8ae849b03ba165c13b82790296039415280470faa46743fe840d06f206042855215a8562e82612c38b2be92be63709214950f1bdcafa8c25150e22947f890c515f20e0c08d923515c52be637e875514061a0c3498b172aee132457c4a87950e50ae0b695aa950f1bdcafa8c25239a5c8c5b88a8711662bba612d07307261bdc49686e12f0a57d4bc583312b165acc37e87250a7e4f1cba8830104ca46dcb328675239a22b440c881d10e65c94b5a868728563092bc5c2a7075d5e1637b889b0ed64734b32973f26f25ad2bbcc4310ae95bde2348578abeb57d4911892caddf4aac9e38cff99fe5b82b59c11b171557d637b95f524931b8c91f48b38d2a088c1c48375116640b27d1c04d00964e4a5cfc039007a142a496c92d071e48d4496d249125a1bdc7d18c29173e1bf434a83890eaa22dc3b5902d15693e8e924892d0dee1bfc08d8ba51f46077c2a596e707164bcc392833107025bba7d1d2490dee046c5d296b3125a0e2c37b8fa3217a15dc33a8b70ad67492437b95f52d66077c2a58383125a1bdc37e86950eaa4bcc45b87250ed60cc43a287490cda0dbc08d96efae5e2e82b59c38324921bdc370811b174a262c85d88b70ed647348db8b70a4931b743ae86f70d3624b492496b52dd658160f19604a4af31cc186436786f60d9a5f4d1f1239924b637b892d17d22c6c37b811b15c60e441bd9256a1b319e486c4be997d224b437b96f70dba47e6354875e97d31bdc4969073072a57d2496d6b303be24b4b7783830dee2fa2612c11b14ed2fa65f490730dbe2e7c85e866d0cea2e84b408b7097d31bdc5f488b70ed640b48e686df184a2a1caa9968126be2a8455b91f91529309637b8ab497d31bf450190bb0eaa30943498be9086e5d7e26490d6addf24b4b77892d20e61bdcbaf96b5162b5c941808b14aebf1a3437e866d0bee4cd49d6829d06020ebaba8c11b16fd2c5615983ae925b5acc0ef86f7162a1bdc37091b715de19d485e8383125a24ac9f5811b15c55aceb59974b8dee046c81a8ae2ae872b8c8168a50ad675accb77854b2dce1bfc37b96f70d1a5b5c3a9921b0b2222e445b849b10ba1dac8d087450bde19a483996b52e5b1a7cb86c2b30d8d5bde83995f4adaf161c37b857f0afa41ccb5a865116fe2e2c80780d12dad5ace37b96b3162a5bbe08d907313155bae08d898aad67152cb7386f70dba5acab73c6ff0cda17dc9ea56b3a08e5acab5ac11b17415ace58b811b22c60e4457156058cda58149e68744acff0f6c0ee9392a47f0e3c1bd923eaccb046c5b84f7d8dfa3df4b7855f582362e92adec6890d162bf2a57cff1269d4e3631186caa6e3152c37e9228a5df123c8e2c41907f1404e343937121cd2f3615e96b497571094a574ba9886e5e5a5d3c6a71fed2e5e2ae8fde971b127c2bd901a96e715f4572c70721cd262e11a8b9703362e342a08235172e2dcc5d5819b171a1c1c2be898b174e263e336923b21cd262e11a8b9716e62eac0cd8b8d0e0e15f44c7898b243616442c9849b01ce2b9444c88a5246e2e7c5e68ba90e421c943a485ef082208240a595f506ee499a5e6c49b1703188c15e86ca95cb08d45cb8b731756066c5c687070afa3fc484f875317021a54aee8ae496e72f343368b72979b2cc45d4819b171a1c0411a8b970a921d14455885d0e421c942f7833713e62e9c9e095f496e727cc5d34543894e19b42c888a70e8908d611a8bab0a862ea4598c3972509264628b8fca8a8708d45d58543174e19b40cd8b8d0e020e5c7fb87610ca61b74690836f0e9e22ac416885d132126361cb938d0ec1150e11a89f3175508d611a8b73239a22ac4528ff1131a066c5c6909f1702))))) (q (q (q (ReplayFast.packedGroup 6 0x19c430983991036161cb5c815f036521be40d86130b0e03fc37a86e10dbe1b74437857f0afa24944cf899d170a2e44601c69d0a8e3094803853d20be029c0b383ed22192496309881b10de15f42bf85870dea1b840b696b9200e2f7a437d249124a1bd430986e110361ff491b88a51fe203fc2c387090ea61a4c2718b8487331b8c37a861310361ff44379199114a300c1cc8c2b1fe2161c07f86e109c62a6c78bc57f2211138e06884e298571bd453e486f90de300e3fe867110361d144528ff10dea27524fbc707154d24963fe867110361d144528ff10dea4314574486f81fe1a7c3fe86710e8a22b440c885f06de1bd436f82b30cf6555c1148429265e097c8e081c3151a55b4228976e903727dc49286f50ffa19c43099037115a20644378bf727a62f5c45280ff0dbe5a045928697086220cc8818699186a1c340f185d907ba206c60949f7924a1bd43fe86710c2640dc456881910de2fdc9e98bd7114a2b1c07f86df2d022c94419956318062ec2437d037114a20cc07f89250dea1b7c34e886f26be42e45928bb118062b1a437c0ff0d3a40dc456881910be249437a87fd0ce22f5c1e492b92282070c2f782bd0702548443e849b01561132430c541258d206e7fd816d02be21c45d846138dea249430987fd10de2f5c1e48c2301fe19c433d82bd07022bc48c08861109e2fdc40d88ab158e10ac225874d06ea02ac6158bb088cb15dc232486f8dea184c49297231845184e4fb886f01fe134c37a82bd070255dc36586130cba1a64219857729e921be37a80ff13ee21bc36f9681218a2c424fbc7fd13ee22b491b4c2b845a097a4fbc9f710be03fc57887fc979f0e1c5744bc785661b2a578c67b057a0e0494e4a2d81e21f124fbc7fd0ce203fc2d386f5151a49245bb88a115e20e2437091c92c825daa4ead0c514ad26ce2bc914e924b1b6c07f484d8cf60af41c089248f8718dc36546138cf6546436445d18dc21b7429e4547886e401c0c5948309c7467c6124225865e0f6caaa41b386ea0e1c97840ff8ba21bd4370822501fe10c42ba81b309c605b4bb98b8489c717440d986870ffa1b8407f8431246e22947f88575236e1bd42a384e30e0e1d540b683871735138e2a385d103661a1c3fe84e30dc203fc91b88ad10e6440c42f91b7087e089433886f517fe427460d85f1266a16ec359887f01d21816a72921d2925151e27185d10afa1b8407f84310aea1bd436f816d0a8e2e4455388b326be2c1a2a3c6e101fe10c42ba816d0ba206cc34387fd246e22b48db8671213a18142a395428c0b17c461541b389c61b8407f8431236e08943fe86710ba21bd460f8bf3158615f460796ef219230c45d690bd116606cc59040ff844a138c2e886f501fe161c2be8605181e5a645f9460581fe1bd42c38225184e2edc301c4dd095a0ede2bc8fd681ff089437a86e101fe30945f240ff844a174437a86e301fe0edc301970b07064f0c1c38b84896312c422680e10d71180e2e880ff076e1a1c28687fd0ce21bd49179237115a22ac452885f103220b47f886130eaa42f43688bcf145a28a455f83c92282140c28486050c060524a7584b1015e1132309c7fd246e22b442f80ff245e0edc28685d1070648d42a385f1228226ca2a3c38713150ede11287fd0ce2174437a86e317e648bc6188ac3217a06cc59088b3247e2eb20d9c38720e62eb207fc2250ffa174437a86e101fe303c5f9870709d610dcb82857502da0b345d640ff844a17443fe86f50dc21b7430991cd115a229442f8ff1228217bc2f880ff13f627dc5ef8c0b086e1a8c2f385e50aea0fbc8628b0703d2400a07fd1cd114a3fc42e890c50dea1ff42d385d10ce2089434383c9239a22b4452885f2282181430192b9007613ac455882d2486151c271850f0e0e5c140d9850901fe0edc7f88755070617c443983870f850ede40c8429086e21d4222844b076e275404993568f871b8436e857502ce05ac0b68b85131626744cf8ae92f2e2f649294613844a17443fe86f50dc22f0c5db870709d610dc2ba816d2e0a0b345bb422589c617443fe86f50dc215fc2c0822517fe303c8db866b178508962e884e30b021a4c2bf87fd0ce2169c37a82dd0dc22f1c91b88ad10be206478b8c1f236e43245e98ac3175a0f24b0c91412572540c1ba8203082208943e1884d0c261c1443b4f178dc21ff437a866b136646dc8649773173526ce37a89b2978f174427185810afe1bd42188f1717a626ce5e389b3136a5c2c1c1838727d6440278bc4290cae174434987fd239a3c5c4564c2b8d0e1b8436e910310e621fc35983db093614f40c5849089c71ff491b85d109c61a1c909466b8cd60f2461591cca29f0f247db51019722554c5bb486f916e1dac81b44e38dea138c8808bf289c7138c37a85d10ffa0b74370886ea203138c81b88ad10be1ff437a88a51fe25c8c5e991410bde174487b8c31115620dc36e922f0d46303c2f2870709d60f6c3ab97050646148a81bd2370ff921be34986710b4e46dc5e983c9239a22b4452885f103258647f892b92282540c87b81b10406104430996a910dd138e3fe86f50ce217443a288a51fe2138c81b8bf289c71bd460f85d10ea21ff43388745114a3fc487b84e3213a15748808c0ea13b1bd468648a7894e1d14453901aa0f303d42704c2ba13a577a613c6e1184b) (q (ReplayFast.packedGroup 6 0xdec1c783aa8b7b1ff418387fd18561ff41808671109e16f40e180ff1366277c68682350dc21b7438187210e4614fc198853702362bc48db8b7895e30dec92b49df8ffa19c407f8f0d0e8a22ac42e8703278126ce3fe8671060203fc38189b303be5e043a249b381fe08d44d987fd1a1a5c8c5e249b38ffa03fc180903b060f5c6444d430181fe1ff4300823513660c1c5ea85f3186619c42f791cd221222b4608881925562fd49e9830103bd26ce18387fd0ce203fc2f9823513662f444ef8c1d1e1a1d1488088ad181a20649e9969917e1277e3fe80ff0be608d44d989df2eda2fc24efc7fd01fe17cc11a830713660c045e849b38d3217bc4bbc67b22bd25d67a385b91e01228637086dd0aa604d429b43078ffa03fc2f9830708621b842ba816d2dd51bde08d8bae860f0c1c07f87fd0c0208d408d9249175d112e38091fa860f17bc4d986e10bde1b748ae93e108ba1b7c18343d99dda060c6d14307ad020e0498d887c860310ac3fe83c9087e19c407f92372706442445688ab10be2064416914123be112cb1185ef07b2038c3fe92b9007603fc8a086090c0e4e0c1e482350dee3ed438f8f5d06020c1c7bb8e49030a2bc456246f78b0e14fc2858ee102fe0514b0343d9846a1bdc37085e32b3a0f5c1ec91a70dba21bc60894ef18191dee8f887468deb046c5bc43f38d460fccb70818b09311296339965e87331bf478b423599fe03fc1cc86510dc648fc11a80ff094a077c2bf857d16f5129611a86e3247e03fc3fe86e1236e1bd42a2858122022daa1ccccff0a1a0e6425286f58dc21ff407f86e3247e48dc4528ff11156217445691b705ba422486286f50d261dec5ba88a115b51dee40c885f0ce2169c1e4842b2c32450495c844b0362182404981c90f7a1dea37ac8ab10ba22b442f86e1236e1b8c91f80ff0ffa2be45b591df131512961cc897700a21b8c67f923f046a03fc37e87fd0dea077c2bf89750ce21d144ef8fff114a12945c18ff1218a2f2c56e5187882e168a4bbc6e3247e03fc3fe86e10dba14dc29e853f07b625dc8c386511315461e67f80ff0ca21ff491b88a51fe2431407f86fd0dba1b8429b853f0ffa1b8c91f853d00aa48dc455885d27821c842f788a51fe20fc48c38ae7132a0e4cba481e92381461e07f86fd0a7e1c9419886e3247e22848c351c1a00606528c3c6fd10ee1d541c18cbf075d33fe1cc86e10dc648fc07f87fd0dea1b7491b88ad2206277c8c38547238233fc29e898b07b617cc43f51c1a3821ff491b88a51fe21b8c91f88a1218a2b7a8e0c7fd0dc248dc4528ff10dc648fc11a80ff0a8a15f488081df236e22848628adaa30f1b8c91f823501fe1ff43709187171e15142be910103be46dc5ba49dfa46e22947f888ab10ba277a8c3c7fd0dc248dc33886e3247e03fc37a8cff1316443688690bc99ff4aac9e3922f19fd453e2649576a21b22b4455910310ba5adc18d91e8a213151488050378bde40da880c3c9239a482c9214f17aa9a4f024bbc6fd12ed2be607f86fd1e2e228456e8af915bd3c5e07f86fd1e2e2be45c15089a46e22947f889df8dfa180450189df27013436ae889a9a29a47324bec38b2e15111622290c492ef17cc8fb887e90371a74247433b833e061a11ac6e1046a46dc4bb80ff0ca21bf43fe8671046a10fc37181df1e1a1d149b8881b1156229494a921b0b2220b441b885d1fe2039c5cf91a10e4a1d4c303860906760c74349927d097248fc4be497781fe194437e87fd213a19c411a843f0dea1b8c4d481df1e1a1d149b8881b1156229494a921b0b2220b442e8ff10706039c5cf91a10e4a1d4c303860906761a4c25c93c3033634344bb507b8862400c7fd49b38cf21b7c36e869922ba417c13d86c693535c8c11a4445a14a556211ac0ff0dfa1ff411a86952e361d4a11ac0ff0ffa427422289a90ca222843fe86f70dc61b7491f8adb046a0f2434c8fbd273a4ea24d4c4450d5e03fc37e87fd0dc61b840ef8f0d246e4dc445688ab114a486c42f882d106e21747f88591173e4684392875301ce181c304814b0d2626a491f8c25136613aca6993a3097126ce37e87530d2619445bd49a981fe1bf40ef87fd246e22947f887530d261a0c9b88f0d11562174392814b24361644073909d088a26a437180ff247e194425249a981fe1ff40ef885d2342182430385ef1e1a20b45cf86af0dee1bd437086dd0bca5bbc2f189b3135212e2222c0ff088a41ec37e87fd0dc61b8491b88a5247e30947f887530d2619445c1507b888a03fc3fe881b1e1b152c0ef44458b0e03fc37e87fd0ce23bcc84484450a7e191c7ec80e7246e22ac452885d1fe21c943a9814b0d2606a43da88250e42181c25d46478b323f8a222c7fd01fe19c48448ef30dc21bf437b86f50dbe1b742d1849b246e4a5445688ab114a0e0c40c885d1fe21d4c323910120f60c0418382f51f1e397478681810b72111454551018e463f9c1989539075d4226b7886870c02206c45d853f10e642242d1509dae3643da81bc69927ad3c5e5829073171d30ae4559236924b2dd4aa98b8e90ef1a4c34a8adc90df1b8436e853290371bf4b7892d727810e6632880ff81fe206c43783990c271c1c271c37510ed03fe49287fd0ce2206c309839910de0dd44349237114a3fc42c380ff0dea1b8458384e31e2e2f7a492c86f0ffa) (ReplayFast.packedGroup 6 0x173439f81c306620bc200ac9250aee2dd453d8b33185622ac41688ad2206047c92d8675132e264c3b18baf02be02b45d0867f002a2e3c27595bf241a14145d683c50a1e1bcc80c80af8bde185c43f898a802b24942bb8b7514f62ccc08f925b185622bc3d5815f0312264c4cb80ad174219fc2b4856b0ec62ebc13c8014815b047c61588af0f56062405680af030e22ac41688ad10be19d41e48beb2572483428582030826071427684ef036909e60b58167185622b433a8999132a088432f822904562b9c801869504f20f1422083c310ea56242d4898a84f330ac45691032106229433a920d0da21b54b688b8317ca0e2c13c898a802b1434492857716ea29ec599811f24b630ac45787ab02be062405680af030e26544cc93610ad622ac41688ad10be19d44cb89930cce005480181ad0f7a2e841e48beb25724834285820309da13bc20981b5829a414a00ac9250ad626544cc93610cce15dc5ba8a7b1666047c92d8c2b115e1eac0af8189015a02ac2b488ab0fc220b445686750ec6265c4c983b3065e2e0c21580150e360fc49e492c5078500564c586ad2bae099450f81c305de06d41658014943f0a9c12e432f8a1a24942bb8b7514f62ccc08f925b185622bc3d5815f031202bc2b4899513324d842b588ab226e1f8441688ad2206161c3b18baf08de48bc8de83ed0b06262c57383c310961c141e2925f07161f440f1850b05de518419747bd8b6e24942bb8b7514f62ccc08f925b185622bc3d58189015e02ac0c388ab0fc2161c3b181ad03a209741538a1f0d5a11bc2c18849100a1ef43d781a900d2052c0e582f0943f563cb818a34924b26644ca8763175e308c5c18581171e249484584f32aa641d453d865717fe287c599942f2cf92ffe83a9553211655945d084f313322654ace83c917fe485438d8715131628d431885f31f712ffe53d8b33285e2ffa611d5651332265480695e109d2400c53d8c23166630c45d08671241a0f141e48b750d0243c2618d00d0dc2074433f85c90b9e10849189224984757844cc89952aca400c80686eb0dce1bbc0e7838103c1089638281e3218a0e2c45d88b9220644dc11293928ec70e5c3b14c1fab3219fc30b931b28b1303e9e78b8e8ec72204bbe87190ec62e3c607910b1102262c2bd8b99236e2dd433a91d31a422b9c1b781e30e9a4f344f04c0f8dce5df2440c16d21fa1ba4377888097e72ebc51e8a3b27d51d8e3b087630dce1974353857502da2e0a590c50f0a263a4a588c17f011e57ea561c0bd0cf6027251bc05529b10d9e1688366946b28d481a8bac946b292c61b8b11181e13cc2c38a37146a2b0cb5c88b316424d8460f857f17e610dc80696ab1849307e5258c3716222b0c4598b21183e22947f885871fc643dc2bc93e31861307e8168ac2981f2c4460785870aba2c442a08a4b256230da5f2c4f3086e0fca13cc69103c609e42ec80bf2d1d292e1cb92231862474c59081e3279e1d843b18c0f0dce1974353857517e6057c52589e097a73dd471b85011f052c4636b8a37146a4fb45618bad06ea24b45f2857717a619d43a688a510662c4461b4c1b870e585a5ffc11f1c892f965f28c3717fe41d49f495e1181e2f4c9438bf297ff05b45d68ac302be2f9461b96d3059a0e1c9374be597ca10c45e98675086e2fcc32e875d0ec6488c37486e70df630c42b7815f07060e7487e8b211a562eb25f2d5650ada422c3738c0f20aa1d749118bf30d5230c41fe8b2107ba54cc04381e303e23c9a5cdc17f1b0d2c4651b8a352b022eb48e9917516412ac620b83f893c31c2c7da46d798462ac481a8b9b06ea487491a874f115a440c9298b110452411c1ce87171796414436b867b237e0aac4f046d7873a2f2c0ee90470e2e306c8e58bff0df6307c36b975d21262f92929cab1206a2e6c1ba9248a46b308c558903517360dd491a86a916224926bc6902ca46b308c91a8b11247f59a43729046a46b308c558903517360dd41cb9307070a585c5ff521d984619b44f98c1ea42b03fc330843d2c614806b1c8574a3f703fc27987192c7547de373875c86531c3419450b18b4e5ab236bc68b0d0a2c44b2b8c1a8d9f169c33890b1233119063b8835c889b1b5436786d7207d111e2268641088d47a62d885af0c6d43668e6914d2571308e611903517360e1c86c8c230d1a306c2d8869317ca1a5458891e92e0e307a86cd0d9184547c6bcb967f053547a66118687206a2e6c1c390d98e121d5445b876b21b22ac28e0c387299945763368746a27b1c249d850d9a06a40b45cd4bcb84522f2a844c0ff270d3ffe21790d89f6b1a3c8494f1788760f0a67fc11f05dd30ae33a91fc97971aa4882485b86fe216a57cc09b00652bc633890bc93bf1b64324863d0fe126a67868c230a82304a450c195014206620f0c0ff061e352418a40ff938a03fa0e4c42d03c1002e0ff82a10fae1ef43bb800b039107de02581f6910322043b247fd8e0244f2394c41b07ed119633892ed0e890c0633c84d3046b10c423240ff8ffa0c0433880ff046a1d14456885f2ada070c78688ab10ba1ca4198882d0e421b44282811922d916f64d49140860f22ac8e642358ffa0c1c07f811b0e0616f4180823520761c8c198884f1726268c4d288a12e5626ce1c083b08b7b0c0411a80ff0ffa16f4183870302361c8c5d78331109f))) (q (ReplayFast.packedGroup 6 0x16c4028804f00aa28cc249853913ba43e45004729a31e332c39b85b10b6a08740f7865523021ca48828a310b620144519893f2846078c5008cd3190a144c6664a31a31e0d1c882862d1996196c32a86c909b616c42da821d03de41748228a31127a078c6958c6ea20b332c32d8655231e1b2426d8663236a0d3c9b74ccba37a196c66586630b6216d410e81ef220935862d785b1084a50c2665d18f0e6e16c42da821d03de16bc8de8347069e332c8c8842523d6476c6b0920d1a05358649e8d60a41b16bc2d8842523d61b048f8c26d19c5476e2d885b5043a07bc66b4ccb8dda16c460e8b1303c6332c1c292a3173946f68c786630caa0d1c1d1839f2836096a8c8d18f0e6e505a6b0c93f1ac24f9a8c7c5b10b5e18c410e8d210cb655da37ac6f517ad43ce8798c6782fe05d46335155a62e096a8a0d12926a9446632d86552231445e3318655057a096a5f5c67117d534a66948c82a1fb0bf412f477b8ef61c8a879d19118d543c61008205196d424e37286df0e79414e2d885b30a560fe215cc2ab057242d27dac5af0b623ed27dcc68b0d0a2c7a7dacb610be22d927c1c6850d122fc27bac2c906e60ba2793c21121693a1e04280830c691ca62d885b30e513a062d88e810c0217c461a4e818b5e16c4ac18c2e9c8b1ac46714e438e7a109c8d74e37821a514a276c4270c690cf642e882d0a0a142c36884ed07961c94404833d0ee536f6a488d8788461392695d6211215348621291e8986f2b1c08f8b689863196432f86c49847037c0a2817f03412ffe7218e2d04e236d25f9c423222d2eb687b90a52725289e0ef86d6932f3bc47eb858d1fc526467788fdd0b1e3f5a4c4c6532a5125c620691da92333c3439248cda5821d32323c6750bee4f2c8e6432f8c5a18bc0464025919a260c012955312fe009446689830aee191c0278055119a260c012891912f23f8c4c8832e8c8f013c02a88cd1306009448c89790b32191c4b8897f0b0226941b4898b07ba3f2a4b8c8cd1306554c0124647919a191c4c14919897e1242012c8cd13060154027802512f212442cc8fe3119a260c027805512f212442cc805500a2403c4bf89911d210096012899912e201c403b846f094213847ec8055009e13be6fc839d88f23f0a012c8cd130600941ce89a4804b25c448c804f00aa23344c1918f12f2009402880770a7e265c2c0897f0aa21744279899f07a214f427791cd0e3622b4455898b10be21748ef8721131217bcb644997809e01548c78979124b3f647e684731c0124660278055119a260c8c789790b320e744d28fe30d2623344c185990cea01c403a858112fe1544abd899f11c653741c184ef1cb6552c0c08ef0873b013c02a918f12f2014c1b490d1274a262c4bf83dd1e56078c1ce8918919b161c039805500a201dc46684f30a7a1c542b348cd8b0e1ef603980770abd1c6638c84f303351d8e353842d09311b5634e8055009e10b487944ef8dfa1bfc4d283691315079e34981e6894719c487b85f12f2222ea24ec5f113150da635087170bd90cbe02a804f00a23a0474384731b790bc620c8423091d0b2e34e93b484f35594801956884631864b0d41d386ee45720e3c37724da1f9417741c588320c2c295802f07e906d633f81d12a9d066e02880550a7902b64e889cf006500d633886f31859005600a8763006a0e3c5f94035802a05b40cd93f127d600d446680ad13e243249dc8ffd06d24f0c32b89af139e0dbc37182c505a2595433a857f0e9e257450988ad1156217c40c882d0fc223fc95c9623023e5c0c95f83c9038e1274251833529d6142a056c16d27e24fac28680ad200e1bbc116836c83370e3c00a40af87924832056c9f10b02273a00ac763175e00545cc857d0afe2e3c5c184f3086e3ff41f98a7b131602b43a484f3086e3ff41f9898b1332265445688a522063fc485d90c507062b9c8f88231205102b692d975d15ce431445d88b722061dac3e892372c150056492857716ea19d43b18baf002a03fc0568b8f0e0e13ac0cd8bad015e2e842d383c92b6a217c95c9141038617bc0da874d115620b44478509058a04648aa41b581fe0dbc1a3938b0e7502be492857716ea56d43b18baf124a15dc5ba801501fe02b45c7819b175a440c8e688ab036a143c0578960836b20b492183c5240d066e2a291cd220222ac5d08187905a217433f9648815b005407f89250aee2dd43b18baf133226549488a350dfa02b48e6853f115a22acb08885f10ba262c8ef938f174102b627980ff0aee2dd44cc89950dfa473445688ab10be21743928721066217bc056856b030e25845d091df033658441f89798830f05ac07f8999132a400ca8796771316477c5d081d30626563463994990a6902b65ba91cd115a217c07f8675133226548568ffb2cee195c21d843d1316477c85e8ba107065afcaca4015924a15dc5ba8a7b1666496c08f8c2b115620b43f0885d002a02b45c78ffd1ff6195c21d81870a7e153c2a885050a160f4451a86d10db20f241778ba12c7a1c820c3c43d08761994599811f1332265492f9703257e0bbc5d68331038658ac38a8137279200cc3a0873d144e1b8c0e040ad802a24942bb8b7514f62ccc61588ab0fc220b44569103023e496c33a8763175e160427595bf170648342828bad200e0f141e4853f0a1e1b843738ba1015e) (q (ReplayFast.packedGroup 6 0x5341988d05195e01142d785b328320f5c03b808908c25104638877300da44a441384b71a0e314464a8fed193605fc05994e9000231842898e37191532560ba949a98e300e401d8037231e30f2631cd131999312606a911928820264a5e49059a42341239fcd051a5a16bc2d98c63120a1cfca1f8c588e7f34146968c63120a1b9436f873f196632bc2d785b307ae11846298c5118921c7c2c785770dad318e33186550b6216d463182070412080c0fe8cd91972331c1238ede98c707d42d885b519da07ec0f78cd4920b46446598ceb1a0a34b46578d61120a318c65980df006e34142d785e329ae343a631ccb31a0a05fc0ba8c7f1a02327a482ccb31a0a2414631817f02ea31c46808c9498c734146968caf120a464465980df006e33ac6b08d2129ae339a482d1911966037c01b86e50dbe1cfc6758d051a5a16bc2d98905237a31e4a0c83d70bc6022421f8d0926264cc464e878302ea318a8decd050e3e1b5c2d785b30aee0f5a7f6cc772626326a482d1911966037c01b86e50dbe1cfc6758d051a5a32bc6b0817f1a423fb438f8905227d3fb66848209196605fc06f8d05009a16bc2d983d7087e3fb28c8ccb31a0a34b46578d188f031e0405b4c63816653a40488c630d2232728c7cc4528763122643c051190d457ea8a82a0999b01340258ccc99d705340a58ceaa233039ca2251058cb619842479436a1f3194453950b5887e0f5a82ec65114b5414e1c38128a09f04f49614fb9999627b2793c5af0b623c9a7dac4052a453c9e36091ae9d0313ac2844e458b5e16cca1f4e439a6a391468f4d218b5e178a647c6e50dd61bb436f92009913323c690850f0a223222690cd090a2e323257cc051021a2be2680c1071a01340e33086eb0ad93406a0c8089024d33ce98580b099e310648294cef80a2015429c4ce5885617bc9cf4cdb88465122664c45d0af1325e0ac84230ac9321e08290a28d23013c3484ab18b6216cc5584c6d9e1a153257cc5b50b6600fc57c4c5d841a0a0485a47718702506a251c08f01610d9610e87371a410ae637686df048e0c4497e42a382960394bba82a083b7196c32a82b903b63c9c36241db83b619548ac90e5042234820edc6e50dbe344c0ed42958afe128a0edc1db0e7504a61b28cef02520c6c2d885b51d0204a41c18365054634d432d86630b5e16c40ed829305660dac318412982520a541d08d0286d71b942d785b10dbe390c39d4295852a0e4c151836a8d2301042da85b30142041c01945f58e9a124e336867118590dae32d86630526076c68042a386ca1b9432a86df0bde456439d905c852b04a41b784930b5e2c6c338838106fa2b645758771058e04a41b786e50dd61bb436f835902be48020edc5b10b6a08440f7412989261a4414a8cf10dca1bac37686df0252321c0c6920082a31ebc0d0412982520d9467286ed0b5e16c42da86df00920c7c0a08cc903de07cc145904f20a207d41088c5d19b60c3c67b80db12c62d847da85f5054504a62d885b5025233241c981f282530d94672833505ba16bc2da831f190e0dac094808702a2076c636436b85ba0d9467285af0b6216d42d98105021a31b4a0d81db19ee022c2e98cf307ee3ff41fc4129831a064464b8ca718ba0364a2a87870f5e06840949442852b0a5424986ed06d6488466bca31166e0dd45364a3186ee0dcc53f436b95b20ddc52c429589260d9437686df061e0a542d886df06ca1bb418790510386196c33181d5146232ec1b5975515d60dd452c4a318b5e16c414e82a7057a2c6c59191050ce23ee451842958b62414432d8663009e24fc15382949463568cab646918b62124c58f8691072633c2348c5b10dda488487c898a8927124c1c78a3089271a442d885b504ca07cc2498cd694631bb4951469194620b342d885af0d220dbcb7e87f70ff6440c45887d1233230a2348c36507621b7c37283650d221cec39e84270b6216bc15e91aea1f30dd456046918b6243e41328690a1f316c42da82651d0307cc66b4a318b6216d413281f319ae1b9436f83650bde1cec13285b10d23046c8c744939316078c5754365892634d488c84930cb6198c32a8e8121f228c488c83310cc61bb42d8829d07460d9415e8c33175e1c3434883850fd543e6518911921f2056c249865b0dda195436f915f043246441a3969520ba1b0c8ac82c3084624fc0465191843243e40ad835123220a9c59151918caa43e4249865b0d864564161806f084624fc822515f8caa4464249865b0cc63a062d785b50d8a41741a6834703b6096a518ce81068e3ed42da85af069a076c88c86630dda16c451883a306ca457c1b9849d1749457e67d9119892634d4689915f073e0e942499119220a335c8f88d02a20b16bc2d88b1f164617c458d50f989261b9436f8739220a43e28c7cc3503c62c928afc65b0cc60e941cf8292a20b124c32a865b22bd43e682e8d349953305c2f88c20994b3294654505d9d0216bc2d88a3525fe30ca6b0cd610826104468a4d61a5c63492657c5af0b665052652cca50ba632ba665cccb1a6934ae33894f1246d344e2d885b52805332e66b85d31a25321617f940c946734d468285b91985124e2d8918f0e6e16bc24991eb084a168c6654a318cc6195412d4729af0e2cda249d18f0e6e19543948d6109260d3c161936e89271b9432d86610dd6) (ReplayFast.packedGroup 6 0x146ebc188b885bf271453f82df14fa03fc52d85ff131617dc28d82df14fa17fc4c585f7138a29fc343832d14ea19b4b7387450b124f2a2ffc33f14e60cf453886e1086e0fcc7fe451b866e3df216fc33f14e60cf453882df245a262a16fc0ff14b6271453f833d14e21bcc53b851b14f60b7c3439237115a440c33886df0e0a42f42f890a7266a09b4af9451b867e29cc19e8a71065a238c46f86e10dbe1b74601433f865a29d42a089c514fe1c1c1968a75067a29c419f8a7b16e622e445b885d0ed617fc53e87210bee262c351851a8bff1bcc2fed23714ed0cfe4e28a7f0e0e0cb453a857d067a29c434e833f14fa1bcc3b28a77131613ac91b908104610cfe35789c514fe1c1c1968a750afa0cf407f8a5b11ba23843df898b21ee22e445b88bd10ba1dac3b787210e4a17fc2fe833f239a406caf893708f7f0cf4538869d0a370cb453a89c514fe1c1c2be86dd0a361a4645588b924310cf61968a75138a29fc2bf86df0d220cf44c587bf14fa1bcc53b91c30a8648dc5378a7b115e10c434c8619046219e43b786671fe6164424d86c7047e11a23dfc691065a29d44e28a7f0afe03fc52d86fd03ce22e442e83370e490cf61968a75138a29fc2bf80ff14b6237447087050eca29f40f388b9116e22f442e876b0ede1c94390833f0be617f49b891c30e92164407382e306791d964e28a7f0de6427453b4691865a29d44e28a7f0afe1a4c3488a7d0de629dc90992368d230cb478645bda556262a2b9c70d26490cb636e832d14fe4154538904714921a5c370857314ee1bcc53e91b721c629bc9118a7b1316128432345738ce216dc36e832d14fe415453880ff0dc21be48db91d921c629bc3508a7b079210ac250898b0be24e7a196c0ff14b60cb453e86f314ee169c2b98a7b0b7a29c43358a6f2aa629cc38384eb213e594c45b45bd865a29f42b98a7b0de629dc07f8a5b0dc246dc16fca6f079243642de91cd0bde17c4455898b105a4aac539870709d63a0416f97048ae70cb453e869114e21bcc53b86e10cf60af43b286cb0d8a15cc32e91b88ecb0cb453e86f314ee1a4453887310ae6168a348c8e311be13242d1919b0e624f622b9c67111c6237c24d84d309b2136c53790450e820f24672436d8c021a1c33886fd21ce22eca9b8f7d10be4efa196c36d14e61bf407f8a5b0dc21b74aa98a6f239a22ac452913710ba3fc416383372a8a431439285ef149214fc29b812f065a0774ba4898b0b5217dc9d78a7b06de5c921b6c0ff14b61b848db8a6f239a22ac42e9216850b15fc8ff41cbaef215e208bc1171f6211cc7d5411788f211d47d4406580d20f1469440639966019c03480df01b2314403194411872318462e8c59188e318c62783b50ba6019461f81171882040c0e583e3092e509a0e5cc63189e145c62b411780d2318c62783b50d2230f462b8517299e221a032c0df00c63144a208c6118b2036461c8c5d188e318c62785d3022e013c71b8064822f01a42d785b10086283c2dc8c4480cb037c0318c5101b230e462e8c472882318462c8c63189e174c372865b0cc61bb42d88191189a0db44c5876520a5018e62880e700d20f142d886df007e09242b99119049a32f4027809918ba33d466880650b72346c03181cb1936045c643819118ee33f417388a3063633a49a88d188397092465e927725aa31da08bc0e70ae6322c6288069049232f403285b91a36446462e8cd1009e00fc04c90a301aa1bac376811703960c9c67e41cb843600fc37286eb0b6216cc14291052982416c0ac853680c7039c2b98c51049232f488c8c5d19a2013c01f8099214603e412680630f7e1e540e58c8b064e0c7c67e83a319d1072e67a803f039501960738c51049215cc65e911918ba3344027803f0132428c07c824d19ea018c5688cfd00ca1efc3ca83271916072e57c8c87288631dc173812080cb06bc03281ca95a331441d1857301ce314488c8c5d19a2093467a85af049232f437685b10dbe33a418782e116be0c6c0f18cfd050a2b422b9c0d90ae63192631c48718c515ce2b9951b1a0515ce04c86610dd6511c2b94c638b6216cc9a24c61884a3c9a629c3b507bd31460728ce2920b081c104820318c2336239fc4030ef106ae203877880d334149268d050b5e16cca61873f035601a469281fd1a26334a034c1ab0e7e314c0d5890503fa314439f8d051a5a32bc6598c6319a2163c0344c639a261cfa630c6630caa32dc87e931680d301a40328d1318de311c660931705ba532a482cc51035601a4032873f1a0a34b46578cb3287231fc482931705ba0bf467b818118c24c6462c4c618e7e06ac629c9050492344c6624c5183561cfca1d89059a263302413c175228506ae39f8d051a5a32bc6b08cb30b5e16cc4138d15035650fc0ab8c5326263274a478c73191906ae41389051a1246446598d051a5a32bc68a80e71a4a16bc2d9945118f200e499887b307ae11840d58c52904f46444134c498ee644a464a48279a0a16bc2d990b51a0a34b46578cb3189234b46828caf1ac21cfc482882718c632cc0a6833118a231846388c5b0ee644a464a8c9f18ea56b464c4c9f995e327c0ab93131945327e63b847118f931867228d0498a334b46828caf1ac21cfc4828c63196605342d785b300721ddc3d981ab287e316a0d5ccb302fe06aa413cc631966)))) (q (q (ReplayFast.packedGroup 6 0x313c11190b11441179e220866d015e24f4345803f008601149bc88ad10e61ae414e86810bcd119e220806f1476248c4ed8943115a21cc233895b1482252c4a384410cd6313c50e494b888201bc51d892313b601e403f894b137213842508fd6929711040378a3b1246276c4a188ad10e6119c4ad8a4100f601e4021804500fa01fc64c8a211f7616e47854467888219b4057893d0d1600fc02286b31296126c25084671371256e2208043008a17bc30096011439252e220866d015e24f434586b30942251e2bb89b8928711040378a3b0db6074c4854923974e1104057893d00de28ec49189a304461b6c1b9866d070a45ea491c91108822e9c49187d31371248e220806f174e28ec057893d0d161b6c03d807900fa01fc4918a4106fa08b4a27867f19be2882491c43f088201ec03c804500fa01fc4858377189e0df451089231eed22061cd888092230a7401f804312951fae3368c508ecb1c343f547178bde580236dc6db08825df44b246db80de257405789110882259400d807d00fe1c5c38881ed12b6257c31c8e6080df01bc4a3837d1286251c1b7876518f2110433b96550db6300a3b2c0af1272267450b917522561d924a1c0af1286245408d893892ab1104057893d0bde17ccae089309287250c2208955134631663388c51870a55224aac5b700fa01fc33d82bd22c2488c31b494380fa01ec220896518b20d444af80af003607ac488801918a2046c4a183912216541c4ad813903c631c44aa86772ca931c603e807f0b6e17cc31b8e6f1dee0c747914c59888246944b24c518dba11048718964989b02bc00d807d03d65702525c9950236292a622c92918b1309e0f189e0822f045c6f88df308e237ba494c6010be62892491c44118892476164930292370dcc43445e7ac2611a2220c5e7088202bc61397731229179e2f387d3807e010c116837d27ed179e61384410d0e550c62688df0bce0e0c22080af123647344568873123a24a4626866d0d0e01ec00c892302721f4a491c6af015e01e400d807f0e2a15442d1849b09c21accb4885ef12621ce42f886f31255179e05789110882246c8e688ab10ba006c021804500fa24e4686892b03d60cdc4c095452b1624c42f789230e36179c32985ca989b11040578c271236245463891cc984f25f4220491d8882089c48e496d8ed64de248ec587088202bc5b990c5124643342bf96991239252e1be825891cf1c1c47342318d3208c24a3c03f008621f2473c57d0ea521ee1c492a4888302bc220893310f628d432890c5132a22e446f87e112ba5c0c47f487b815e110449990c5116e1dac8e69237193d1d9602180450cee172c3b285ef0fa228aa220c0af088201bc49c8651122a00fc021887a91bf010402180ff06f6407a3b2c043008a4e5a220c06f0eca431445b876b239a22f43b7803f008a11044a3895f086219e4180932708d2289c786894b09365da23b2d0c5116e40241c58709254a1d94037c67b00dd1d9601f80430eca21ec4ce4765916e1dac8e688b910ba1f8402283372e061c94786830111cd110607f8041007e010c22086510702407c43e8994888300fc0218a35070221f2113c76d26f102be2208c2726f222947f880af0eca047c8e082268ecb1d941c0837d184e11049bc88a51fe247044a147d382da0652220c441015e45cc6464441808631dc1a381b1808245b2057c1b1007e010c11491730eca0e0450f86690d0211043e989f118a223fc4d7895d09d602ba3e9c76506de31d46134441808600fc1148a1f0d02195c1538c7709e615b42ba85792c560e4c0c589568363327401f8043045245cc3b2837d143e265434081b112d9089e62688de8363309c3438265008200fc022867526f222b44398d591c923204220844310ea1ae404981b1044e07fc07087d30541314663b8c870de6314264fca13135e32663798c98993b01040218e22993703fc90f4c998086011433e85ce991b257408f88fe99171a1c35a4c4f808601146274c87808601149258c5098ff05d40b98d5898f3046c4c34c77989a31dc1b7876498ef31dc01f804318f208a48b982a7132a09748ae86810cfe22b44b69603130d31e6613865118ef309c8b98765189a28d41b7899d18eb4574638c8a51fe24702637c03f008a36b47df84431fb52f965f28ffc98c715fc0f34c598bee283a3bdc2e705ca1dea628d173142531361be8764984f309c8248c4c914f19b44534c4d989a242a627c6f324953136626822912ca047c020803f008601141538e4904ba19fc3408c45143931366138c478082010c8b74c45879226e2613cc2723a6300a61fcd4f1c2a05d470648a78af6229a61cc3dd2119309e839807d00f60d441be838d0755300e520811b1345030604780d719e603025f4c5510b3d2d7e02180450cfa59542e586f30c712b465f4903a938b3c34b7347bf859219d41b992048f2f10fc2bc4765854e56da2ffc66d217917861da806d102a4c541ef40138b72004caae433f81de0cfa20ac2110836177c31a43f3a2be06a21e9c41507a50296069802b0052028c05285e12c1e0fda19fc417090e138219ec0ef082e121ca2f83f6865b4d9c3cb9466860b4b3407f830485bf44b40d04225865a0cf45388c27067a29c44e28a7f086e0cfc53986e11ffa0fcc4c582df14f603fc52d86dd0982577452482c70449) (q (ReplayFast.packedGroup 6 0x4512454c0171151287600b91128473005c11c4439802e10e250bc0171fd1284e00b9066941f005c82d4033802e00ca046c017011927260f189c8941310042f049f187162f3a44cd545273622624edc671221a48da4e7c5510e2a58ac9e4818d230e22524e4c9e1214a4d3a4e1c273062526e627c84f307f926be00b8423220d268e04780d70f0602d24cec7152c8d21b6337886c8e7f013439f4043881e010a009c203002526560268fb4930f0dcc8bd41f7807607da339c6732c45259633d95ae85630ac4aed4329870a0ca24afc57d245523fe09e88fe92bb1004629403f883200fa4adc711219525562d98ffe929713d4b7f4395872a2f2a4a3c6872b79250e07f924e927b03fc91e430f81fe0c3a18ac0ff06290c4607f83108df303fc37c493982ae05643a0493381fe47ca498c2ab2e6924ae018957c925303fc9c4492385922c2a48ac66f2bbd24462da928e921751dc2c695f891ff03ec090473f81ce1cfa46fc443060921f609e80fb0a2e11dca1940438b12010a3e9c375238d14e602a805109e61c5429c477b829a052c39245138a2637ea3b6c05500a213cca8947659d0611cc744475fa36e10c4887868120d91c9e9bc876d16e51bfe0ac94490dfe1c542af46ff82b24cda35fc1af06590c4e07f831284f744c463640198cf208c48c585b122fe4f7400c827b077e1afa36dc61d2109186e00b90448bcf005c5d545bb8a2e450a2d6c037189111de3c68813018600441ef4467842a0c0c9ef9352888310fc1d983d0873b02140418638873715fcb794391a7d2528a182c0df19290b9e20484111f5909d601c80371a9509ce0ac830484d71c042a493c084cf0a9c950829120fe5462130ce3d02fe36320f6c0ef265106c6340822f01720972057c0170dd21bbc0cd96ff006502b601d92ba80ff554c3e2407d828604c203dc4ad09422df203cc017011a445410d873a80df005c07a9043222a1cea022c6770c465162021c1490a2231b48a388868083005c028914a807f14ac185802f07f100760bc9466803319e434c84d10c361b0a00bc01700320b1407f83812d29006603780410ce211040578019127a0e1411187f106ea242a00cc019008a0dbc00b80ff2d2a1ba401f8043003a0e8c3af801b8ca6197c130401980de01048cc88a510660064455885d008a0cc403e80af003607ac8ba870312aa1c8a00cc019015e45d449c406f80de48dc020406f80de00644ce8703015e245422089a3008a0cc403e801b03d6010433885a7115a22ac42f910310ba223caac898b2b8217bc2dd84fd0e4d011600b8043036101060378017008a010490389868083005c22080af00f601e4020803f0036010c022807d00fe02b49038a21070200740f5830d10fa0a741c28331068e556c50995c10d161d945074117a2ea43fc7fc40ad802e02bc0229207125501be46f8016803b005c1c095b68033311c00bc4670db602bc020804300320074885806f03da045c00b89310cda02b449c86ff1cbe1dec78741ed808601142e695510b95005e037801b00fa02bc233801d221607b4135801680df119c00e910b00de01f403f82670c6909ae7d382751e69045e233801d221600640378c45015a28ac2f88a16815b00749428466802f007400b8079015e248c0698deb003601f40578467003a442c0f6801700f2248c06986db0082010c6e98dcd1b6609b417382e51bb237941d28dde803b0e5c2334019803201bc08b82731426119c2f78c4d12524a1451a4019815e01bc4998467022e17bc6268a2503c61c341398a130ce2006c00b80191246007405686db07060e444ca822308ee4a9208bc06f04e6284c3388117135e006c00b801912460074056846700fa01fc135922307ee18d4512839b2aa627c21cdc6db0082010c44e83dd10ca3934783876b05ce1d32135c06f04e6284c00d80170032248c00e80ad015e24cc34b807900fe13941354273822e01bc4d7846700fa01fc64c8b5f22160e44525426b808a00fc08b806f135e02bc49986db0fa61a044ca846906e6088c21486ce822f119c911811700de119c91182678086011403e807f189e19fc31c85ca822f248c08b89c900de273c03c807f087e138403e8635138617c46374117815e01bc08b8933094201e403f8923087e1384233801d24460fdc133839d1fb1099e057801700f2248c0698df8822f09ac133838304e601e403f806f124610fc2708467002e02bc069803f003a011488583f7022e110c6a184711a7909ce1c18467124602bc00d801d00fa01fc23a847304ea442c0f683f71e51099e133806f04d619d423386db007e0114aa4899504e611d41cd8d9108863e52139c467002e01e4057892301a60e4401f80451bd2110c69d426b80de01e403f8923087e138400b80af01a637e4133806f0cea01e403f8923087e138413582731a3a5b44452874484d701bc33a807900fe248c21f84e108ce1b6caa48995073623fc1bb837d1edd099e3378745094219bc34b842b00f201fc0378923087e13842338017015e034c00d807d115a229440e88730d721acc2f7826b08fa317c1ed96d10b5a099c0f68dd084d7128433780af003601f4135826f2da207ac6674467924601bc22080af00f601e403e807f127a28ec4ed868b0cda119c50484e5094e179c4dc842b239a22b443997890d72256c4888a411346) (ReplayFast.packedGroup 6 0x168c417849b097e2064afe89b68c5300f401c889d10ca20ac74040cb8bde00f401c853f01962764275889d2dc6141a284cb310b521c348ad89fd0c52142416382cd12c6213c4d0462996620d1c4b182c70a1313ac01e80390f921f7441482ed23aa141a176c03b00720cc41a382ed12c5032e467862b0c5217bc342803d007214fc2ad855114422f2c4fe84eb0a0e1c2c41791030bae17540ee83db0fa224ec3558a3b01965d4ca9243079662286c46785bf147108d602f822d119208d443385091186232c46387050b5223049188306918327bc00a82cd09d61f244148954860f232c4628307118201844b591c1059a5b12475c4c50c352316462806112f60e1c2ff48cb8de6154438a87390e7a18a4315834f119647bc50748cb8aa2549c8f780409187230c46588eb120626f2475c8c300c225cc60d837511d5232e461822d0e0a16a401e853f0aa226f42759243105201843e482cd12e5142611688c900be08d443388cb0e0a230c49089a70a12263c4e645098de6188cb9891f5143a156c2844921918624842df89cc9243413487348cb80be08b4464823510ce1bcc3468705118e48c44c7803d00d200e4465882d12aa142c4f7853f0e2a4a444ac95e52972391a465c8cb117224843ad48c78c4651aa433c9c1118e1c142d4803d0072219c29f855113ca13ac283882900c21f24166898490cf231c03085a3130a13241c385ff142108d602f88c9045a00f4034803908de08d446388670b0227942a8871525222564b1589cf00c241f409a9489130a0e1c71f486793361a34382892f11721c1449b8866925f231c3ad838700c22612433c68d0e0a00ec01c87e110ce17542f7874106620d1c497895293370f6c1ee89e5131b15444ac4937807a00e429f855113ca13ac84692890a0d08d6116805f046a427c45c882d12a9148e41b84eb0a4658ba490c38700c2264a291c3250a4523be1c589c8846b24dc11a899b13dd08d649b82350a7e2314490894f11de42ec8e08383189a25ea490c03d0072248445c882d0a1524868e0898d05a225ea11ac937046a0d1c93c87410dd217bc31189ef131a22ec88187d128fa248211ac937133608d44f7499b918a16fa11ac937129e231411a86e9131a23be45b876b03a623ba4c6c8c5217647041c18bab12f524de2a885390aa2240e38a9291046b1bcc39e87390c520d3c1a6808d007a01a401b80390b4603cc6ac810923c5017e116823513ea5dfc02f8a3e8db319dc2649165230218949d38a1c80c30e3c626405f93ea017c41688ab239a554c4d8405f93ea161c02f80612aa626c433a91cd173e22b4452854d10323fc441e86d921ee20142c14235807a00e411a89d3120628fc84f88b9105a3a02481c955105a22ac8e6898d136108d64648a15060e26c425f867d0a1a46dc11a86e720c64154ae58a3f2c6a24dc48188b313350c1e4aa882d060d256638a93c892ab00f401c8e80925f0b1c17648fb869e0d3426785a4919300ec01e8d2a8ff300ec01c83732dd1099e8a68ccc845b23ec133898b045a00ec01e80391a562834a3e895905b30b240e34267845a0a9c464803b00720df4839838d23c2436c4ac8267046e0b1416c80a100660e9c19882ed0fc222ac8e689ad12aa288c0e988fa845b08b451783972efa2cc43748a2925465baa116c7f9135a19d411689c7125e1a5c81a898b044633024f5c681189d1fe64f58a290ff22cc451747f98ff2288c3368681045a271c4978697007a01a43a886ad086240d4333898b044233061c48cc11d2d27ae3fc8a2313d61fe41168cc50d5a1a04464803d00d2313e218857725b2313a662c7f9144626344f5d379115620b47868b9e8ff300ec01e803911f634ac506938512b20b1c0e346d9806e00f476845bf857a011431181d70d9622a46238509869e1d02116c4370ff226b433a8cc5045a288c34e8037007600f401c874d115a22ac42f8819105a1f842df84470a12283424d86d905de256424794b9240d1fe66628037007a00e447d8ccf0fea1fe441687ab1d020624b4989ea999f08b4511869d007a01a4830892f219e262c6629174999b00ec01e85be998b08b4511803d00d2433c660898a845b08b447d866d006e00f401c874f115622bc41687ab0312057c80384e90a1108b6662803b007a0dbc660898b045a23ec1bb89591a560b4450690d30cfe4e42662ccc51316330401e8069198a262c9af892f198f5e348ae4cc5807a01a4662935f125d331666288bb085a00f403490950d4e43145174cc590be10b4336803d00d200ec2df8a0d0cfa4914497906b10b61a9c4ac8a2f11f60ddc1c5929e99830dd447d4bf383e207cc045803107ed005e00b8bf282e3005c0b8432f802e0cba65ec01723f532e600b9214946f005c51b4279802e09e265bc01720f532be00b97289947005c81446cd802e1b32426c0171099327e00b9296993b005c8544c99802e5d8264ac0172cb9323600b9610990f005c8014c79802e559a63bc017215531c600b969698df005cb194c5f802e5622629c0172021313e00b95c8989b005c9f544cf802e133a624c0172159311e00b9138988b005ca824c03802e543a5e7c01722292f2e00b947e9757005c8154b5f802e410a585c01727cd292e00b93609483005c97d44f7802e13da51dc01723ad28ae00b91a8944b005c7204a21802e))) (q (ReplayFast.packedGroup 6 0x1944562451b8462262a066c2d10a3629d40668a7f0e12238c0538857114a3fc43f996870eaa29ec524869314e23114baf485785a2146c53a88e305a631bc16891cd14dd146e42b82d10dde0b4c05380cd14fe146c45b876b28fa17f242bc6ef05a20b4c05380cd14fe146c45b876b1492215c53b937914f6226c2f7861519ca262a44dc2d110ae258453b485785a21bbc16980a7019a29fcb8d851b8e125a1c42b8a490afa328c53940cd872e33b452482d1014e0b4c86a86a1131607cc93140a785a20e0c67b8c7914f6029c524838b14fe4a148858a7d2c0a262a053ccf705a2029c5398d0114fa151467b82d1019a29d467b82d118f229ec6808a7d014e29cc374977d14fe238c1698c6f189229bc6438ad1239a5b9c2f788a513163fc4907909f07de29c2066ccf705a2029c5398d0114fa1c0c63c8a7b0dd21524066904714fe2dcc45c851b106e21744c085ef0e4a262c18e9261241d03362be904714fd029e67b82d11a0229f463c8a7b0cda226c471838305a60b543748d07014e262c4c088ab0e89029e352920f18be033405381969a0f0e0c14e8d091316341c9074d0993022214ad44d0798be0fac45081351475226e1688cf71a0229f463c8a7b0bde341c29f87030e4225b444d4d0785a233dc63c8a7b1a0229f48e58a7f0d0e1c0c471838305a61bbc3368d0714ea263c651d1cb14fe238c2bf8ca29a0f17bc37786e9275a14dc2d182f3026a2d7c02b4ca394e2328c8034d05826a0572680c2d119ee31e453d866d209229fc343834707061ba4371873b0bde0ebc14e909a98f333dc16886ed05a61ba41c1916314fe0e2c52488e305aa1bbc6248c790ad6555a67bc6e919ee0e0c3b04cf7870233da67ec41d09cd33de1c38cf307060e1c1c28a59068e0a9c1d34cf5868e0eaa679c11b158d33b637491f899d73c5c01949558aa2168a454c95509b2136c454861b05820eba674c8331fe20b341c3913c99cf03fcb4d4ce5a4ea431200bc04f002d338e1da880310164cec1f04cdf8206103c786814299ab082401c814726610a1e11e824f050d029e05080a7052d334e079841d296d334607a86c1084a1382667c0fb284d3336964920b24d93316164811f2bfe33fa660c54116e615f48134cb98ab6223651d8056906b16a4385854109d60f744468835211907be0de81ee989f2a3c1c38a6e97973aac2c68e989757022c2734b9f81da02325cdce311c4e0c7c7044a399d923d942c78f6286570b34384832b24b928be07683ae8423014c108808c945339740b98ef294470f9cbcb4a1b830a060c70d4963899613140464945928a35ac76581851c2d25164b18181128928569a58fd8942312b424f8a98941b2abc54284a1152527f61a3938b061a09cc93c49ef871629224f2c387166527666c58e3902fe3b4a03dc07b255e2e6203dc07b16de129c5b549d39d3e3aac3588eb4939b03444ab49c99382271c1ee83871801271e1c38be693830e1c60e49b78e2a26da4dec58d0b163f4a4dbd66b0e7126c601e803b006e35d24d6c9ad173a0e1458949ad870e0e2c57049a7a09607024d0c02f00620b6a4cdc4012339264e0c988d101a5261604580870abd25ee1638b3680b31a7402c497386e624b248ec3711239258e5cd8e3292b30cdc48c495589b6136430d87410d820eba4a9c1bf0ccd2546279969e86b7088c1c4835a929f10ec65c49459c2e060c6a84941866e1c0c392493b859241023f3c7e70a2e176249cc08924a124de10b821d062524be8ab8ba492430b2495344218c2a5b221eac22b29e50ef621083bd07a91ca6394838707162b22481c2292c1123de18782d303d5090e0798243013b02749964143828615348a3807c91d7039c39287210ef6446a472c5af0de61bc2467c67f28b1232e0ac94b49193040c2888130818b11d406248c58e26185c461c6f30e75230620b84872a151fe641487dd023e248c9ca85048fcb0f4ca3696590a651eb608c833106211ea6064819885df152cae64267899a5072116c42f0785062601b803b007a00e47108d4d08c2387a02fc05f06fa0dbc01d803904ce0e040c488dd128208b48fe88ab0fc20b1c177422d845a00dc338866d130a1eb44c9418987020dbc0c488d52c861fe20c4c22d04ce0e041b7803b007206240af82cd038e1ea23d6d6ed1702455c311845711851ea62d4803912a210c47fd894f0e1613acaec8860831300dc01c81890f521eb441988b120023fd22e1c5a90e16230496442d98cda48445b94267870215e416c836f0b86099c3f245c3845a00f4034803700721bcc33f88c50b8640642e4905104a635e46aa8da70ba624e46cc948920c60f9c1f694848b8700ec2e148c5845a00dc01d88c30b87170c1298f0a8b8700dc01d803d1aee170c6ca48c38cfe1bcc80c85c920fa41441298d991af2174c6d347e591ee26144a98c2b0fca1fe216cc03b007223944a282d912d5230627595d890cf3c3c78485d31df1213e388873c9057188c4b046ab8be20bb2314c0f309c1142620e84e084cf19c41339198860f19ec80a832f22c90bb644e90a5213d08d68f788eb0b45032e14e805680bf017c464822d007a08d41838b311436233c37985090c56032c4fe85510e2a4a4439e89631196168c1a789d9099e0b1c4db82ed2ba62452065c6f30a1217bc598866d01962cc431489d912aa) (q (ReplayFast.packedGroup 6 0x14f41fb88c51cea105480f5027a01e54eca4c86af09ba383a80fcf691d220c7c7985019831a0eba6becf55269235f280acf3f1ce60c7479c50119ce6413c7164bf38bbe2fca6c3c0ef1b0d402624891790cc2196c24a436386c605c437850038006509a7f6cfed110d40064438fff8f361ebc6bb4fed8f3a44a4b374ef79f7e3bdc7a34fe9880e21f26fcced11bf13f96216959f091d35566aa87b69fb31f14b334fb79e9e11c47a54fb59fb24cf47aa4da59faa36942218fb69f6727c47d9838517613ece4f88b249f631fcc84b8c8a9f5b30240ca4fab8b6616c4330865b25dd194e329865905253e9e3368fa69f1b3e2475781771ddd3cee79d8f8d0d623dfa7d4d49505b606fc12d41d783ae233a7d3cab3149e29d448d8a629f2b3bc46d481751d613e0e9fd863098f30d1c1d84925884e43d2277cc7909de24927bec0dd19d93dbe06f80b281c703840718f4e8fbf2cc48e98d5f072e5274b3c81550fbd09861308ed69e273c4c7154f5ba30a3b4e63f8ed31c213d360bf831f1af534e66ae817f1c11230eacd9323118534de69b8d389e932fbc6c34f45883e4894b2c95bb0de637aa7a0c18303023562794c145027e3822793c40d080e3eba791c145029638c2790c219187d3c6e4a986f09d173a2c796831f1ec53c6660183149e2f36b477a817f1cbd3c4e75a817f1d55351606c80df1a893c4636f90eb0e753c1e78383aa9e1705fc6c04f07849a0eba77fcee91b3f367c0bf8e529c1f3bc46d48fd71c1e396a744ce891cd13bde3588fb29dab3b5472d4edf82e606047524e658d0209143334e4d9c56274c72681731cc9226e44d8d189a6f039469b4ed59de205cc7584b9b97363b548c1417982f205ec6c64ed5973605cc769c17f1ac93b4609f814b1ced3b3674a8e730d623a2a765c6811b3308ac12e40db9b32036a763c9032636097275fc347061d3af67788f8b02ee3ac271dc17702e638ea75acd811b5a1ac46cf456580ee01cc2b24eab9c5a397c3588e529d2f39a47648e89863e3aea741c3a506d5399e7338eb9063e3b1a740c0ff05fe1cea73ec20524cd39d67eb8f530d623f92737c9751ead39b621184e682cb43bc0b24df99b3e236c6fc407981da01e2732ce2d0d62397a730cee91ca605cc7554e479c8e3b0a633cc671de139364e98e2b02e6394a723ce2d02e63a7a715d0591d8507be82881ef062536c67158ec09a8335046d84e2b9afe05fc7154dc39b863b52722c22b04f139061158a169c7f300c1884e398dda5cf2707c17f141935d60248d749c17107cac94d6385a60c4a6afc0850102158a6aac40308223d2267bc24f2311319e6b18e0f02ea355261fc15b06a122264448c3f19ee357c7054c41982a19b487d874e987b43cc6218c67187a05cc62047818f02042a71bca6306e629d2710ca7d06e629aa3f7c14b0fdd387e11f82510ccd38661cb81949b873af43588ecc9b67194cb654d899b1236cc70c4d899b12060c0c08d549b6754d46b74a818d5e387a508cdb31b8528363578a0d1422129c5404e1fa85a503a12ac41907f50906120825483ef0b940fb4e1b8d0211aa6a0c17f1a81385ea5281989c2b1a1c7c14e138cae584a680cd010dad38360a292669c0f0554a524e058f0653a26f9c66d1ba34f2c8ae4d53807200f401b8d529adb52fc98f8dd09acf359c6b64d75809a35d26e1cdc31c0a05047094df183ea07c468d4d6781ca359a6b6cd6701d203846b64def9bde3d6c73e831f1e4137be6f78e75063639b26f7c31d064e3c626f5c5b322ed37a60738049027e537ca684db9809236e26f2c495092210d41fc42e781ce068c3d987b50eee1cfc1734ddf81ca039c7a64d9981ca366206dc0db1b31377607380d91bb936ce0a28db281b703a406d4dd9a97e00c40db932091b7023c08588db0f61375e04780370eee1e0c0584dd39ba63d142008f489ba710342038f409ba316d43784dcd8402082477f4db98096011c6dc4db7809236da50ac053041a02324dec9bd142936de0238db6988b31148d34dc581c6039c6b94c15982a1b5a6e1c147028a04f47324b9f809e2e7a46fce9f1b02237c7a341d583aa0d0c1864dbb9b763f6c2038fc29b7710442018fce9afb376c9868d809acf359c06f80e71af9359e6b380e31d7d34e669c8dc301ae359a6d9c14b027e381a6d3c04f01d602326ccd2eb25ce375a60ac5f7182934e606f80d91a71365616982d51806317c1e14d918d4a17b206dc0db1b89362e01381389aef05140d04d6180a635826bac0471b7534de06d80e11a6d35ae13880c09ad3054ca524d61980600cc0db831482a3030c3c38150835701340d54cfd81de33f26a8c0f309cd353e1dc80329a9b19fc6a5c6f32031350e8ac82b312ad34f611186409a77012401c87691a571e6c2af850d110d34a620c852b02aa1592692c47328ea1e3c4ae4d2181c61da43bb87870f0652b424f80b285f703fc17d86f09a3b09fc75d4d1b9a36347410381f91e35347668d8f1103fa3cda68dc1fb041208147894d199e3a07e479c4d15836e09fa689c155146d343e10496269a130a0410681ea9a0f2cac5ac8389159d222661f81831111340651a84ad094e2eda67bc17b02fa352a61fcd69187d21f623c887c97972f2c7594ced880611c443e4ca39bb611cc7a54c79924a11d42388df6913708041028f0090af) (ReplayFast.packedGroup 6 0x39a47f68dca815b34dc6d588db1c01001e6208ef48003001c1fb80b70846512435793430a1a52446de856709ce01cc0aa845b08ae10d410f829f015a1abc21193431a6e36f4a4884e708ae10d422d856700e610b423794490a1a1be400084f3196e14a42428f1a853f172c0e88cb6843f001c05b86af1b7a0fdc211949109ce115c2b3815502b64aaca2493430a1a121c2e895f7043e105414f40ad815a39a214fced3015a356a10fca811eae3a5477a8e5f01ca400205bc0b70af20fda107cccf01831e6c3d78c22816f001c05b83f701821abc09b852702aa59b469484550786118c2968051039643240b5818b031a094c24893cf0b961be49b98c0320b2416a060c0b7000e3ed46948c730a1a10fc3c28e2a816f3b3405b8e2b027e0fdc23080490a1a3bdc9dc803d2932094c75588870f421e6c85480e5213a03040ff8f0e818341ec3b440b7887e3ad4766850d1c56359c836813f29323aac78990851845003644384770f41001e2ab87150aaa0fdc28680070a5600342bc8e810d5e38ac9a1843f08ae02dc69b8edd04ea35cc70e8ef51d863bcc7738ee11b96081c23c820f19c6047470240b79c56005c0fa86af1b0e11bc76e82751ae6387477a8ec31dce3b840708ce301821e0c08e80b6841f01343b9806d1012205410f41b98406082468d83171df5030e61191410f6103060268a08801b1abc2aa83f7041e4d0c003852b0e2a3a04286800d1cda137406a80ef08de0304000c1b9000236047a58f470186376a0dccdad1f9e3efc0618e028003354c7938207037200040a28d591c9236d4061c95d011e1e3c061400180121ddc00087690f16203c061895d1be906e60048e4f1b3a082c6fb81451bad030629387152cb21bcc472873b05e6410c94c8f44801b1abc2aa83f7041e4d0c38a8e8108ae354c21f80070a56155c0068e2d1b023d2c7a38dd3028a05fc06f804d1afa361c00b846f03ea1782006c7151d02115c6a9852b0aae00346d68e5f1f9e3efc0a2817f009a1004bb381f5053e005c0608e02801b116c22b8d4b0e2a3a0421f81b900190a3e6cb817f1c91087e1da933b07c5082e727817f1b3906e608685270e2a406439a899d25320bcc0dc8ecb05b500366a9852b1da600340a28f231c2235647248e4f133a0c141da81b90f06388c405955c801b081c2958f2701ca155c1478f271d5236747d783050b5a1e0c025800d0012202c79580172aba082c784420f800e14ac1fb87151d02155c2aa850d041e15e204fc09f1ff5083e6dd8eab028a00e47da843f0f0a118422a8ef7041e3d3c7db8f571e96039c2c68ce31045083e21f8fb501ca083c7ed8fcf0b1a11c4302420f887e36ec10386b11f8601342f083b50ed21dcc23784ef101e202410f8da707c6557410a820f10cd1e166dd8eab028a00e475a8d671e261e343c28f4f1f6e16346aa478d9fb63f3c2c688208f0b081c358828f1f85001e1fb87151d021554357850d000e38ac73493430af2115c056c275009235cc70e8ef51d863b8409e8887040e03844b840079e860fdc357857908b6115c6a5855526861c5474085570a1a001c3c2813f009238b46c08f571e8e221c06f817f081a1e8480880ad1a760b7478081fd062e3c523c2c5550e2a3a042ab850d01ca04fc21f86af26861e146d68e5f02fe425a3c2c0e5027e0124357934308ae354c21f82070f0a1e346ac8e49081a1dcc3b491290f3604c400780b48f1b04fc024888702fe1e84a708d968f0b039409f86af268610fc22b8785212e35623c2c20701ca04fc4438d3b0f3610343d7810b1b2d001e7408f291aba39cc06f8e810d5e3a5469c8207000e1ed40854007806e1e340d58e85000e1374460846f295a3702003c785006e10fc22b80b31cfe001ca704f438e2a3a047558ecd027e012428688870f42426c85490a28027004c7a150a99e9e3d5c0738411015a42961298f00a147426c766850d0e2a3a0475588870f361ebc09f8d671e26068c7a7858d1f69426e766850d07ee1c547408eab110e1e6c3d787a1007204fc072909b1d9a012484e8fdb0af211847df94df03fe094c787509d840e1ac40d587791f86103477b84612971426e09f8eb51e26042a84bc1a1210b1ebc3d8879b2252522c0985081827e068283dd4df081a3f6a740ce81259941b6715850d13a605d4766813f02060b7c098506b8206509a833d1490921416ea4a82db037e06f4765935d0bd61ab282cc5c505213c4606c81a29217039c4854b11828a2c426e6c6e51e2125ee166897a904f037c41342678d3a099a02fc71d00bd031606e80c491930534464475f8aee1d7a65ec66d2f11252e1028dcc83ab0e040ea442f885e5af20e4c69d03911c6637382728c571c6465e41d78c56075a21ac435129501be211806e943f08a450f400b8076002a258c66f096116b606f85ac9623037c58846478d0a191a64ac71b192931c607f8c70991b03fc6464bc997ce12845e4505586c20eba829c79b110d41161c092cc87ef0fdc0ad90452a7a159c2118e74a08b41141fb87371ce9411e0cc957b021a00ca822c6af201e54ec26e5043873e065a147c04d24cd087e6d3943704a60a3c10f43f787ee41d2815d6c30e9d40a6379862b0e75409e09e8d3aa03f4894a5c853c882b063c1d743f78d5e13cc807953b2aca137481387c5010a524438a83af031a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x202c589499d984219445cc499b956625c63288a7492a72f5424f8bf4925f36d41378e268f871a643e14925ac1a4022482c38f03291f0e41087c291b7046c53f40b785b602dc6cc48cd8d3e5c4a433c69d093103864338ec101c235ba433c0e501be35fa411c1592cd9208621384230d95202e19b8328869319e41a448018cc2292c7fd4023804619842da85b30fc61db465b45d1809e015424842b59f964dd479842af855e0ad4046402380461db42e847f99f4a3b6c2c68f988fc713ccb8a47d1894a1b2a3c7c67111990d860cc836103251e3632e843d1c26511c364474b8e9622da3accff10eb11e0e33c96888d07099c32b917c869311b436441c78692023202fc3ed039100d6028819280475dfc1be8023006a017c2bc974e80bf00d40118579038e1c5413985570002188cb2c87370cf645fc1b787491ea63eec72d8f69115a017c0a38205220624b42f7802513160cbc7d1887f01aa266a011c381006a071c38a85570aaa0dbc3c186cb260a135c341878d0e6a0d3430d949700460b6c9b9478d8e9222947f883af07064f923c1c0350aae1db43c741c786fa0e0438a803504e60dbc0e385790f065d3c29f878d0cf645fc2f78737075e0e0c1c9897b0e9659f44328b650fa22b623c6cb79166e30ac08f88ab105a142c1e283c9125d071e1b785550aae00d43c1867b0e2a1e343b6878f0d9630c4ba6915909ae186c046902912f6071c5b08ad90ce2088c1c289e6838f047c9dc908b2a3658740e3478d8cf61c544d28b370f1e1b2c618974d09ae4ee4845861b011a546c814825d174a070c8cc897b11561f8467f47838cf6155c2aa8a7f14da1e343c18a8e8f1f19ec311832f09ae02ecabb846d0cbe518c12e478da2fe2b042d486750e9a22943c686c522b21a7452c970915391e362f7862317d62aea3c1c90f0e2a1e0c365915909ae296430d808d2052316455d4783921e188c1978abb09ae19c4872835798a2296201ac37d006a1e0c1c0800106ad1e0e2bc800106de2f5433a874d115a20645ea8c210e2a403c13984dd17ea5e54581849f078a30b47289207255100d61be80348baf0b1c95f40358702000401a8357a59a0d5c1b7892c89671f8495f4357966629ec08f80151cb900d61be80010e2a2ebc1c08ac525522d9c164836f0a7e0d5c01a83af06621cd495f88cd0fc619c44188c2d0a160f14afb4035873e12cc01a873a86af0b242f787310e6e0ebc1c1874b10ca12cc321863d0ce20d5c6168833118a1fe41c98c190da22c8c0f185d689670e0caa483931645030e1d780c90c35001e33895488003000406186af06de0e941b584b3000e34b2259c5af0b621abc65995851a3e30542c68d32800f1abc2d8836b124a14fc24d8423268651242d785b109662864003463b8f0638c2310c9c716f901e602780788a4b0fb4019445588aa2f242538bb887ef173c6cf42878cda21a2061c0c32d32030c216800107420e941fb86af20ce4a34abd90d7049a5ae4a4c818b0ba22494143904b144e37bc6e285250b9e3a5a292c5251d2d17462aa85571455030e00083a107ee030c12685d102b231cc98981948ba315e470740c380020e941d080c3145e4ee40c582a72cf1173e2c68e5d02fe36aa292cf230342163472e87b31ed63f3466a8fe681870fdc061841f00020934236843119ed030e00083a10332030c00044638cda54048ae43f787ee000421183a10d5e4d1c503842d0332122467b43f78002108c061c15500a228aa000c3f700021b942318e4308461494357934300d2030c69a8c5b120a10346598c910092320c0318069007a3ca40bf926681871abc72184232686196c3308cf126da10fc62d8cb30186320a292ce81289112ce2d785b10d5e2a04ac244638d5e000463d85b50b66321cb5c4455895a2f22136cded04da09c46ea400d8806003220ace73063a3cfa056cd952ced00061fb8579015a000421396b90d5e54f404386390c76055433e871b210e10c40b3816b0bb64b6462f421f953a2a6c3288a7083ef3fec7fe843d01a506f604b890a815b02b400087372032174208ac40324cd02de6739494815f081468c40ad87ee15e41fb80ad0002155c21386af0f1a066405784552efe0e4c3b680b70176023205bc6210d5a3992057c5d10f1a0fdc056951b01b6115423184610136000439b949914221cc438a84270d5e1434237928d09221494378811504a602bc0c485cf037a18d40fa8db91d1602dc3c788870f421e94a6f877910023ef42598582816f382473b8e7f1cd639c420481f6815b0fdc2bc80010ba2105421f94990a1a02dc1fb80ad00021cdc2e894990e62202c10f45dd8bba1ab2405cd3908ae113c22d8715075e0e4c843816702d64dcc4108bf3101520862428953015d087e21f80010e6e1744a4c850d14220ebc0c78d37043e0682056c3f7015a15e23c1c17f1b0902b600087370ba2526421f850d0f06000421385570e6e1744a4c80ad0f1a03dc1088d3910171e3c0bf8f4d1b091e3e718831f1c4d1e3600085d1082b1cdc20a47859e1638b2056c3f70ba200042bc843f0e6e526428680ad0f0738746b98e69075e3fb40c78dca815b359c508850d075e063c10f80ad1bf218162c681a28ba30fdc1f1d3b90af10a7e7708d251dcd087e3d787b10f3644a410f94e9210a370210fcd59110e357205bce1d1ae6) (ReplayFast.packedGroup 6 0x6e40ad816f1e9206e40ac815b00660e3c1c9838302be0ec41b783811afa0f5c7da8db487af371411b866d1d560f5c8e48def162506e6019838f072606e43978735073e0d1c6be847f259a222472696bb140a374a23fc03307260e3c0dc839f068e36646be834d1ad2063c8328bef146e252c6e28ecd1d5638041eb41b980660e3c1c981b902df05bc1d842f193a638ac0ba8eb482df41140b741b985e200cc1c78393031e0ec41b780db07020494508847f118a1c4c5f789850abe28dc1ff841f1aea17942f5907f25ca06e43bb87b3035238ac6da447f9422036c6f882551bc635d47558e2b007206a46dd8fea88730a0c1ba823685e300cc1c78393031a50041d8816f87060dbc1c08d7d1c9a2ff46108b0f16b62e645f1941f269d00ce23f82bd00661cdc23f816f02aa3c1c0ac83ab13825b341be83811afa26b43e742379712375c5ce416f806611fc213872b0e6201e4069ce17032d00ce23f957b01a600cc87482f102b636e4612403381a611fcabd8033084603d49a3861b085a05bc0aa815903325b342438489046e10e40b89094887326b46548d7f1c720c3211bce8319ed05be01984230abd00ce069847f2af63eac3d4815b0e5e1cd41a389c9074a01e406880cf083250340199363114100ce0b78237254610e46fa8032914326b465447a9aaf631340698fab08fe55ec3d4815502b206540cc96cd135a22845fd8d7f061a258408982d30492092c11d8a41128a2ab25fdcd7d19522514245848d1c3d22864d6824d07021f3c6be47a981a611fc3d48195032e50040688c8507551ea6069847f2af6381c45081992d9a1ea44d689850abe4c4c51b841f17f632a46bf8e3f0dde3112654cd991afa3dc473c8e331eda145c1eb4bfb849a0e041278d7d2cc62fea178c2c1135e0bc2642c24d070236e46548d7c81a711fc6428195032e055409c80ed004e0a9c0694ca98396319a642c47f1c0e27061538cbe88ff11fc39b83ae88ff55ec1d7815b0e5e1cd41a68347075a272400b847f01923eac30d8a37083e32144e09363032927061d680d10d960dbcabd8c4d135a35f45fd8fe52c9627046d64bfba94615e46c749c9832e35a40cc447f875e1cd4397815b08fe065409c8111021e480223fc3af1ad2066405f83ad0d960dbc39a872f02b655ec6268a4b13922fbc2af9679083e11fa4e4c6cb075a0dbc2bc8e751b69271e5598a4f207a29d24e0c2c5135a057c336915d240a22945ce911f15c1193e703967888ff10c4afb94f52c9611fc9f1825488ff0b146e4815f241e11fc5c48b9d172a2df4355898a88ff11fc5fd89c12c2d11fe70a866d22ba190490288ad1156193c4e389c9103a440c702847f0da237b465485d49c0b16a444795c50e0a3002701c6ed14964802700c5171ef5378e5fe8c21161e2f8c4778c1892973dfc79d8f791296378a558c65b15621262178c69d0ba2380417886cc9c03195c32e86c29bf736e48034df981fe0c446fbc6e90e7537d637791a69bdf16045be886915ed37b64968b891baf16045be4dd3a6c604e42da8661004e285a6e4cc21155e2ff45f18b992062427a6e2cc2117fa16045f14dbd839615ba6dcc6e10dce1cea654cca91839252e2398be28373252c0dc8f0303fe3cda6dacc2117fa306c5cc4dad97fa585c5cc4da98cae197421895a49ac3152c5ef4c1583f6081478a40d79a8a035c6e54bd38836519410841b9840e06e25a8c089010213924dec54b0a822d5a0a4cb51137a05225a8c9bd1dd9189631386250119266e43386190781228e74c858b1d65225e260869d2952504a1aac7330e5a1bc20a4cef30b123ba2090c149024108e621b8e41182906d611c8c5f036a0d54af08ebd05070a0c55943559f12317c0da8f8d153e2acc3838a751b320dcc7578eef06aa228c7d08e590726266ca008a4f0dae3a3c0c98347017e3d9c18f889689ab143c202854c87af047c5a84283953e160454941b582ce05ac13c9565036a0b4cab081cf1ac256b418741b584f208acab28c5f285e06d421886810ada13543778a2707ae07441ea958f04b60a0c82543d79b3250bc5e98a27086215b437386e12aca530c39c41b59b3206d41eb8bd2926718044994d9fadea1d4a6ced13325d1366671b837506ee2cb26cbc375050d36564cd86d6955b2acca048a4f19ca2ab26bfd017144d35f67d38aae9af30dcc1434d6f859219026b3c0d901f6356e1718aee9aab03641718b149a830dd4573838b175d1e0606f87809a773bc40c18da89a6b3bc40c08e5a8def1bdc51a4d29a1f22a9a692ca3106ea2cda4a9d25b14d20dcc53d445581e61f1204ac45512a5024e04a809310e9054606c815097572e4c49cc11b18250e3649c974517560d42119c233071a444268dd2790dd2405a678c2bd18f1338e5188a6c99ab1bf42a59776996f107420b83c28d831b041d84b1996362b8c3288b18847305b411c4c9188aa308226bc1d100890d2e21b8e451829071e1a581c689a3135c268808c990708ac0194c5f9de23f742c58fe283c3073c0f04c5983860112620c5411bf5308e33a891a982b19ec8614bc991b62b1a056c0ff09e602b25dcc6570cba1b220b8c6630dda05c4850485790ae28d2581c57f2482318a517ce5d1b5605fc7794a19859a190242bc85714f528266a08dc893cf35e4712817f1d71202e5ce8b5d183a)) (q (ReplayFast.packedGroup 6 0xddc1ba83ab166e35244e495470b0250dc51749cd8e1e27344f2897b14375c145d249e58e1e1a4c2c0909f27b63e9469888b70cda594c4f249cd8e1e0b3449689cd22ba286c45592a716c127364e68c2c943724b4166866d22ba4ddc62888ab0b4e1f8458d92bf054e5b92504ca0514122ca45bf82c72e092826166892d2e0a2fb2502c37706ea2ca24ecc38119e927362d387e6938f1c4c37992090c2e563c4629203212208546ec485981fe0d1c9419203197107269939063039116ae33a87f089e316ac278888e8507216435940338066096e5988a2682df1a8cacb4033806650ac0b74033806605bc12d8381057a31e46ca425b806629d40b78ab3153e1c1c1c089cd149e5d741418d9f1176217c12d89c6939b00cc5578ab3153e1c1c1c482272d0d096e340822928fa0a9c9f1825b15565024ab749c7955e2acc57288b70ed6473454241138712044a4c1c6e90e7905be4c1903302dd266e5259680930705b40b7c03315662a7c6cc816e929705b486786eb200d23361c190248ca73e1c73d85111f1d00ce81a8032878303444e688cc83d30acc4f0889d03ba17bc3299158806700cc4a58b9d1712260c4ec8a27138e1d244528ff1213e2df40688437175257748cf84c7184a15e437086ef0dce13e413c899b078207a499049d992962e745c4870700662b8451389c70e9222947f889ad2d0d271e1b78cf11b3127061ed81c892970d64600837500660b343878a2709d6585cb8289ad182e251634f82b329550d661ba892c806700cc1ac839318422e741ba8cc716250d66019838306b22e645c486870e0e089c3aa487f933a1b5a1acc37500660e4c1ac44898cda1a1c8ae93db115a22ac881885d08ff17dc43f850f0e4100ce0198a26874f17bc67242378e26489a019c3a700660d1c11b8b9d09122d7211bc0330e120d1c6cc83a708fe1aacb7a892d046e2e6433693da8d5703444e44033874e00cc6cc86ab06ea2e72355c37517322e244c589452eba51f45be86ab172925164d689c080670e9c0198c01173a30743fbc70f059a16a43f3c4eb24d240b2244cc21183a16a43368c010e1e13ac9bb4033940a00cc2f783a713b211fa019c3a7006611fc24480ff0d0e19b4384937b125a262c4ec93db0be237b45ca8ba925a63092244d15d115624b45c48b2d13160b1cb17447f935a11fc1ac8c01173a30845898c1d0e1e0b34111868b2dfa078c3fb910307021f9c7b843598e120d645cc8489161d11fe4d689c70cda11fcb888b9c88ff19b4384847f2a9510967438635141e109424840c7818e27221d3c94b074e0d1c6cc8a09068e3664198894516ba457445587e10bad251634387090cda0d1c6cc93db2eba37b21d3c94b128a0a9c1d34945928a28266108a05925a2e624a2c94b006625145028c01173a305c275870f059a5c12502c6870e1219b43898d9122ba27649ed88ad0bde37b4439920f26f62f641f789e7990e401a4ecc6870e1219b48ae93db1bda22b44398c8b0d660a7424d96d8938f36646da494b935a252c4e0c37517325c2c5ce494b9b6a0d664d68358928b1c4c3799398889b113485948a18f861b223f6c2c91a7900ce019855c8f5331fc8c647318e1e0b34447434986924652369d443194d1aee34f82ab2ae9179671e8ed702e63a9229dc4eb023e40aa26bd1ad1d851226166930288ff1a1c95b443986ea45721ebc13f03510e9e1b78d99068e0e9a1dec72f075d00ce598803286b732b463e817f18ad0d2636a8a1c86832c446c6426f94523aca11dc6eb0dca380a0dcc48913b1044eb43900b06b503863c28ec2814734d47c5403382260af40898033071e2084070823b0f7a2fbc2af861b02aa056413781b90326319c61e81cb0af236e48ca862313260ef405183490d76417a137c1932d764654a51423b86de31e46cc40e182262084019838f0f7a2fbc30d83b106de03840dccab3153e05be60d8a7481c3044c41087bd17de186c1d8838100660e4c4c2811310421ef45f7861b07620e3c33d917f03e20dbc2af813b2932063c0c6838302ce05ac525816f2aca09e411584d72b360384218905f29ea15b435d8db881c31f140708a0913ce399c6d881f904de0fca0b7c67b22fe1ef40af85790ad2465412a81b909ae05bc5c48b95165a1c3c2d3867109d653fa0b7d4f9116e08ec8e4816f15fe4d3c589423b8ce2585c5fc41b985b633ac96f84570d9505be8e48af6822700cc1c78393070605bc1d183a106d6044c0dc823b15662a7c53a824b8e120b34967423b86821c646de41b99b320f5a089c7bd07420e8c1c1871d02be063c0c689c7037252646fc9017061a109c08982d30492092c11d81d9235e290423f84390913286c6b881811aad11fe16e81fa837336640dc4341ac7e22220fdced71eb2379c76880d903521ecc3f6834103f6080478f931b1e0905be019838f070605bc39b83b106de0f5e6da8359a2ba22947f894cd1802585c5ce416f80660e3c1c9838306b21ef40b783d718f24b321ebc3d71892405a1ebcd991afa222475e85791b6a06e422e8dc302e638ec71486b11c6905be1ac816f00660e7c6fd43598066063c0b783590762056c1a68bef0abe28dc29d435980660e3c0af838306de0e040dccdb5037219b4369967b12f506e66da866d0e9e22947f8883306b22e74a668b9882df00cc1c783931e92) (q (ReplayFast.packedGroup 6 0x1dac3a683fb055b262c1ee82ac8b5755ec45485a32346156450e86cd29760eba2cdc7070cea21dc56e838b09d60fec4c585a903c653fc59483470b3616ac3a685d586de5cba2d5c707115a22ac4529103105a3fc42ec92430a1e1d6a2cdc3c50792455c5bf44fb96da2dac56d88ef07f6262a252c675170a151488484eb239a40ac5bf88ab023e19dc416885d2e3a2ca2175c2eb094a0d6408d80c718251296175973f06ea0acc1c980c70c261134252867509d61d3445688ab220607a408d8c350e1e0b34b8b888f0b4e30ba252c11b17ad0ff63288bb685db4b2c0f340c78d3e5d641c9834f018e55ec197897685d70bac17683fd1612194458343fdae4e22cc1fe42ed85d60bb4584844b15da0dd433a874d115a20644938af5059a0e1c38481b3207e057c27482bd0b7e15d45dc84a516010bb6175972705da0ff65f083fd17890bb6111838909f60bb41ba89ab059a1fc433885bf177913ee1ba8bb3059a16aa175c2eb09f6184c08d8b2489f70bac1ba97270c2624fc57982cd2c2e19d41c1874d115222ac2d191a32c5e156458f86190d9911ae164878e889b046c5fb444b8cf20c048db84310aee134c27c846b0b36566c022824927190ff61c282ec85d70dd417543fb8d3218644bb43bb95fa194457d42ed86ea11320b0c03302c22cc47fb83972efa0bb432e86a90dce357c327857485db3fdc1cb977d0b3e168c32e86a90dce058e2bb857502d654440cc896729490586019816102c60bb45c9811b182630342d48c110cda38545f08b93205a22b440c88730e1a0b341fd84e9236e2f14250866b122a1acc4e68c0685db058c0b0803305da0d645c78b7b13162e4470a866d0bee4de44528ff121ee22b443991030e0a17542388a8885db0d645c78b7b12fe262c33685a90e0a4de485e88ad1156440c1768b6d236e31bc27484fb0052223c19094ff1122429c59585ef18a62e2a176d379115a21cc40c866d1411058e019816102c60eec619870b0b520bb45d7432589d60f7438588ad1156440c41b962f113a278419285ef23aa147a1ddc3bb131619b43a288ab2c5e22b44398b870ebe25ec4e38b7887f749a421c43bb87f60ff41ee870b0b520dd41dd8f7b0fce0e044bd43fd8cda0dd41dd870f059a40b43f3875f115a19343258d31196234445e888190c8211c4af143fb8fee2fc2176c2cd0fcd0b3e37783d4855b0eec7718177030606047e48ea71b36392c0b3951b28ba168a0b1c2ad02c20d644c581631706005451a909f07ba22e441b844a82c7262c16782ed0bee058a167c98b0e0e2e1424482cf14090ab60b08613131600cc1568b8311de2b9c4c58b8307ba00541c983bb1f2e13aca46925f06320d1c7af42ad80660584309898b055a16041ee83bb1f990ab6336898b0b521c1c4be84eb2e164de4a7f88ab165258bc1a3831906460c8402b8e771e3a0ab4a0081ee877709541fe863307f626e465b85a282c300cc0b083bb172617ac49c46a58d1219b4250866b122a1acc60383c50e2d17ae1dd8b9306ea28046088439114a20cc8ba8b09072621642f543bb87760d645c743bb8cda1a1c3b3835916f62e444bf970b26f20e0c1c588ad11562b7c43987e10d4a5c0c59583bb14362db21ddc66b21ba2e2c14e83ba943746dc63786e717b11d9e38986870cda1d9cbb9897f2e164de41c1838b115a2b7c40c887317b231bc5b68a09894219ac48a8a89171627361e289cc8ecf0d645bd416182c200ca3afc5770ebe1d9c9f449cd8bde35324e3c6890cda128433586b31387570c5d247679f963f8c28b84791d22062c6ff44b38176386a0b0c4b302c22ebc387876713862ec4275854526f222ac416885d0a064f041e292071749270e07f85b10e260d1c94188c50e762e942f784eb2b665c140e182c513851d9e59b837722ba22ac3f087672e062ec23b3c97b0e1e271c2758a1a82c305841c19038896705841c98383096621dc3b38393070612cc43b87070eaa22e445b882d0ed6138c2758749246e4dfc1b7877f97420b1494d47678e0e0e0c3aa88b70ed6138c9368b3289c70e0cb8544b3859a0dd48204227844e1fca0b0c9cd02c203fc38784b309c62ebc5d8854526f222ac416885d24f640ec9e083c50bde17045d244e38966046c1ba82cd0e1e13acb0b97051f6651f461744b38e1e138c0b184b31706160484f88b9116e20dc42e876b239a2dd42bb927d2db6562a259ca4f059f1c3c2a29379115620b442e927b27820f149038b7e82c728d45278b8482c32734504897b02c22cdc5d78bb106ee0cdc8ae84b3115505864e68a0912f6046c1ba870f147e290c51a8b6903a622ac45284f1106630dc27587e7059e19347fa815f02c60584af38195032e1d9ca0094a30efe31a49f78c3a94130d64504909f116e1dac9bc8953145128261ac8a051411293e3368a41a476427a514ca092596427a504cb2917062e1433684eb023e1514815478f823e44822f5c9c70e2616c4abd878f0b46167c2bb8a091452272439980ef0c36105c90785eb2a5e59e2514c3af19a21d02504c5a30e26480c39e84e101de27223c7d57b12f6156c2ac878f0e6a279651583ae8f1f4b342ac855b13ca01e41d78331069a52ec6d380171e2630b4954878f16cd27969b18198939b13ac4ec89cc92fb2e0c5c3897d15b9273638787130b62271c50489cd06de) (ReplayFast.packedGroup 6 0x4b743e9898a86973ccc7b5831f1d250b3e05484fb0b0e54fc0b6975d059e0d2c5aa8b2b1b2e2b3a1a5c5872a7e05b40af834b0e4e496a1a5c70705b22ccc0898ad4859f02a427d82cf06ee49b44528ce92eba161ca9f816d04850c6e53c8ade859f5d7427d85872a7e05b40af857d0e0e0ddc9368727114a3fc441987530c921a549238ae683a328741d440a9a06a349481a975d01522e4c5ac8b0903a25bb45e2867518a10746bae8b090fd63042054c43709f602a40e881f1809e015443341d18b0e5bb40948579069502a681a85ed2eba13ec2f585e903ae07c416784fb206a5d7424785ed0bd21bcc2f580a902ce10dc09485690636074416d8c87079a10bc9fc85c106aa4b7c1d88149090a5cf218dd035015215a42f6975d09f6123c2f481d703e21bcc2f5812907ee279c1ea86e906350fde21b83cd085e4fe41208253090a11b218dc5692eba075c0f886f3285e1a040b3964b1bd6171ca4a82db07f2492c23084571d960fdcab98149179e0e8476d8ebb06363b22247c48f015117b638980a90d4617b41f7848f89f6161c2bc942f18be2fbc7ec40a9886e5d7427d85872a7e15d437384f9091e02a42ba86ef0bd617a450b81d703e20f52054c0cf015117ae4d28a3d12d21fac49f41d184560744949448f8d0210dc35190690bda08bc1158152859f4034167827887df1a040b58167086e1a8c834822b04f2321c2b483ef19d6115c2474493892617aa2f4c97b0bd222ac2fa45eb975e2d9c6288b228bd31764b178b648bb320b496445d78b3204922e6d4a3062e384a2dfc8af23fa18fc3e645ab86fa5b3a2cdc1811cb9147e14e85ef2bd113ee81a80c6894b1f1404080d2824b599c0928f9489133b5c6c681751d4907ee07f81fa88cf31cc7ad4439a98212421f4c6a307d2187cb0d4153990e285a063c0c7174e054a113c4c90ba21a74aaf822b18dd054e06381530d3a453c0194153818e119c0a98baf182240e41c2975d164507ee0e3873c82a7119c01980c702a62e4c38781fb2b422bac345822706ee2cdc34080ff134a19b49bc88ad115621cc416885d08722ec42a2964927822e9223fc381145631e2113c66d0e9a22ac42e87e1105a1c3c1138bb10a8a5c0c93d903b27822cdc1e285ef25162e92113c66d0e9a22ac45688730d1626941138439870210e20fdcb7903f60dbc1bb8b372eba2bac34589a50cda4de4456887308722ec468689c315a110e663c8347053a0adc15d86b514424b420fdd75d03f5089e3f084eb0e1e2cdc4bd85d7254e58bc1988ba5118a262a0fdc66d0e9a2de445587e109d61c3c0fd8bb11a1a2b44b818ba50bde258459b41fb83f6057c09490070dc21b9c113838124f209cc2f2422782522cdcaf294ff023e32020fdc71d044e0b741c089d9068e3a940c7818d03f5089e59b94ff023e3284a178c8082a70dd40a98439114a20cc8ba975d1611054ebae870f059a0dd4336812922ba22ac452883322ea13ac81c811b2c5e089cb8283831f662c7c0af8b1b0e26065437988c502a64d8a233c0c70066119c23f84892eba2b9a244cb8f0e1e1a541c584eb002a1d6c45c88b7105a1dac3a4836f24b64dfc91b877e88ff184c1c3847f2eba2c1223fc2cd06ea088c3f8867524622f02233c3590066031c233970b07165d7456f4467894a119c9bc975d06ee1c1c45688ab114a440c416885d1fe22b943f983831f6655ec23f898b0b621a8c4f5838b0e522b6c93d8d0d078a481c58c44678e0e1a1c336915d2d0a22b41c1887308ce4574455885d106e1f8441687072d0a3ecc244898b0d460e2c27597030a8a49ecac5903b0e524f041e2831d0bde03fc58c851f0b9a0f6c2f444a58e0e12941b7837726f222947f887f307060eac67a86ab0e51129638386870cda4574b4288ad11560e0c43984a508cf0344aee89c908cd12963f083830e0e19b4252898b0b520e2c275962f29fe0c641908ac9068e0ebc8258f1c894b0e0c9188707086e19b42d887130d460e2c56d84eb094a0d1c93c88c50a7e440457144a5959253fc2eb8cf9066233dc1d744678936431c1d7442191662c12113c3750fce19343204161844e5a0c1648b54818f05844f98161018e00ca175c65117bd0ab634f867b04525d5c95094a32ec609720f4cb65057a5cdc44e41b998b233fa063c1b92e7e0bacb9297590726031c1b78331055a2e4c5c38b79176219d4210874d131622b488181e8855b0acc1568b7b16da2e4438485ab0cea1d345c588ab0cee21749d042ad85660ab433a84a50b020bb42d5874d174622b4b8b910303d2262a156cb7716d6160417641b9ae4e0bac0dc8aeb17262e1c5bc870f09d619d41568bb10842262c2d4881729fe2e949c28b368843269434c8421115630ac4268b36884320b43f0927b2e060f141e48b37174a03fc21042ad8cea13ac34b870f07f6262c2d483dd03c653fc2ec8b3710ca1dac3a6836f19e106e60dc824395be29e45b641b989f6166c33a85bf0b0217ac1b782ad0d3216c433d82bd2aee4c04b8b83b10486119c0dc45eb8b020bb43a68fb3295e22922dfca7915b9166e3838b7716d62b6c1c588ef0a8a16044c592f31fc64ab47ef86990e4216643348fee89f713ec2cd8b7b12fe0af42df8b8b0b560dbc1bb8c79165516ae33a874d17d622b42f788190fa1166e2d583830cea166c2c0934f116e)))) (q (q (ReplayFast.packedGroup 6 0x229c5b3867904d62cdc81688af0ede22b4881857b2036126c9ee81e884d7229c11c8b6684872d3c1218b4b04722ca450282872059099e0c088608483016427d81b904ce09ac2bd82d9213e22ec45b88bd10321dac3b7824116860bb43938375168208e459342d98af62d14ae78b6884d72d3c4a4894d16722d34383857d0cea47342a492ad1156229490d85910b2620dc42e8ff1095e12a40ce87fd0e4a43dc104876906320c7440784f107c21482133c4fb04d6099c84f88bb116e22f440c876b0ede48dc1208b3d05b219dc8ab8623212245641188acb11de2cfa16cc4fb04d6099c84f88bb103222dc3b588bd0ede090481a8b41164e0dd416c42418cea0902133cb450cea09ac215812905d608e413382bd0cf6349459b8ad922fe1d3c111969d16c90bae13584fb114e2d9a135cb4f167219d41358b29140a0b3e9be828799d22292135c4fb04722d2c121c2d9206a2812120d02f1ff2060c2ca42218b221c8424d85ef2e5906e602c81b903e240d411084fb24da22947f8824105d62dea110c4fb17260b2411082430cf2304c93688ab10ba1f8441683770b0e26a408f8cff0a0a142c0e186d1078a1c842f785b90b96301a121cbe10b0e3044253855d13523f4c08f8b51025a395a110c4fb24da2f845c98c1311561f844568819178a127c2158675089202ac110867b04862c2450f81c3066e3dd2121c2c924da22bc3b788a510660ddc2c396af02ea26a42cb4221978a161c3018c10837306e481a81f100b213ec93688a51fe20884120c6930afe4082110c377125a2dea0f8cccd09f506e602c84fb03e22f8481a8b931a4a088460685a9048230441218b931a4a0b240949681161231448ba86710fea301c3f081b8848704a45e290b304ce2c22120c68f0592129c6f985ef0be2301c37981d311561f844568873103233fc0e185c90d4a19f45e24221844201645f081d311561f84456887310320b2467f81c30d4a2f1433693e318a22c220f8d0351a4a13ec0f882430481099e15e83930d3e46fcbab955729561732121c24307f60b242a084eb259233144168831038622ac2df804523321c2c614424382524b24417882d220622ac61591fd16f219a415e968122fe2bac613898a848307c427d90350486090416488a70b0e170c60c424389f607c481a8d250482150445384eb2592331441681c31156563c8cc8c2c8483229c5d741f1a06a01645c382c909f607c45fa83fb0b862fc20f8d03500b22e1c27d81f11f8908e61c785aa84430fec60841c9a4b62ccc0b08ad482e319b4b738ad31316088c1ba8a18822728d456b811316690586aa0917480b32e9c02c41178a925b9a089c375198d02a637e898e80b3045c089869d015213ec15e975d02c21b543c185ef02e201640e48b2b11662b3a0e4d26d1156229442e883303921bf48d041c9972221ec58340598982016406785870aba1b542be8ccd137a348c870823907de50bc0e48e551dd609140c08f8483e31764455417182e242e20b0d75d09f6161c21b894b2a7e07c40af8a4b21c208840b082411656341c3e942418b0e54fc0af82410dfa090c1648371123a2bb433a864084832e445e18c23160d05860b5843703e2292c870822b02a6057c4a5975d057a1a74383816107aa09042a4857d0e0e1a741ba82672436408c87b859115a6126cab542418afa1c1c564869504ce1d4a0b0c57d0e0e10dc0f88a4b21c208840af894b2eba0af433d869d04820582133c549117222f442e876f0ffa5a942c842418a9215f4383926d243622ac2c8885d093659143fe416186ee49b44528ff110661d4c34a924715d1045e08980a909f640d4692811709821b54094858721c215744d4822f04720fbc0e482451d9d045e27d8587206a3494bae811716b22f145c98b090cea0b24111864102be54fa08bc4fb206a3494bae81290b0e4384a9f815f022e08840b0854904820b24aa0835c84832de47fc88ab10ba25020b0cbd7176219d46b741138226058405484fb206a0904bae826708422e3a133d379114a099c1ba8ce884cf4de445587e116565c0c5c842418afa0b3c699935e82c3044c054903509f6161c4d4855d1a4e05845b38c11050e2eba0b0c4fb0b0e15744d48d251f0e04a49af816116b22e4c3f58b0882c33494094842d04ce05843a496e711562d94416885d0d4649ec13587fd04820f1438b8b6084cf30dc33684eb20550586336853a822713ec2c3835504ce02a4a9f815f2eba0fdc0898b571656341c37e816082270fe437e831b171e254c0898b0486370c6c5768d7916d90c6e328831a87f328d45c88d79160d0fde16784fa87ab2cd456b837502250d560b6953e850f11ac51a4267a06a02a4bae8d2509f6161ca9f815f04ce2d646088b93161219b43f642679a4a099c08bcb37168a045c56c4267a4da22ac452885d10660a1c16496af04ce2c92143cbb104cf15244a040a984ce5bb41aa80a9206a0a1c1bb837516550a1ebae903507aa2d545958287159d0f5681a975d07aa24b456f43d5a3ca49b21aac4fb015240d4bae82cf859e0d541d4c37706ea2b221aac2d9199a2b52167c57d0e0e1a543a988b70ed60b3c9bc925a859f1c1c2be869525961d4a133c4fb01520b3c2c3953f086e07c4525816d02be099c34e867b057a43844bb87e922fe08842f7861b075e0e0c0c7886707b6) (q (ReplayFast.packedGroup 6 0x3c4c3da8403042202bc00241898102006404a818904df554c22a4189875e0e3c1d88081031a006405a8095285e2844152818f0b0e0e4c2d080db031206a43d7879b04de015400c809b0a1a0724aa980bd100215ac122829f0bb60e7214fceab110e3b32137c095075e02040c784910b0e036c0c68019016a50bc508838f076206240d487af100a168415283932efe143427781c92aa650f4400856b0b0609147da85dd0695062604a8019075e02040c680b5285e0a940c78393071e14340c481f79d2e07241fd8e2a8313036c006cee91c3a3b9c6e58e6909de0032040c095075e0ec400c80811812064409a813700a2161c2868f5b04de3b547238253013e168c06d8e610616153c27781891ff6160cac9880503ee1ebc79181a88313002423080bb031202340fa81f71e46501c20184091f5d07de74c829f1b95020604a83af072600640c98ffb072207dc7098081263604b45cd41f38e360cf204ac3b1075e0e4c1c780b500325dfc04a818d0a4a165c0f982eb800207220f9ca2709e614d429b85ab02921b9438d85790ad6546c22d8a2f05d6199c25a8e970b1607cc69c42eb890a1ab20e4c2eb0391165ea178095875e0ec405a8019012a14841f7c3e31da902561c7839307060064bbf83ef1eb63b5404f8e6127723ff404a43ef86de006460483ef0326165c96685370df61c6c19e81490dae2674b42880a8b2f006460492cd0a690fbe37086e70dd657921ddc2bd075d0d5629a815d07dd0b5e36586c50d3a137a05ac2bd01690b3e1dd8adc816b02d41d7417f82fe36820f9cf2f063e0b3a05ac2bd016903563b68354816b0e4c16b818f031a1abc00c81f3016a161c06a942f142234dc74b80e1035202bca8b40d5831a0e4c1d881f3031e50bc06a42a58aa246aa06aca1104a6161c357850d2e4e1f1422a80d51d2e0d2c44d8e8b03521ebc3da88050fb2160c15284751bb507ce33d859703e6170ea8d826baa76115205ac01905ae06340c786af0a1a09aca1780b48a4b008c8d540b5acce1e5c69b8e9701c234e405782a50fae1f543cf9129284e221c00780b51ab109ae16b83b1031a0064135868301e602ec15f86990b8e15e4292426b85ae0ec40c680190f8a46542e187150046462c13545c38032289ca9d951b0b85171e38a802304d5170e74b834b0b1a3a2a16bc2bd05ad16fe32c916a8b57167c62f8a2685af006416b90748b2f165c36441f38cf607ca2cbc6cb0d325bea16bc2d7259a00642cb85aa8b73052451342d780320ebc1d882d7181219ec00c8ffb0f1a094c7ad42d78cf60e4c0c9853507c6168c8c081ed067a50dc014822f0e361f2c34c82d704b916ae5dc8ffa83e706ec76386db03e5165e04f8f5a8b2b3ab40ba8da28a7715a429b41bb83765942292d4911322289a04ec0f30139148638a813289e313cc29a85370e362252274c71b279113067fd88011b510c666928d99140a15fc18c409f813e511a18ccd991a4a28142c98b0310a23ecc3ac42978e2a1c74845865d0cca5a84a9d907509e6143429b85331322062c0c680db052e52e44d68f931f363b642058318895f302444444a98cc236a21f3c3e707d61ab224fcc09285e064a12bc5372baa14d2122c24504ae199a247c5d10a4a1242236c6dd0dc214da235c47525d10fe611483f904b90dc6077818b06e1118e2949178889b01243d787b30f36400c3bb437186e214d2217c0ef06e110869328c3e87fb1c7cb1b4003807200dc00181311a8d0fee5e985df07390fe6950907f05210fde709868103623b2c6a7846887df0f9c5cf43d5889a2e1a1b8c487050d0d764d3825c867734fc19d8dc68593103c25b911d05910d562ab855501190cee0bf8dae866b312c65340959a020254328807a863701d40398350863305348974095812a3242175d6c114690b6608d8ae6859f3b14717817f1b0504ce096812b259a04ca164c40f0a990a1e20b84e484d714d43a1853708364dea133c15b0abd090e34f957e84831c2c61c422184422ecc2568bdc8443129c95e41f18aba15242bd8fde83d3161c5cb41b98af6129cbad411789ba3dfa02cc3fd16d5006627d80190372016408b41d38bee4de484c8cbc822f488c5a983970b0e27cc9428b55138a2d5a02cc1b9003213ec02c92231662229c2bd888113e6496c51a8b630e921c042a483dd115620dc846405980b213ec0dc801924462d241cb89f3250a2d2c08b8b4c8373006402c81f1037213ec0f4839703a627cc93688ab10ba28d4959894083a7442c110888106ee1a242538df30bee2e4416485f908c6081c0e988af0f56229441988ab0fc245d493984e913ea27e42c38dbd023e248c0af833b066a1f6a110cc0b11025baa0f4cb31003106e627d8b3117be0e5c4f9910b17ba2f6c6b096e68033016427d81b903d22d1c5ac857f044240d4595837505da2d5c1208b5500322d4c96590f684832cac1ba8c7516b108860dc81e9167607a40dc8b590cea40d45958375059d07a60dc805909f6090412181e9213e22e445b882d0ed6088481a874906ea2cd42a482671605088681a909f116e1dac91b8a4f04421d241b78375165e455c31182bd12ee2e0422c8db2844340b459941e980b213ec0dc8241048615ec0f48b690e0215242a18b670cf240d46928b370e9222ac45288af10ba20cc3b7822122ea2b620f4c4fb0486) (ReplayFast.packedGroup 6 0x4cc1d6836f206a03b2009c0950032000c79080b70b3201fca06854f0b0e5dfc0ad853f066214340fb8da72946087410a843f08c203841d6836f06fa03b47268e2b1d56062c0a2829f0f461e743cd87c110121ebc0d480e501ce377c0098efc81db28d437b86fd25c10386001807f0032025479080b70a9e056c6d3821d03ee50340c7838f073e038203fc09500fe049403f8003012a056c00c8f21016e153cba28a13262250342cc86cb1e2604cc1489035039101fe0018019016e01fc2d0826f01d901fe04a8019000602dc2cc81132e8a01fa089c003012a3c84a06819726220e3c1cf86cb01c3393492d85e4816f000c21080958006006408985a303121c541a7834d2c56014464c8235099e025483c84172791027e249838b04e1025604f80190226168c0c48003069a58ac0c683ad00a208d4a7d8c99031604dc38a849b20ca5dfc04a87cf01c206c439984f3131a4dcc81a85ef06de00345f980b704da19a433f8271128e3742138c493070e2b9a0d8c0950006027c83280e10032044c2d18189069e0d34b15818d0f9e062c0048d3700a2133c38a871d0b0e14348ad8f170de61f941038d53051e10340d88bff04e256e419d41b18fb658a408e814d1cad0626001809f20ca025418c8189013e044c0c580190b4614d42438417014207b4077818f0362554c27041b189a60ab20c4c00303124d6404f818d003204d41a88219042a07d404597450636044c2d185e70b0e419404a850d023e554c270846f1a6e28bc070826d0b060a843ec884a823f30c4b634113813e006408f818b25ea027c0019065012a599c00c809f023e15e4050818b0a6a013c51381490226121c4cd9510823f000c04f9065012a599c04f816d0af2027c00c8003012a41940d88297031a0a941d2800d2efe28bc3e789ad0292115c3949629023e162c72b42a5813e000c04a82ea852f06641b8839f1b1106c6001809f20ca0254b33800300325d1404f90652efe02540c48135031a4d641a8808b043a0864148829703620e3433d82d68363000c00c8189026a0d4410e8215012a5dfc04f9065031a08649ac8291052e115c22d808b026e5d1418d825d1d9606c461884f719d6411c1f684e4852f052478986cb161e30841c587ce8313000c04f9065012a0664099c39f02e1027e00c8095013e3d6c60488d10311027e04a8019013e1c54099409f812a3d6c04a809f00325dfc0018c0923c6055c0ca8535120a009c1a883a3072608740f682f10d96052443f409f8006065c0c9839f095d025600c80950b46027c2cf40958006006404a804f01d6528c14b818b08da0a944db861a854b54eca8d85b8852f00641a583ee812b000c00c9035012a170c1f180ec812b0d5400c977f00060254076953b145a0a5a076c35d032d02561aa81491b32000c1a6834f00321c5438e977f06960cc428683e302be0dc4028812f15f206342b593c901da093406d85790176186c50783ff054a0cac7158eab028a44bc7a880951fa50cae5cc8c21070e0caa076d6cf075a03b470f43718e2a14ea1aec39f1d790d5600c8a2718be052404fd51b013d0d2e0018019181241948f18193004203ac2604319874a05c2175d06502e10a9615e84d10d950a3e1478ee0826700640998f5a825b3024a1792cd025a0224278427584ea5cec74c427582ee060c6b2424f9d923a840ba8d84847b039ca6f4211842208f41268f58847b18ec76442119d92060471841f7a9465cfc8ca943683e7546c0b840f79116283c3a040b59dbe05ec74c4003816a000c00c80f7285e07cc1d0957b03ee153c2a98a2a83ef50bc68283a12af6168c5af8741049a2794153823d049e091c20b841d0b9641bc37c84f302ce05acb3b835d19d507ce0b880f100fd05c60b8826081ef000c0f983a11f5a03da0f9c0b5000600641d5839303123d6c76a809f274e168c15b854f1b4e00d45154189981204b424f92cd02664e9c0f9853481db0a9c1f38a2a816b006400180b503120fbc076818d07563c1cb33816d00a204d43e7856b00325dfc2bc8a2b10020a9c67b89ad03ee008c17541f7829212f420b84e90d5903b600c818907de05b4076411386e20522076c003003202d40c4811302e209841d0819901da149415b82a72cf20724000835482e33d046b981851c39044e00c80b5000606241f7815f2efe3c1c078824d0f8a0e3c1c982b7014611740fb80f10032035429f8019144e09d492d821117ca0ddc0b8811284eb3b5c7c7858d1f0108466928a05063215fc2cd41f7a35616e20c4d42f259a14841f185aa81af351406b8d7281ef09347ad40af82ee384204ac6b11fc1020672d8eb102f63e2a006c95707f1000e1d780b50032143404a8587010206340c782a5285e28440c48d37001a14d407080af03521ebc3cd8003001234e44438e311cae0c7c10283fd1c4e0fec72f40af8032143405a80950b0e0ebc040818d031e0a94a178189001a14d40708d37142209d46db8eed1d2e3b241fd820507fa3bd2006c00d0312175c04a400d812a168c1d78081031e062407b8019274e003451b81f51a6e063405a942f14220a942c3838f0726143407081c903ee0fcc78981a91a720fec3d79053125d003604a80190b46153c1d78081031e062407b93a71a6e063405a942f14220a942c38393071e143407084ef001a3bfc0e481a90416))) (q (ReplayFast.packedGroup 6 0x183430595bf1dda051c436913e8b6721cc19545b1a0aa0ec22d7c709057238843ad82cd0e9516ae547867514fe29b46288a590b2f0e4c15982ac8b2b16a41118878816b2a3c5628ac70c8e2b02031c06301690276031809c88c7018c23142fb80c60bea0f0c06303c115960318e1e8a77018c870452580c633da291c06319cd1486031895089e3018c4fe44ed80c627aa274c0632e7912d6031969e895f018c38c44a580c61bfa139c06304e5127e0318ac2892b018c9b9449380c6592a244c0632d01120e031906088db018c82f443980c6555a210c06323750ff60318d4887f7018ca8443f980c624f21f9c063090509f6031827c85eb018c17a42f780c60bda1f7c06320e10f9e031936a879b018c96f410980c604221c6c0630ccd0dc603186f0865719b454441fb8e2a07ea020cc7306560d0c020436bae8a13821b2c343068a311a1aec343068a258a1adc3cd08690d563a283518cda19d4545434b8ca22a3219dc38713dd0cd601580310876285a195c37b12850c6e33b86c686330a7489242f18ca22dd2175d207185d0b5e030885685730e1c53e429791660a5a042cffb1ffa13c421e808513250a861508740854b470453e42a3851e280a14bca7916e90a3e8e089811315065ea5184a5032d09eeb8f8a7284e3021c989426fa132571a12ec6fd13ed006621b9007092a262427c865f003109165638aa915a22a3a11dc6870d262a620fbc6e31305006600c843883d7018c12241db912e1b2a0cdc587135105ee0b98b148277166466d4133807a1782089c0471a4103b6387852280f3053413d406f840a0a8a034c9710dad018e33086eb0ada04ec034806303d6015402980510dca1bac2d785b10336159464489fb13c627a44f685f31a5e3292034c063027607ac02a805300a21b9437585b1033601a42cc8c891f7101a609d86eb0dca066c039807700c6158c2d1406581ea108c5e7406381da044c03186ed00ca0c3c1248663179a0daa032c11300c60dac07692fd222d018e03282971a5a044c2da80ed0dda04cc18a82490b62500c32a86df00ca086439b815b00c601a41e286e50cc201e49f9806f08d101e608985b50b62500c10c80650e6e056c03186e50dbe01e407a806f80de28dc0bd407980f215e20bdc5b1199623f203cc065022603b43768133062a092436f815b0dca156403c413380ca1cdc076811325fa018c03483c50dda16bc1d192a319f628cca394129884616649a3411381da0ec41a380ed0caa198c8aa40ed81da340a011c551004503b637286df0252044c07686e50dbe04a439d877100ca044c2cc86630caa332412e411382521b9436f873b00ca04a4213817b00d20f143308655049a11a40898069078a198432a824d2ded01e603c813282270dac032806300d216bc2ad8113143905f6011898482f7196c32a86c918f604ee5258c8e826701a46598d1f1a66319462d84090886207a094c065191e04a41d2951b0e6e04cc331865504b904a603287370266018c03483c50cb619842d786550b6216d42d986c30252008c09d91c502f62ad455b8ccb1c86561c62e824d2a4a11a45da8d1e82f701a48b48cc28253019439b865b0caa1b0c099815b00c601a41e286e50b5e16c42d986df0aa215643ae91c51f5604a4699817b1c8601e42778a33152905ee5528581153104ee39b813300c601a41e285af14662aaa099c069078a1b9437585af0dbe085417e8d6c822723e41e488e880c701940318113026652640be413382261bb4099813b04923afa09dc11318f104ce03292cd00c5044e032806302b209bc211828f0046157a031c0650276018c089826f02f6546c211828f0cb61bb4807934102660c54188824906ca1e9a099c063026504ee031826f02f60194211828f0dca1b7c3de898504ce32ec076cc610e75018e032828f04de108c011823b04ce03b412981f719ba01a42d885b3238a342c200855f02aa5094031813b00d200f46e686af03b609c48ce423b854a0d6c137865b23b204a4032828f0046198436f8033047615f42bf804f156226fa152c28f199209ba14bc347259909be001826f0dca1b7c90f426f852e1b9437586ed0dbe09bc900429780ca1cdc32d86ed0b5e19542d88003126e0c4c27682b90d9109c6138829680cb424c03282a1868e5032148c57d0afe26fa147c6e50dd61bb436f828f0522168c14786e50b5e16c436f87390e7a449c10e815723d607246234297a1e23362147c28f00c90a46a4c9200851f154413ac58709f505ee3699443192605ec635427183fe07e465a417d98960cd4621817d192509be37286df293256b439e426d80ee01c427341c9804207220fbc24d01d907ae03b807523d10726039812683634c6c6b181ea828305040a58e6883131654776418588ae15e2099c65b222e0af4a0d87a6824b305468c4113a756310c653818518d503b662a8caa81c334ec7c540b58052007c013822f193d02be2f280b5015e3872044c08901160d4205dca352566077a05bc45d27f9025636486cb0d3218da03fc55d036900662d884370ef9004e13a8488800700640098521012a154401180a3012a004c00c85510a42008c0b88019012a004c2a880030aaa1db430d80bb0af1004e04a8013024a006405b807f2aa6528a009c013012a00640018f21016e1664a06977f0a7e0cc498886cb1e26) (q (ReplayFast.packedGroup 6 0x11c06f8037022644fa1abcdd5063e370216cc2d914690d562a887de846f00342cf420d841a08da1a5c71507fa46aa18cc05123610c1e07f852085d71c5424a42b189e6253c7fd4117822e161c27d8a82844300342ce411797762a0c001942b16da0dd408b82eb178a0e5c4f98b3122161d245e08bc3177e22b433686852dce17dc43985890d65045e541800328562db41ba8bbb0442057ca9f8381056227cc08b42b185622f12110ca83000650ac5b6837507023e24751856b044210e44f98aed20462f12110ca8300060e04a158b6d06ea2eec5e0915d114a20cc08b975d10e22bb208bc221022d0bae541800328562db4158c709070e0b34b418a82852f046c55f411f852e295408f8a592ee6292214bc297023e29645248373148e0af433d833b0ca2295c415917f14a22bc45294297823e29644968a4883a31554011855703a1047e598811f14ad08de98d88f6845f0d1c1224197845e320a06ec0dd08e611da069c54f0aa62872065c3b106de0ebc1c186fd063218f432286950d2621dc4ef93771599030e98883ae80c317bc9ea400780c2001a04fc8390481010619d8a59070a29fa003c00d0ab615645158577000e00342ad85590aa21664598827508fe01041b7895319c6138c1d6404188fe0d44020975d052e027c1c180c301a5027e94f8a6914f6552452a404186a201041c183bd032e0ebc7a287370c363534158874d013e0a5c4528ff1046d0106020929f14d229ec49d8aa4800f001c30c800d0b3215642ad86cc816b1a746f24007801a156c2ac8599143a1b3439b83b106fa00342ad8559143a16643668737076215448d2938d0bde0ebc1c0836f0706161c35d8307018e010405a80cb14e62934530800715410b5e38a84f707f10b46bbf85a323a62e9c4b3839701a607eca888d8b1c310a8e2f785f70b7907ce1a58a6e82c707cc057400d801a27cc2d1800d23a60e5cbbe977f1fee5274373865d02c507ee0509510825b046c538411f82362922042caa7023629ca006c5a3001a134c1518597025a168c00682d103f6132426d84d900c20b5c10f869305d61c2415e867b0632047c0428ffb193208543c6411f89a6057ca8d811f0e8a4734321889314dd047e19882bd099222ac452885d1fe21c8c3aa85ef0706047c5868215188d0c661d883af06de0e0cb3942eb80c2134c5468a7d057219d415e82a314d6552452b82ad87260ab216bc61b161653dc45a41fb85a2168c00684db09b204b42698061179207ec2d542d18b46003400182a386ca091615e89b2825b168c006812d048909765538a8d250e2a6a122c58709f613240308bc9043e097412290f884bb1a4c5538a7d0b0216bc60d83650ba909162a285811fbd04b613a800d0b46136426d861b0e82186431185ef09a6132403088a90d820e0c1b78041016a032c5508beb1505032e9a788bb116e440c3b5889d23322ad205aca912c2e29c2020caa92c2e29fa006c5770196168c122800d008204b41a88745114a3fc4455885d115a21cc40c849b016a0974384823b0eaa0e0c1a8849b00c2215c16886b90e360a749e483af082e0daa12eca8f153a29b456395031282140427e8c81273502d61a88745114a3fc445584f309364f1c9db80b510ae0a8ca66404186a21d144528ff1115613cc24d80ff0082097411d87090eaa0e0c053967727860b46384823b0eaa215c151c2a30571097605a8bc90e360fe2020c3510e8a22947f888ad10e613cc24d8437278e401c05a849b06ba010442b868705a1003606582450b46263420b849b04ba1384314907901de0b5c1a88061001a0bac1aa88ad114a21cc7f88a890bde456c8e0822485d72a2c53c8a5485af0d445478ac5153a4de43358689115a2aec43986f30d6617bc8ad429794da0d5c53f400d8726003212ec98d082e13cc26593c70c3645444e789e4848b032c2d182450006259c12e951b262609ee1c0817084bb03fc2798c490aea59dc32b86650cba120404e84670a69091612e827b0196168c00184f3200e10dc24d804106ba0b5c51a8297048a0b6216bc66d0d0e4de445688a510e63fc4168c6b906325332150c71501fe1cf4179849484bb032c2d1849b05422f5412e8675239a22b440c82d117ea540c33983c5185a481c00142d197aa473445587e109e610dc8038a350dee5c0c0208b668543032c2d1849b0cda09ec9bc88ad10320b440018061191a1bd41ea82a12a060f141e482ea85a309ec9bc88a51066032c27985a309364f1c803815f0006018412286f505422ec47d992708543191cb75427b819609769408002848b0e4c262835d2d9a04d44464041899613141ae82d100820dec2d8830f0a6a051e24284e8819715dc065827506a2168c0a38745115a22ac45288731fe20b5c24d86870d720a740308d2900c209743f98383075e0cc412e87f310ba562c15c414786a2126c0a3806106aa22b445288731fe22a242f78741046a08de34387090ea61fcc1c3827a828f2a940308a7b18360dbc4a98d1b09e24a0c63c82a103b237f45af40cb84ea168c24d8ac515522a3c1a8858700c2032c3a288ad11562064439882d10ba051a065ca7f09d60b3438780cb14da338c7fc88ab124249cc55d8ac10de608da065c34725061d0456085ef0d0a49cc2b9888514b2032c35b414792122a3c4868aa9158a091456385452b16) (ReplayFast.packedGroup 6 0xfd428681db1ce614ac7aa8f51029251dc89a8c6c83b703640a58103284e11343d093692656429479e41339aa24ff4242849e822b10242b940e39d86007400f88c11e9e012c0fa8087010601d409994a302be46b40a5801f1182360407180371e9e50a40d188f308861ecc89f8d0f1e8e12ac7ab83d30c4a2aba084d50d1c5a0f1c7a3401d803a3b0a05bc5171ea9007613a8f4b009a012c0fa814b03b636048d6803701be007408a8f4e803b022c03a8083010e07d40258f4b016e09d474f81db1b0246b406f8037009a007c2738f5507223d5c10b86251e02007420284011ea259647a3401d81be00dc0a5801f227e1de42c587951ea2007408443918096052c02681f5080e499a0edcf5304ea020c03a808b003e0ff42608f4f0066163c0ed427584ea02dc7a580830f8a3b0c6c08f5501be00dc739804b03ea145c1c8818f1bb611e4a56878b0f3e26546678f51293238b21c8c415009509d6025833120310876026803d080244fa05bc0b71ea5076e4c28f50816f3b0c05b8d81006e10fc7a5804d009607d4043814b01be076c7a784571e8e10042d68e9f262638b43c28e0c83b7037c01b8f4b009a100c0ed9591026716347aa40b7887e3d2c025845d08c23d3c7a38ec30296039c09980b683b73d2c099c4711ea902de0268409007a07d43b4880f010e022c00f94e52b2204cc58b404b810e020c0458f391426085410e8f151e023d5c0d78ec304ea076c05b8f4f08ce3d2c025843f1ea611847a38e6f076a0f2c40688070f8e203c0f2947104ca11bca1b8ca280973d3c10e81db042a3c04041808b010e284c78a81f501061f1474f839101ce00ec02587690f0e51d429c44679e723b0c05b8f4f01ce087413a81db042a3c0401d80830116021c5098f15009607d423387730f761454a5c8f571e0254ac7a345159e72085410e82751ea63d5c28a846112e9145679c821d04ea076c10a8f010076020c045808714263c540258ec3016e3d3c07381f508ce1dcc3dd945b05ba000c9334467827e05340a28e731ea2527c71640b784ea022c00f8467016e3d4a233cf3904ea022c00f846726863d4a233c69d2821110600f8cd328161a7423341db9eae007c208840d080e3d3c7a38f4b19a6502c1dc81da84eb3ce420982751ea9104e6c08ec30f0a135c0c194791e7909d679c8ec31b02037c10a8f010076020c045808714263c54025821d1eae07d413a8f51082610342038f471e960ee400f821d042a021c04585670e6a539a209c1f51e72020c045808714263c5402582151e0200ec7618d8101be499c7618391827e0514739836198e638b213ac14d0826162c89f41bd8a223d52084c4a51c59037616e8002818b14b429382f680b703646ce8f10803f3d4c00f8e730b0e016c7a8859918e63b0c7a78e2d01ce05140de81091c8e062c6ed80c50a563d2c20180dd22a504260de805b1ea23b0c00f8e7318e638b40a285991e9e039c7aa858703461ebc3da880f104a04242a7852b1e9611c4a7294e3292611047a341bd8a1a042602d8f510b323d3c00f8e7318e638b40628ddb0316391c2c38ec301ce05140d187b1225216647a78ec3003e39cc0288335072215dcadd88de818b3b0c7aa801f1ce6055406294a51d3d03160a281730379016e00f8e7300a214fc006401f8b0e04bc7618f5300b63d3c2cc80c5001a013c00f8319288e3604063818306c23cf2062cf5300b63d3c2cc8f511eaa1444006831911e1016e02d80c51ea60724006405b8212376c0628ec3293205647aa8e9f08ea4be428685171e965174139841900b600bca424109818a3b0c0738f530b0e013c13a94a301d60034966846129320564ad58f471eaa3a7c08480c71bd216ec0fa846b946e3d2a084cf5304ea0314a5184611e8e00f4027800d259a03fca2e810901f205640758ec3027e14342a785290262525c7a587a103ea1cfa13ac04f018a3d4c6c0846b04ea135a235c04f018a3b0c073849b027e161c0d187b1225211aca5980b31e8e10fca5c8f4b1eaa168c2dd84a3a9323a7a235cf5301223a7c13ad4990019031676180e71ea604fc2c38ce11c5a03ec0628d810f0a068c3d787b10f3644a43c8942711fe13ac38782c70f9220a42518ddb009e003429f91670a0503167168ec301ce161c670859d1ea23d540628263280a05cc3d791430b761e1c28a85191e960b1c20c87c91052140c6f481f506663ce40ad8da708d503167a98f551d86161c74f85ab0a1a145c7a580c5294603ac0c784611e7e3d1c18e8f3902b628dc0fa82751bd103167aa85ab0a32145476180e7027e161c6708ddb08ea16bc0d187af0f621e1c4028791018a23fcb2988b7218a16122d7c5ab0a1a3b0c2c381811e7a0df406345ab9d86039c09f8587298a221a2cbcced0b2e524a2cec49b0a7e168a235c46b1bb5165e6ed843f294515cea5c8f468a73528c6ed45019a561eba27ec4a31b01138e07380d91e9e005c6ed446781e6116424f43fda88e4d0c05b80638cf6018a1dec7651b7d0dee6d58d730b16368a141c68b0bee0a0cb7c42af8d3e311c15786c8857f136c15f436b8aa21c541b5915b0dc233bc3a0837b0d96136426d861a86f715441b5874104321c548ad86e119de0d3c0068c470b490dae1b5862f0c321544b2d85a3116a311a1b5c5510a71044e4088c6c80cf019c0d14047811e))))) (q (q (q (ReplayFast.packedGroup 6 0x8c5f740378a1a157200fc7a50f3621143d7806718d9007600f8ec3017e376c07e8e73009204fc0458f51003a360401b80df00863d3c03e8e9f01423d4c7aa858b0a220264460842f03da116c22784570d3e3d1c1c6840b051201e46368413108604943bc409981163d4407e8f551d86162c00f8535006501f605f8ddb00863d3c761801d1b02037c04c912901163d4407e8e73027e007c0818175060a10fc4608f4b05be51a2021c08b1ea203f4739801f00fa3a7c0218f5480fb022c7a8840f1d86163c00e8d8101be03f4739801f1eaa144403c841302163ce200ec0b7017e376ca51801d0f4a21143d0808b1ea23b0c07e8e73027e012400f8f531eaa038c2c5806b18d9007605f8ddb01d6022c7a880fd1ce63b0c00e80a500fa221c8358f3f202a0c9c07c8e2d1d3e3c54a3d90571206227a05bc0fd1ce6022c0de8f50814b022c7a880fd1ce602fc6ed8ec3031e3a7c4648f54813302fc6ed80a501321ec40458f511d8603f4739813f1ea6511c7a780e729b502963d88ec301fa39cc6c080df014a3ce405b810b09ad02de76180fd210239ca052cec31b02037c3d880fd1ce604fc20981a081173b0c052933301fa02fc6ed801d002e05640ad8f39202a38b405f8ddb1d86007c0c78e9f1c8e3d547a9808b118210fc22e8d8101be0c148948108811703f47398ec31e96145c443904f0f3a0b8c17291291e7a022c78040a581fa39cc05f8ddb003a007c0868f4f002e05640ad8e2d1e72046418e8f3f063e3c5414580a5110e02dc7a540a581de230421784870cf2029208cce2d1e7202fc6ed8ec30f361ebc08c80df1b020264a238f52823303f473980bf1bb63b0c18e82631e7e063c74f410d9d8603f4739813f017e376c00e80e7023238b47aa81b1031e3cfc18e8f3902b6043444387a10f3620943d781a30f0a03ac2cb846a821b007c08641b19eaa03f473981191c5a00e476180e7027e012400f8e9f1c8e098c2dd91430f663d2c286841904ce3ce4687831f1eae3b9478a41199eaa128c0ac8ec301fa39cc09f801f0232360441394290a1a110c4658f46823303f473980bf1bb63b0c00e80eb1b4e28dc20f8f4b1e8e145ca50849720d503f61b08ec3023203f407380df1e9e3604220962d1d8600740aa84e281fb03f405f8ddb03163a7c76181731aed03f67618145023202fc6ed8f5503163a7c00f87b3108203f47a8962d0b163c347a984d51e9652e421f84612852360207ec0bf1bb63b0c7aa8191003a007c0aa80171e9e16340ef86d70066008c1d640bf81fa3a7c0ed80bf1ce604ce0c683ac817f3d540ed8ec301fa3a7c0998f53293238b40a280bf01b2007400f80fb0362056c11e85670a021cd439b872f03463d5c2c68f4f1fd23d2ca868f47081a409c10181fd1e023c540db94bf0ad20bd211ec3ff083221f47a541db83b6143476180fd1d3e04cca4c8e2d017e03647aa823d200239ca11ec13303b6008c28680fd1d3e3b0ca4c8e2d017e036400f81550a5659b47a58f4708f2100423b87b51aed076e7aa801f006603f474f81331d863d4ca4c8e2d017e16347a7951b1b02076c23784790af615fc7a58aa9244609520edc08f028a05420d8cf3d017e3b0c06c8d5b1e71059616f888682673d547618f51029a02fc00f858b1e221ecc4208165081e04ca0b2cec3017e3d440a6858b1e221ec489480fd1d3e3d4c06c8f4f2a3613f2099cc6d021b143401940bf81fa3a7c761801f1ea604347398f55017e3d442c580330a1a04cc7a7951b18e61e12099c58b029a103c63688410c2102fe07e8e9f021a39cc7aa818d1e7e014400180ff1d863d4c05f801f18e638b43c281812a363cf47a7858d08ea00cc2968527279e419c1b18620821b000c07f8ec31ea603f474f80d9003e043479c84132a363d3c0998f51293238b40c08f3d05e63d54676858d09263d2c2948032826703f474f8ec31ea6043479c84132a363d3c09f80d9003e163c08ac40f00661434089410d81fa3a7c085c331025e000c7618f53003a0c7c80a8f15021638b43c281b103020a3479e856b03d5042e7aa8ec3003e52647a8858b00660d2c78686d681fb02fc0af819318e603f2084c7b11aed03f67618e2d02be391c06c8d771c5a057c72380fd012e0592045c25327de3602043c003023d012e0018ac4808f11e44ae40438a22162466f402b836e521a00ec01d2dca012a00ec0471c5a012c00e8f51029e00ac74f801f031a063c7618e731eaa3d4c6ed85110b1603640218ccf1e9e1e6ca8d87af0f0a068a023c02b04e23a7a00ec0870116007c2b3802b1d3e012c76194991c5a007473980fb082a063c6ed80d9008e008c79e82e303022bba023cec300563a7c7aa801d1ce6012c7a994991c5a052c043808b003e00cc2c68f4f2a3636043c28501021500760158e9f003a0434185402b9d86011c015810908ba3d4a084d3330056057c00f93b90065038e22e84611e9e08f47a34047805610fc0af804b1b023b0c26b814b2a3a0c12015c15f003a012c0fa80830116007c07180091bb63b0c0a580d90056137c099846f1b02135ca568f55006e016c3c587890b161ddc7a98f51094a0422015cec301b2052c0af81f5010e020c0458f4f022a011c05e802b004e11bc974878b0eee00e40938e2c808f3b0c6c084d7008d00ae7a78ec30296025c00f80bd0056) (q (ReplayFast.packedGroup 6 0x2b8c40c898113162f9438d8911059e0ac40f684a12a060fc41e2892a816f161c3849379115622944c7833b09e63fc42bf80032d722b740b58c2517ca0a3c5748715016e0d6c01040b783a22b9c38487510e2a2b8c14285510046155c4d69379115a263c19d885f0afe000c1f78add068e0c345f281c3016d0a16940829683a31d441c1871506d626b40e891b3050907460e880230aaa155c39b802527ea0a22142c4f30e2a49e49e485370bc6151c604828515b90a5e001833a84771a8c543421789e60a343f140cb8b320032061c6cb0b4a0b0c160805481075dfc3ef800c80af13cc83a85750b322ee2029d0350aa2014c9118bc900ae1544aa981f280af014c9118551179247344528ff111562174041855100ae0a9451a40578106014c5f2823b0aa6153c29f86fd0e4a1d54198833b00ea015a041c0530106187404c40838aa6153c0298699057e013a029c2b9052e154c2a78053274a154404c80830cee0b9431382af270a085c061839f01962f2210bc627217d020e14b84f32aa602642a9854f00a61544a108083042e0d942cc85bf177215d43e296c686cb13ccaa985530a9e014c83a856d0f8a384a15cc2970aa22afc04c85ef0aa2554c54685530a9e014c15c842b15364ce4172836f17d62ae215cc551274a2b1caa98a8d0cea02642f785a914fa154c2a782b91c423fe45f588ad15725dac33b8627055e047a15cc0990bde15449d28ac70d1a154c2ca811f070224c214bc551052e2afc2a88a3505725dfc56342b9857217fa14bc297023629ea14bc53f052e5b9c4c542978aa20a5c29f96e68207055415040218042040a04cc021013101e60108078846f008411b422180420882157c021055d0ac601082b083a300840e841978042065a16bc02105ad0d8e010836486bb00841ae40d38042034a006c0210019001e0108006866b008419a40658042019203fc02100fd0d8601083f682a700840a94355804211fa056c0210159071e01081c6836b00840da434b80421342197c0211c7d0c9e0108f18863300846754305804213b2172c0210db108d6010823485bf008447d42a1804226ba148c021065d0a36010894e84f3008413c428b804232ba144c0210d9909d6010884c84e3008464e426d8042323212ac0212e0107b60108c8683b7008463b41c9804231c20dec021099d06e60108c488367008462341b18042300a0bfc021179d058e0108b5e811b00848574077804213da03ac021147501ce0108a2a80e30084512405580422882029c021143901460108a16809f008404640258c360086039805309f600940388369009e0154010849100e606e40288b3113f501460278055004212440398369037201442bd807480a301cc3ef804f00aa0084248805100eb2cc44eb4051804201540278051094e06c41de407180e2161c02780550042124403981db140215ec4ee4071804a013c02a8021092201cc03a89bf13ba1c3c4c74025809e01540108491004a01c203ac021037901ce027825500a2064c02a95270042124427781c880e313bc4e84021aaf6126c012807100ee008403984e500ea09b207ec163014501d601280fd085a0154bcb815f070605b412a802500a601d451e8999116624d203ac053006601d44d2893f0cda472203ac053198225fc459892680e7161c012805300e201dc1c780c70632554c2798599201a1382010c053000601cc0108381024e014c4448ebd08ba50f201ac58706d613ea012c02500aa013c0f6402582fe161c02984fb02fe01d401a815f00a601544c69553004a26d433a816d0366267a012c075006a0154028853502da194401241c993ae05b408d897882ff05fc03a80530392095451781db852200ca0bfc17f00e212a4a1e807300ee15dc84584d30896569a0bfc1db287a01d401a817f04e254ec01987bd18bd09c601a951b037b015402784ee82ff014c48f816d116625e203ad57b070627cc01a816d134a014c03a89bb0cea057c8e481bc80eb27cc218803504e21b544ee807513e6422c5008053006a05b44d283752af60e0cb0b40759416014c0e4825514021ef42bd80750a82546c775817f1ca909c62c3803513e6014c27d836b148a046c0b689a484c70e04001425580e6015402880770eda159c29a423da856000a0f6d51f0a75078e7ef8b211f99076e11482ab0d3e46d20ebcf1f063e3d620dec393127d06e69bc88af0ede06e44f681d3137d06e62a481b92dce272a0d8c5131f8101d6505850d00e6015402780770abe310201ac04f0069014e029890f009e01440c9957b02be0e3c1c988e3207a047a029c39700a64344480405380a601d41ca88d280eb06c4483836911fa17dc03a86af00ee18e402981e31e6906c6357836911fa01c40298077036223d4824811f03c606f447193bd0d4e23b427284a71e5906f61b488fd2092047c0f18053070a0e5c79241b192b6238c1aa871100e601c403a8077209249e408f87eb11ad049633a92390e890466279871511c9043633e8d4a82171bf49dd8a028213114c903410381fe300c1b840fd809e01542e8876304d9038e2f795ec818b15c42b7865d23ed02fe34d846c816f1274ab640a584aa4cfc39c40a1800629aa04cc0d30aa6153c366974d0b32422a045c417268101f601182a080f31c540eb8b812366155c2684067820a031409c4043a922) (ReplayFast.packedGroup 6 0x3e1c21181550abd06ae76b8f8f0356162c7c58f870a4e0a046f3818b039506ae09a8ed718e638f40a2803908de3e3c0ef86d7050a14ac1408f7b1bce11c40c58f81015e09f407780171b0e068c0fa82910f6a06ac7c842858e2a11bcb388f8b050a178c83e8ff3244d0a167c78f7b0a6611c427a94571f0109f607280df01b23cf46c68de7294650dc228845f04f905e61fe817885033e3c237847904ff07147bd41a79f1600340d342519e0a0bec60441e584023d620d7cc73015d03ae0758249047e094478283f3286e334413282ab05023e44284833f1e3e3ddc7bd81af2a561ee40f2426f81ce039406c8f811e7a379ca51868108a208fc1f9827d286d06de2c68f8b2a363e02037c1b7263609fc132806f0039097e76b8f59029600e43bb87b302aa420473d425d85aa0c3a114c34313fe0c3a10fc7130e36158a046c21b0119085e07386048377108c98e40e384b601a6034811f034e038ca3e8aaa81c702ac5578ab301c629d4b8d91c080d3038c53a8ab3034e00cc034903d0e2a057c15841a781c629d40558aaf0cda36640d3811f04b621a455941a7834e038c6cc8a75125a2aca0d3d049144d038e01980e301562abc80781a681c7038c2bc41a781062a14071c431219102ae51391a5156600cc2798dbd02da29d41c3803309e636f40b68a750e2a02ac01984f31b7a05b453a815f150a085c3df8a62815710c421c8079023e2aac1118671130e08bc5314093aefe1f7c0d340838126087c04180ab209a02a451386fd0d1210fc501909f032e02141c18053001a088419d908b20ea09e422a8229054e195c32e81bb052502ae04186af0126087c215868904be19bc21f825d239a19ac13780ab115a229455c85ef103220744398ff12a06112435c83c500a61a242e0886f07b611f46b594cc815315fc05440ab89ba0eda041c083016e024e041821f04be024c33791cd0cd609bc4568abb0bde20643799503078a1702049d04d043e1a2412f866f0d5e09bc8e6909f115a21cc35c820701c603142158819089202aca8183c5087e13742bc8d171b4a5a8443a80930afe29d411193b2818b014c11b4083818a10fc041857884df19bc13791cc818b087c12f843f239a22b440c8915078a1abc7eb80c52d4e259c3ef93132d19087e142821f050a2a6c12f866f23a6488c08f8283152d0a1614282af15220a145988a9d04be0a5c19585ef046e14fc8e6910111562a544169243078a353214bc96d11050a1621f8579087e1abc26e8a9316622a7412f8fd50afa2a4483a956509e61c540b6816b14e200844b98a5e84bf1abc21f8a0d0942097c54e82850fbe0b42142c43f050a10fc0298a0c850b283424d822084bf128412f8751043f40d410f425f887e283424d81d1800e16820cbc8cd0ea900160738471000901c602a800d00e102de81a8bc8810b0214552809d13e62aa2042c0850cda027455487df14e602dc08f927f18a2298205bd049155102760cb8aa514e6027433c82bd1a52112cb76917f153e2a4455186930afe1c143a988b70ed602dc4b98a60816f20ac91b8aa0813b065c5528117050a047c0e886751a520aac114867b0d3e43948bf8aa3013a1c14346825f016e0dbc1c083172a960e0cbab4285832e2a9453983890cf60af487c8aa722fe465c55141d18cea065c5528a7303a2188c69441d18cee07448ac811e83a3246c4b08a60834f020c2cf4197aee629ca071d1c1206a29ca05bc2ab04525b1a04cc4a70e0a15fc80940878c460c6a03fc5490af6470a030c11f00fe0264570806115be15ec2be80e280ff065c04c8ae1016e018456f85490e02164424d807f1156229441b885d1fe21c943fe808715c6180457389f315d61d4c3ab8877063a10dc930881a810f245c04c8ae1016e065c0308adf0a9216442c9807f115621743fe8411033a067c48987010e4a08243ba8847114a3fc42db808715d62e9c56e854313e62b9a043c72721ee183a03fc099016e021c030871d239a4de491b874915b62b9c571836f057a27ccb26807e832f026457080b7010e018456f885510a621743b587fd246e17bc4b08ae281c7074457540998b0e0a94030c50d016e0184573866d01322b843a289c51156229442e8ff12efe2bac37e8c6301c6468204cc09900c22b9c05b955315b647344528ff1034e280a04cd77f15d501860cb8ae1016e4e9457586fd2aa62b6c33a82370a7e018404c4197832e4e9457541d1974e2b720cbc0b70dfa065c45c88b710ba1dac05b923723421d2457185ef12c20a5a0cbc4f3016e161c6318add0d3a401c21b8be51316059c4ed8ae30cee0e34612805f032d02de05b8ae7050a2b7c57481d1114a48dc8e68ae300f22b6a0e8c2b915d22cc4575808701fe02dc573828515be1c547f882b1092a085c0b581b103a21c2402f88770ea902de5748b3115d65c2c1428adf05722b845748b31016e2baa142c11f00062ba45988aeb05722b843938ae7057e48dc14242bf8afa1c1c45588a5106e3fc458e90f707b6146a15cc587054a2ba4157c00717d10a96063811e852f0ea408f428590562b8a0d3c297034e0e0c88541a795d60a1438180b70a962b7c275857d16e622e441b885d034d0a161c1828522160a5e4c5898111564de2142cae115d60a14063833a850b2bac38e955309e62b6c19d866f0006473468688ad1156))) (q (ReplayFast.packedGroup 6 0x69a015c0171f0e004401396711c7a3e2ca5c84571f02103c0028e7b027a1e64422800d18d9009e00b80050ca5005e0028e7b002238f409e8cf9004e161c76b803b002e00ac0d187af0f621e6c3c8888711fe143427582c706664f447ac87dd29760ba41018f90805700bc0158f7a805f009c0088f8f01fa3e04130801700d63b5c01d8587000a39ec71e80fb027a11c428b8ced0262379c3d094a3104a5352015c01104c2005c20c802b049203c40bf81e51e0900ae00b801d03f2081c0ff8f1f1f2200ac7824017804e3b5c01d8587000a39ec0088e3d027a00e4024802f01fa3e0400b87770f660f5a017c0271dae00ec2c380051cf6004471e813d0072012489f801704fa3e0200bc0271dae00ec2c380051cf6004471e813d080610442048f7b1f223ddc1dc802f03461ebc3cd88870a1a005a017c01104c251340514027804e001473d80111c7a00bc20f84191ef600f444385171f1d00f67bb8f81000a39ec3d0881329423e3a017c02f1d4a009c7c08ed701ce001473d80111c7a03ec09e803d04c23e3c0db80330a1a531a01ec0271f023b5c071858d1f1d00be76b80111c7a05cc0138f8101ce001473d80fb027a00bc2868fff026100be0138267000a39ec76b80111c7a05cc7c080e71eb20c747b9831f1e3e05ec0379192804f3b5c2118027005e039475280051cf63e2c1fe8d8d0122004471e813d20ee1e5c059402f9d4a004471e81790101009e013850d1dae00bc6c6951b1f1500be0028e7b0022083c71e4027802203f47c5951b1b1a3e3c0138f7b2a1a3ddca8d8d8d1dae037c21181bb04ce00bc00b8f90805f3d640088e3d000a39ec024840d0412097a013ced7000a39ec0088e3d01f6145c060942680233b5c7c780110b0e16342c58f811f0e108c2524011804e00440ef86d700661c541394027802205640028e7b1dae3e3c01d80270a1a049ca4c8273005e03e47528529284e450c7bd87a11f16004c4098599289a3e047bb847129c9009e76b803b00223e3c0ac80051cf63b5c093949904e600bc01380f91d4a00f47bd85bb0a2e004ca138f8b288e1e84a268f81102652847bb403d8832087c8e24017800a39eca5d8ee503ad004611b80050ca63e1c73d8ed7027e00cc29a8f8b00223e0420b950d07fa3ddc6c6840b01be044a008c0051cf63e1c329813f01ce103c089400580223b5c7c780050b1a162c7c08f8b1f0e05540dd4005802206ac76b80051f0e055400b803f17de26142af8d13083e108c2138f7b1eee3e047c8804d007a381c09c814b1d4a00b4173805b040e07f46f38f3d1a123c7a01fc0051f0e3b5c01d806500ba10640aa80111dae50047038139038a00fc71e8ea5005e009c087811107ce087c0b7940511ca4d9401083172325019676b803b000a3e1c00b8155002206ac7bd804d00ca3e0420194011c0e04e40a58e3d1d4a00bc0d187b70072016c3d787b5087e44fc6f3880f104a56ec0fa84bb1eee0ed422183e11b1a17ec6d384271f210196002827d1f0d00ee07380eb1f01005e0088e07035d001629f82371dae053429f801103563e3c0ef8a27280259c47c580171ef6101428784d5107a210c407882507ca0f7c1d99457000a3e0200bd09120c63fcc98793ff02dd004676b8f8f028a005c7c3858b00223dec298852f0076077cb388c090dae041407f82f70e7900ee7c78ed7002e3e1c2c581450a1a06ac01d843f00ca3e0422c845701c2038a032c14d01ce077c164403b802252e47bd40119dae005c7c3814d1f1e162c0a2850d03561014636883d107e203c894895d07be3ddc1d9801100763e0420e83d11dae10fc22c84571b1a03847b7403b8a1a06ac00b8f87080a3b5c0a681451f1e162c636883d101e0f941ef83b312ba3ddc4218825000b039c00284bb096e17ec21f95b11f21005e2958f7b0a4e14b40aa81450a1a3b5c7c7803b0296005c2c68f811f16108c2b380e500ca10040c28f7680cb1c7402681551dae01947c8873702c63d6400e82051cfa03743f74065884601340aa8ed700da3d6403380651c7a03f400e82071c1901b62f7833100da1cec07f800281cb037c1378d8c80db082402681ab1dae01b473e88151e7a0f9407a8a150ba63c7a00bc14503be1b5c2aa81ab1dae09447c0827f1d4a06bc02d8de701de064400b80e51e7a05fc1d5401784a23e040aa81ab1dae09fc0d781450a563dec29685270076077c752805b1bce005c0fa80ef0dae013489f821d1f16101c7bb8f9108ae0a4467e427f84a23e040d58ed70316379c7c594992a360d0471e4251828a077c36b81ab0a1a14ac7bd852d0a4e00ec76b80e704fe07d406a849b2ae60a4c0d780032efe06341fc8be71ee60e1c5be403b807200ec1288e3c84ff100c0268284828b14340d58ed70b0e0a047c085a301ce14ac7bd804d080609fc71e8039028a0a5c142d59100da10fc40a8284852f0a042d1854f02aa07d40278ed704fe38f40a282810b4614ac7bd8f810b0e143414981af02e2063407883ac8527100c0d58ed71f1e085c3db87af087e203c142d4e529623ddc1d995ba84ff0a042d1852d04e509f62cc8f8a8297055476b814b028a3d640338e3c81d7039406f80d904fa3cf46c68de7097e03aa0d5c1ab04fe0a060658f8a84ff06ac2378f8f1f02168c238827e835706ac01981ab1dae3e3c2c6858b1f02) (q (ReplayFast.packedGroup 6 0x51609e8237293209ec0014143acb202b431840c9827a05ac0b382372932154c2a780530006050c064804f03aa000a0a1c0ff091e0b4c492413d89e615d4aa990750d5e0034705854f0cba195c065900700b258ac2c3850d0326528c09e8143028a000c07f81b92cee3e0a0a2c059032a0e0cb5184f3200e554c041970b151d050e76689d31d6a209c715413d832640742104059818a0164845813709e6000c14694c9046d016609b86af2aa613cc2c3850d019604f40b5816d0ad6062c0c6895501d64f3c8a4853f2992419c017800300420ecc1e183c500b213bc1ea405989de016434391cd115a22ac452881910e620b47f884b10a06142c368811d0ea6160c424880510061ebc0d48ee929c63b9a09ec6af1ff610f4b51833509e6401c06581372aa640d44aa800d005e5324010800282734f241f684f31ffa04c60b58020824b19c455b412185fa49640e04119804a0eba089c4af1b790376000855c805f00bc06e88568223276c4c5410f80060e04002410b8b36001207cc3450686013a07bc229036503ae006908a81d308dc0a4803281cb05640da402f805e215a06ec083151d030e37085c0818320a44168ff111564862059c00300d902463578b5080d72a0455e8a3480cf019406296b92efe019c036903500d60e0c1c9811f2cea29fcb858a7a80d70314071977f00ce059c0af903500d629fc4bd8cd7158a05843a4866d023e22b490288732eba2a740419789189e17bc9f18ac10be22aec08c9495119d01ae06280e300da40d438a84f32d721c244b98167044a0dc416d85c5037e019c53d970b131e0cec2bf829b14e1019e279806b00cd021e0f98a8e81031ffc1bc407985c601b203bc22109b61364012406f86d60d3c1a6806f03665d02037c34f0366030a036c08114d201e4071806d010e29b437e806f08de235446c809114c215242be921b0b22164c05992b50ea61a5403b811e816722e445b885d0ed647344754091810e29b4037806d086e432482e408180f2038c036808714da1bf4037808117ca299c4c793792dce17dc45685890b65020603c80e3010e29b43938a6080f301bc040900d0dc201e2040c06d010e29b42bb8a5d239a22947f8809114d20204501409180da01bc2bb8a5d239a22b442f809114c22f941728a6723be2992048c57714ba01bc036854515a244042f7946b14c901e6037807914d213242d0407980da01bc8078a610a8a021c536808104f20e640858a650bde4d6a036c08714da01bc05980a1201a02040368079046a53f203cc06f010e29b40718079012229a2059c0a100de021c53680b3000e01e2059c0a1000e028453480e3012301bc0438a6d0e4e0244530406f8166030453080dd086201bc05090c90236296a037d55300dd03760608a610166037407280a081bb021c5368a5f0d261bf406e88a51fe2065c82e40e586d601ba060ca5f010e29b484f88b70ed6030406ed1cd14b903060438a6d14be0304071909f117a1dbc45c88371176420c2c0870701661a4c06e86430c7e122408f901b09d62c742b0888f08e60c8c87640dd810e29b45208a5e8183297c059808714da03049438a5c8183021c5368581089602840f38545117220dc42e8241207640dc53340b3810e29b45348a5f010629740599553149e2982059ca6914be038c0438a6d015715fc384898e810f021c5d38a5e810f5dfc3ef8087046e038a043d1d3023e5dfc530857b0e1e488c53383dd184e21ac41d8b1c80f31a74071806f14c21504383857d243610dc80d849b2dda29748808a65008a13a4043406fa34a29b4037809114bd01be071806f14ba04941e283c922ae2992037c0e314da15fc33c82bd22fe299c87b88b70ed648dc03c8a6480db0244530870700da29a439387f301c622dc3b591cd24622972036c09114c201bc0368a6680df0fa430c823107b601bc2be80e30ab61324144406d8a7e13ac03680e30ab2156c22588c70992297453291cf0bde0a22036c57d232e01b44e08a5c812302045f28a670122155c2aa91970bfe29741a48a688123020438a84f30a6e5c2c2a38a6881030e0c812838714b501de06883870466296a037c70700da038c22588c72ef64a52036c70721822c72035c0230e2a14dc11b818d026a0af41d7834d00fa000c01180ab0292317c1a5857880cf001438a816d09e60dbc0328003018a366403580670cae1a04b8a406b8a6614dc09a818d02920eb420b807280cf155c2aa807300ca059c0b683b11f521cd417540658e2a49e42aa855706a9016e27c83c2809b1b8c6fb40199ffa0062008c0f500210126018823a807f035407b403d9bfa109201dc3571bc100e608d8a6e805f020c0f9400b8c021a1c33886fd246e1194ad9933527aa22b445588a5081621cc42e8ff106561c8c3aa80e9029e0b841c5800a805753b4a514027836200840f08076802f1c54011873c800b00140728ed680231af424f84510ac9001600b8f87000a3e3c2c58ed6800b005c0028653004e00ac00b8f87000a39ec0088e3d01f63e2c0a1800d1e1900ae00b8f870022103c07e8f80804f005c7c380051cf6004471e80fb027a00e467c802709fe00ac7bd8405005e1e4c420952d02421534163889927360ce41019170805f004471e80051cf604f43d981a31dad00ae00b8f87002238f40028e7b01f600ac09082dd002e) (ReplayFast.packedGroup 6 0x20dc42e876b00f2466453b8545207609042f7898b0d324c2203cd553010a112c53e870706de15142758301078a089c538909f117220b442e8507014201e439241098b02089c53840a794f619e404286fd044a15f405386710d2242dc53b40a7810a15242be843f0dfa238446e8cd526e21d1434888a510ba3fc463188ea8143033418083c50a8a562c27587ad0a0d017602e80e3013a01b407f80a7019a29c429080a0814f00e404e806d01fe48fc08f81090a4218ac16280a702be4de487f913a82130174071812d0143229c042405d80ba29c43818059012629fa02cc09d00da0334336803901fe0dbc02c8085213e22e4499885d14ee19f4ac587ad2db90176049871d014100e638e803902360172050c6511791017604e806d01fe0dbc0668a6f239a343445588a514ee20b442e8ff10142021402e810909690286adf87ad2b15017653f86fd0d0e01743aa409d81420dcc112898b022228c408b8a6f0106473468688ab14ee20b442e867f2c9202741519544822f0dcc050898b022228c408b8a710dfa19b409e80e31e1a1c9c9ea82a3013904f63518304822f1a041b980a1131604445188225015201a4aa98085213e160445c836d10ba29dcac582e32db904463508ba721be29c404288a7018f024c07140a18cda0cdcb8795ee813312b43379035018e0a7408f8a7d0d1631440508381022222b440c88730d6617bc4b08099157104463378744818f031c001829d07020e5c1d640c7800650ac0018381000a0dd45d889f12e1502ae1d1801c81372754563407b954e01ec4408b9106ea026c9248b0681372e441c9837523a224b460940998792436422381c32cc101ee609807b06b22e4203dc00300f622dc3b5923710b6301203dcc13218a41cc583402786fe009a018c2cd09d61f8401887312c5e169c5608abb0c2e563c37981c30e760cc47ba8c9b00d900c63898031158100d603d8b79006a026cb85403580f62de40558b77006a02645b8846f0e1225ac4b780c7022e05145b785490afa29bc3389229033a067c9ea921b0c0e182425c8590818f02ac5bb809916e200d403d8b7917ca0442055cb75006a01ec5bc80ab218a018415e839301a20f0430c8d4281570264b8d8b70813302645bb803501562dd434e82bd295502ae04c8b77006a01ec5bc814b16de1c9cb4c8116813302644b0809b00f62de4063898b0c2a5c2c5ba409980f62de43848b2701322dd433686870136050caa5409b806a01ec5bc838b0135026604c8b6f2eda00d204ccb27006a02645ba80ab11722174aa289410546152408b4099964e0cdc04c40ab806a01ec5bc90c501375d7403040998b0e01ec5bc80350e1224649798437071610e40304045a2ae0114003862320fa414415a403594de00d44c58b6b01360dbc1bb8b2701562dd43368099027a2dba04cc66d00f62de414a95eb0131031ea3e8961074e0182055c98b00f62de49c2930116e241444b28061045e11145bb409b96d600d44c5809b16ea031c03d8b790afe058c87b8b77116e1dac9369199164e20ac5b8409b96d601ec5bc870922ba22947f890e7013615fc5b7403596d601ec5bc803516ea05340558b6e829b19b409ed23b013701ec5bc909f013500d6537813d00f62de45b586930e1200d41b78377164e090ca3e838316e21d5445d885f2ae100d603d8b7916d61a4c38480350c2a18645b88b770ce2058c0a693da806b01ec5bc8a6f16d604f4384803516ee058c063cb6f00ae031a0b1c57f05d900d603d8b7914de2dac349823107b600d45b7857f0ea622ec40e8439178e10a423d414d96de160404d413d80f62de4030838b027a2dd403d970b16f104f603d8b7900c20e2c5b586930e121a6409e8755117222dc42e876b246e2dc430a8c1f12c22ddc4ac8b26827b04f404d407b829a2e9c8e5806100ae27cc5ba807b0cda2cc45bb92230506262a0a6c145174e045c5988b7716de15244f9811716d62dbc2bd807b09ba1f7c7e8414b846e15440a2c13d022d050e1bb8a6e827b161c28684fb14dd044ea4c8112826f3fec86489a103d900c6166962e805356ac0b482d6804f00c40148026813f027c4f041338dd21cbc188411d9f3e3e942c58eda81ef0d4c1178cd680931c4c02440eb8af620d206dcff124aa1f22069c20b1dcd026e02b811680bb2f94147405780ba08dc2a7855300a6034c001805702d6059ca4c809b0dd21c6c294838106d6554c07b83b1062a0a2c5dc948125ee016c12a409b80ba08dc02980030136034c02b816b01fe153caa984f3203e0a34056908b01960a2c1c083b105ea4d4204dc0ff01a6015c2968133031a125417983ae80bb40d402c84f3013604dc11b855100a601742968a3500060ac407f828d02d6062c24a908b05a6032c24784ef02362e0a04dc4f3013603ac12b82208137016481a977f2c56215c0018a352aa614fc37b82f10dfa473445588a510ba3fc439280db0136065206dca350dfa0e0c1c9968705b1026e19880592c5628d4aa99499013628bc064c11b0029026e51689b280b304f4aa982372932016406584552cce014a02cc13d046e52642a9854f00b258acaa985870b4215ac06494a3145a026c05e80db018a1abc2868003023a050c1ce9207043e407a08ec29f1d5638ac3cd811d2da9032609e80592c56554c0b680c9028a00e604180391519)))) (q (q (ReplayFast.packedGroup 6 0x215c384866d054e047c91d96b0800f020414e80070dee2ec43369379054e22b403088730d161ad42f786012c49001e0408005000e03fc14e8083146a0adc15382bb1a820b6434a90c514f222ec45c88b7006a420c3b586810e8a48dc0068643174208fc05c82770b924d34abc90b727f207740468b8f03620c9c0e0812304e1020e9bc88a51fe20a9c8628060801b020407081710026001463995ad29320f64187800d25b602ec513837503363c343938b9081034224494825d07460d9a03fc003154901d61d58017075d017e03e8cf4805f3dac2c68ec8802f0e8400b93cf005d005e00b802f86fa098c02e402398be0a844cb4017854e005c02f80232d7213cc1d094990a6a5c840a4833d0331008e13180e2802f0e84011824d002e076c4d687cf01c5008e02f83a10329005e02f824d002e008c2bc843f00e9008e12696672a7600ba00bc017074a017c0ae8001049a0e841c0837d057a008c3e7885680eb0e9450883a106fa0a9c1c080230f9e364c3c08eda805f0e840ed8017005e000415e8856805f076c62f811d0ad601041598075144600ba02fc017144e0df41c083a1054e0adc01187f902060472011c0030081005e27983a507420eec38a8023002e14cc3a086f30836086c31a8be5140e017a03cd03500b900d61ba803480ef0d1c001407182fa4992037c1f7084e013202fc23701fe000c0a480e28053161c02b84fa804f00a438a802680bb00c404240458062021446d8067158d00c602e804517920174022800b00be0d1c036806f158a00c47e2406f8016011402e805f003a01bc3969739023d017e02f8ac500de5d6408f406f81ee058202fc03126f101760058387049501660608504808b2cc41cb89f3174e143404980e3008a28d40f88a98808b024c0718ba7008a229c54d40458cda024c071910b174e1c042a4805d0e8e22ac42e87210bee229c54b40258cda049200ed1a50016007408f8041045e59d4036401d803a021434f97390c5a18bc30c867b0d7610e41548481004a0354445401da34a00740228abb0ce2002c02c811f0d3e017c8e68483151d017e8d28031806222aa02cc22f18a201b2022d1a5057a002c37989450c465c5c08f873b19362b041988cd7065100760058973045e01b2005c00b008a29fc8d280078016011453f805f01c6018c003801d044a29ec04187df006a0b7c4274045803a002c02f80e300b20114397822100ee0d341a78a7b037a020c537404580c6021400580590e26262c00e8a7107ba1604037804514f62b945d680ed117101be031808500161c4c4c5801d064a29c2022c0590016017c07187131316007402285fc80b3017c071800b000e007402c8a6f0cea020c53d806f00160af40318085003a29c4112873b076218641b7898b064a1d3202cc05f01c6002c00e8a7100c602142c087070d26001c112844b14f619b457288bb10e64f6c1b7843100b21cec28f83b080b30d341a781bd096601c200ec05f01c6002c0e8805f01c6032c00e900f0109007602f80e30016423c53f84c914f61a1c25f8a6f06a21314265849b0e0e473445688a510e63fc435c87f3053a0e0c08c400b80be038c53e800b00b229fc00e80790936132406584c514f61a1c01c8df30bde180453b900d244a030a03cc05f01c6002c5378a7d044a08840298085239a4424455818714ed007600e805f01c6016453f800b14de29c40418a7b0d2629f437e8675270a01fc1b793db0b020314042401d801629bc0418a7b003a047c155805f01c601e4156401d801629bc0418a7b14ee017c071805914fe29c4215869314fa1bf433a82bd003a01e403f836f2a9609a4367407f857a4c041d88215187e08da03cc2bd019a0e04122827504520d8c3e1822080b3017c063400b94fa017c03f800b14fe02845d3805c801729f403f807914f6027403680cd001629dc02c8a7106de017c071813d240e25848ee83cf23cd01e602f807901c5002e02f80e3010201fc0058a7c80b329f437e807f00be038c02c808080ff29f402f80e300fe29c4ad080a7174e29fc37e80412d09029e02f808101c501fe02f80e300fe020603c8a7a80ff017c071915d114a024c7f88a7f213e554c042406380be015c071405f80be29fc5d3806314fa29c403f8a7b114e019c042407f80c629f402f91a514fd018e538805f14fe018c537808300fe29ec9d2808480c729c402f8a7f044a10c4040857b010a1484066806300be29fc53d922303a6262a040c081010a152438e81e8810310c402f8a7f0b0e089429080cd1e1a150c53d8063817e06fc09b405f8e12018c02f80850afa1c243488837163a0f6c90d901b09361c9c53d8b8d059629c202fc7090b0e02044528ff100be15e4807839b14e1017e384805e81031c248e68063806a017e02f8a7d00c602142be872709d615040608a7b0a0612241e2811f22ae1a5453b971b11cd018e02f806714f9017e2c386fd00be3c3453d866d0e4e02a49ea8085054629c202fc05f14ee19c415e810880bf10c43578681044a020453883fb00c608ac053805f02a502062c38f0d0dfa318c2bf82ed2eca22e4060885d2246587c177877b02020b8c04041098b0e3c3437e874527aa22942f78ff10f06318c53840a194f60734071407980f2073453f4079844e29c4aa980852c9e10c42258a7d044a042484f88b9116e) (q (ReplayFast.packedGroup 6 0xa602b802900f100463408010805f0e041be800c805b00dc034838100a6007c025806d00c60882007c39f001e00b45d3838f072600bc1a3835d0156001401880f30986096418181710072021c04c80e280630d745d380f9082e108c25e85350af206d2017c38f001900b6016802f071e03e4006c00300ba019c001805d001a02cc1b7977f00fe010408f975d0726015c071800100ea00c40a4407f801600544968cf28083002c1328041200a1fec458915d002a002c1328041200a1fec45f809b2dbe2f2200ac01500b900360028003001900c604497450061005638a8014803b0f6c5908e8d03c5005600e801480e7025400a406f816a0052036c363002901ae678801480d30af400a406391420052030c2430029017e357842e80b708e400a403d8d5e00f202cc34b00290156410801480a74e1400a405193e60052025d3c50029011e2448014807f10e400a403b8d32005201bc67b002900d633c801480631abc272402f899a0052016c4c70029009e3658014804b15a402840238196061200bc43b00b5005600b8015072e4a1451a811b1102303a00bc017002a0e5c9428a350236143401185870aba15045d388811706442c7ce898b01d60c8404f4017802a0e5c94280c9146900560118025002a13ac2a0857d12be1c1c02c921b0d22406c41b80e70a3a03ec00b82c715de06043a488a51fe20c8c3ab40178d22036c44788a524d5005600b903512a600b400b836f005e009c00b8375002a00b401185872d720dbc0128a351e1a4dc47ef9499021500be016903500ce215a016c07f002e50ac5c783751549005e0128017005a2d54a15892d171d00b60878025125a40d4031401785ba00b481a8016805b0b7403f4025809650ac5d78ac506ea00941a3838102c25dc4591402780be003c63c4025a8561bda00fc01f0761008e0118025206a031402e40258052008e51380e30066096c0018c21004e0d645cc4017800602cc03189731589001e37791b7002e003c1d5802300061bbc37482bd001e0d1c17a8761000d008e01188810046003c9e7805c80470a9c00783ab043240d402e80c500d20104011815b05421fe2011c0c500d2003c08e401f801e0eaa008c5e3077e11a2007c01f001e34541098011072e0e8c1c1829d071e0aec15e805d026a00fc039802303b2215c01280450e123ec42f7806b07d654c2011c00f003e0e8c1d08011071e017409a8213057600fc00283970016335c3288e20801f00b400f8249054e003c00883a3005e035c0118249210200c43d891290162023c98d803a805f00b400f8249054e003c017803501be00c201ac01f0746008a017c18f005a007c12482a70022003c1d18023005e00c618f931b1af500be84087b122524fbc18f931b1d3900b600f8249001e05040088e691aba037c0d087b1225202c49f7808f1cc6063c6e040239a2a3a5a00fc2a7056e003c1d083a3005a007c74b88f70061007e01a800f005a008c15e82a7056e0e841d18037003e00ba01bce6b006e0c7c77c4037820e23dc0954035805a008c0c78011001e0e8400283a3061a00bc7358dcf1ace388a016c18d00470af4011801f8742007a011c00f074200141d18023005e39ac18f8ef92e6600b405982e30256388a017c00f074200bc0024031800a00bc75b40238022003c1d081911812008c74c8eb71c3a0cb435f81ad1a39008e0028023005f0b8405940239d36373c6aa8e2280230044011800280230e8400882490025008e1d082bd003f0e5c278800680230e840088237293205c40518577145900461d083a3002205c4124830d00050046008800f074200141cb83a30726000c019818d041a007c07282b70045007e019949901d2546c1bd81831d11004615e83a1000a0e8c0088d3b2932007c07a856b0006063429a92db050e051c187401fa932000c94085b880230e841d182492932000c9c581c8801f0e8400283a31d92003c1088f6902ee060c7508d85031e0634a8d94991da228e47b182211bba04547b2400f87463b240178d8501e20e3c00f818f031a37847b58ed11cee03640d087af0f3600d47b08031284e003c0a8890b08de3d8c02e8037046e00441434037857a014c045403581b206843d7879b08f2145c0a8800f284d007e01a83a31d923a8400f8e77032237847b580d9012e00dc02a815125d23c8c3c58787020a500440187af061614340d28f610b0e011c4118f5c80ab11bc23c81c51ec100de1d18ec91ed63d9411b858b01c5007e1d18ec9027e04bc750802f1b0a3dac0c996bb003e00dc3d7879b20d6145c7b0848d0916159201bc3a3005e361476482171ec63da422e82bd0251007e7b58ec9027e3d9411b88c90b16144400f402f87463b2401781a50f6244a476480df00a900be01a83a31d92037c1d08005030600bc7b1806105823dac2c3858b1ed23d9409d81031c623c8c73b803702c9018607a85871ed6162c7b48f65027639b4791843f0f0100d61d18ec90742001401a8d850306037c03081a11e4631cc76840619d92361406f81830f6244a402ad44b01623a84047818f1bc100d615b824901e20e841d1805500c200d4b1f830f00de07dc0ac807280ab015411b406184920e8c1c783a1000a01840fb830f1b31018607880d5006500d60018587071e005c002800d80da0dcc00540078102001c00283751792) (ReplayFast.packedGroup 5 0x7ec03a80f9097a15e2003c00523a60344000818b0062289c0a4805f0a6a007403d8015005a3c347ef4005800e00cc0188a270002052400280232a3615ac0b3800d031a50041368035027210d4374853103da2ea424c951f00ea0484431801a800f000400281670062289c0a48199006a003c00b40058062289c000802f00490006a4c8001006203740b8400180665264018801102d6546c0038ee91ca602f40c0829900020012019c0310072289c0188033006e157413589968073317c0188a26806700c45138c5f0062038400080332cce325c0104037805e3af2018c02f006100d60488126806301dc00f40278002325a012c0fd0291008608981488033007c02a91ec802300442bc4017805e007a008c00b0936000c0038011250203a2008c49b000e002c00180170832006401083b90022019420c8267003d0086a42803480231064005800300fa099c03881670ad2044c2188021004a0134086831304a60042012c00b0006106407f83cd0e560be49fc8025004e435c024803d00dd009e07f80a50bb614940f58360804b063c03a40198832044c00396b9066a36f413394a71b7200640678024802f044c24d80070016000c01381330062118400b80af006b15a409840318016044c0b880278226126c003800b0006010c038802708c2107c0e3804f02aa00c40e5800b000601f401985cf00ea063c0698a2f1b9639a47be8e1c80631bbc37384f911860c4a013c49b000e002c001807d0066044c00b80210dde15a45e583470626094c3d440258dde001c21880250016000c1a380268043044c0058003039605ac0f6802103621cbc013c1cf0625001e00580030862289c0a4855d022613ccb5c816b02ce001c8f69435083e469c18c81b1004e03741d28054804f073c18a4007944e05242ae96b902d613cc089800b0006001c013832f045a11840b840278aba5ae40b3816b09e64994089800b00060374018966d026a14f4374871b062610cc1238026806313cc21880ad063207bcab04007944e05242ae96b902d6002c00184f324ca03fc294841908c6008400f80070a4603749fc803500e500b62bd857f175500565bd835917c1002e03c8039001a002c018801500d2011401b802f005a48cc13c803b007e011c3288045157e2bc455c4047ac9a15e201fc03107060cec0238060807713cc07f803b0e3659dc158828d05aa05ac01f8c94808b00c40288031016e016c00a404180b215e2018c07900624de44528ff10072002c8e080448073015c279816d1b7900c633691cb11024f3cb51811f001a002c1c1830702be088c162835f0ff622c43a2401d803a078c74285111f8d))) (q (ReplayFast.packedGroup 2 0xac0c94001805208f40008031144e00cc002802100223982002c0010062289c00680330af210fc22b845d00263d6c184802705fe26c41bd8189049e228c0a781751de63b8475b840b0402001402f8ee70a1e152c1f1807a800b00246e580d70eee268a000c00d0062289c0198005031e001c000814901de) (q (ReplayFast.packedGroup 1 0x7a000c029000200340358a2700d200640124003800600bc05740038052000c00b8347144e0084001801700020d0c0028157008100167ca90752802) (ReplayFast.packedGroup 0 0xb047a00bc00180012b5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39123 : (runProg 6 (evenMask 217) (s39123,get4 s39123 0) p39123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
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
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h42 h46 h62 h64 h78 h79 h80 h86 h91 h96 h106 h109 h111 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s39123 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z984 4),Z4620,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),Z5801,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2677,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z168 68),Z3826,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1161,(R Z4838 u78 78),Z1161,Z1161⟩,⟨Z2004,(R (R Z6165 u64 64) u128 128),Z2004,Z2004⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7274 u46 46),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4036 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1327,Z5279,Z1327,Z1327⟩,⟨(R u42 Z2151 42),Z6594,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z3002 57),(R (R Z7511 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z664,Z4394,Z664,Z664⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5537,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2418,(R (R Z6828 u64 64) u128 128),Z2418,Z2418⟩,⟨Z3373,(R (R Z7758 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z4692,Z1023,Z1023⟩,⟨(R u68 Z1860 68),Z5849,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2701,(R Z7091 u46 46),Z2701,Z2701⟩⟩,⟨⟨(R u65 Z212 65),Z3866,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4870 u78 78),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2033,(R (R Z6289 u64 64) u128 128),Z2033,Z2033⟩,⟨(R u117 Z2843 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z461,Z4217,Z461,Z461⟩,⟨(R u27 Z1352 27),Z5307,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2214,(R Z6673 u46 46),Z2214,Z2214⟩,⟨(R (R Z3073 u58 58) u64 64),Z7599,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4417,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1634 96),Z5573,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),(R Z6875 u111 111),(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,⟨Z3427,(R (R Z7791 u46 46) u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3727,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1107 86),Z4726,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1931,Z5966,Z1931,Z1931⟩,⟨(R u53 Z2724 53),(R Z7141 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3926,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1226 96),(R Z4897 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2059,Z6394,Z2059,Z2059⟩,⟨Z2904,(R (R Z7430 u46 46) u80 80),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z554 4),Z4257,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1420 u32 32),Z5359,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u42 Z2243 42),(R Z6727 u46 46),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R Z3103 u128 128),Z7660,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z859,Z4529,Z859,Z859⟩,⟨(R u65 Z1700 65),Z5676,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2600,(R (R Z6916 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3495,(R Z7820 u111 111),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3782,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u86 Z1127 86),(R Z4790 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1968,Z6078,Z1968,Z1968⟩,⟨(R u117 Z2747 117),(R Z7173 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3995 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1299,Z5228,Z1299,Z1299⟩,⟨Z2079,(R (R Z6489 u64 64) u128 128),Z2079,Z2079⟩,⟨(R u121 Z2933 121),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z605,Z4303,Z605,Z605⟩,⟨Z1476,Z5407,Z1476,Z1476⟩,⟨(R Z2291 u106 106),Z6769,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R Z7717 u64 64) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u27 Z932 27),Z4595,(R u27 Z932 27),(R u27 Z932 27)⟩,⟨Z1788,Z5724,Z1788,Z1788⟩,⟨Z2658,(R (R Z6991 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3566,(R (R Z7848 u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z990 4),Z4670,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1831 4),Z5807,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2681,(R (R Z7052 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z172 68),Z3830,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1167,(R Z4844 u78 78),Z1167,Z1167⟩,⟨Z2013,Z6206,Z2013,Z2013⟩,⟨(R u53 Z2809 53),(R Z7280 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4045 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1331,Z5284,Z1331,Z1331⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6634,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7551 u64 64) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4400,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1568,Z5552,Z1568,Z1568⟩,⟨Z2459,(R Z6844 u46 46),Z2459,Z2459⟩,⟨Z3384,(R (R Z7763 u46 46) u111 111),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4697,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1871,Z5856,Z1871,Z1871⟩,⟨Z2706,Z7108,Z2706,Z2706⟩⟩,⟨⟨Z225,Z3875,Z225,Z225⟩,⟨(R u86 Z1211 86),(R Z4875 u78 78),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2041,(R Z6322 u80 80),Z2041,Z2041⟩,⟨(R u117 Z2847 117),(R (R Z7382 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4226,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u27 Z1363 27),Z5329,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2223,(R (R Z6686 u64 64) u128 128),Z2223,Z2223⟩,⟨(R (R Z3078 u58 58) u64 64),(R Z7615 u111 111),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4471,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5578,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3451,Z7797,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3753,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1114 86),(R Z4770 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z1948 u46 46),Z5986,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2729 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u79 Z316 79),Z3954,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u57 Z1242 57),Z5194,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2064,Z6410,Z2064,Z2064⟩,⟨(R Z2909 u128 128),(R (R (R Z7443 u64 64) u80 80) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4269,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1435,Z5368,Z1435,Z1435⟩,⟨Z2248,Z6732,Z2248,Z2248⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),Z7671,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z885 u22 22),Z4534,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u42 Z1729 42),Z5692,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2608,(R (R Z6942 u46 46) u80 80),Z2608,Z2608⟩,⟨Z3517,(R (R Z7827 u46 46) u111 111),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3789,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1131,(R Z4795 u78 78),Z1131,Z1131⟩,⟨Z1973,(R Z6109 u80 80),Z1973,Z1973⟩,⟨Z2753,(R (R (R Z7201 u64 64) u80 80) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z353 4),(R Z4004 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1310 u58 58),Z5232,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2083,Z6510,Z2083,Z2083⟩,⟨(R u121 Z2938 121),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4312,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1497 u125 125),Z5416,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u109 Z2328 109),(R Z6783 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3325,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z956,Z4600,Z956,Z956⟩,⟨Z1797,Z5738,Z1797,Z1797⟩,⟨Z2662,Z7001,Z2662,Z2662⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),Z4677,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1837 4),Z5813,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2690,(R (R Z7067 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R u1 Z180 1),Z3839,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1176,(R Z4850 u78 78),Z1176,Z1176⟩,⟨(R Z2025 u111 111),(R (R Z6230 u64 64) u128 128),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2819 53),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4190,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1337,Z5295,Z1337,Z1337⟩,⟨Z2196,(R (R Z6649 u64 64) u128 128),Z2196,Z2196⟩,⟨(R u121 Z3026 121),Z7567,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4404,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u96 Z1583 96),Z5556,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6853 u111 111),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3413,(R (R Z7768 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),Z4706,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5863,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2713,(R (R Z7127 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R Z249 u22 22),Z3879,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u96 Z1216 96),(R Z4886 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2046,(R (R (R Z6345 u64 64) u80 80) u128 128),Z2046,Z2046⟩,⟨Z2878,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z515 u15 15),Z4234,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1394,Z5335,Z1394,Z1394⟩,⟨Z2235,(R (R (R Z6705 u64 64) u111 111) u128 128),Z2235,Z2235⟩,⟨Z3092,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z817 1),Z4501,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5585,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6897 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3470,(R Z7805 u111 111),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3758,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1118 86),(R Z4778 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1954,Z6006,Z1954,Z1954⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7159 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u79 Z327 79),(R Z3982 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u121 Z1268 121),Z5202,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2068,Z6426,Z2068,Z2068⟩,⟨(R u57 Z2921 57),(R (R Z7449 u46 46) u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4285,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1444 u91 91),Z5383,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2274,Z6739,Z2274,Z2274⟩,⟨Z3211,(R (R Z7681 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u86 Z897 86),Z4540,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1760 u106 106),Z5701,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2613,Z6965,Z2613,Z2613⟩,⟨Z3540,(R Z7834 u111 111),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3795,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1137,(R Z4815 u78 78),Z1137,Z1137⟩,⟨Z1982,Z6126,Z1982,Z1982⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R Z7226 u64 64) u128 128),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4016 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1314 u58 58),Z5255,(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R u57 Z2097 57),Z6534,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u109 Z645 109),Z4376,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1506,Z5526,Z1506,Z1506⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R Z6790 u80 80) u111 111),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3341,(R Z7738 u111 111),Z3341,Z3341⟩⟩,⟨⟨(R Z968 u91 91),Z4606,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1805,Z5746,Z1805,Z1805⟩,⟨Z2667,Z7010,Z2667,Z2667⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),Z4683,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),Z5843,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2697,(R (R Z7078 u46 46) u80 80),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z202 65),Z3858,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1180,(R Z4855 u78 78),Z1180,Z1180⟩,⟨(R Z2029 u111 111),Z6266,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2833 117),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z440,Z4200,Z440,Z440⟩,⟨(R u27 Z1342 27),Z5300,(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2208,(R Z6662 u111 111),Z2208,Z2208⟩,⟨(R u121 Z3037 121),Z7582,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u111 111),Z4408,(R (R (R u79 Z756 79) u80 80) u111 111),(R (R (R u79 Z756 79) u80 80) u111 111)⟩,⟨(R u79 Z1593 79),Z5568,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2491,(R Z6865 u46 46),Z2491,Z2491⟩,⟨Z3420,(R (R Z7786 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3721,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),Z4717,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1913 117),Z5954,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2717,(R Z7134 u111 111),Z2717,Z2717⟩⟩,⟨⟨(R u86 Z264 86),Z3883,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u86 Z1221 86),(R Z4891 u78 78),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2053,Z6358,Z2053,Z2053⟩,⟨(R Z2883 u64 64),(R (R Z7419 u46 46) u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),Z4242,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u27 Z1403 27),Z5352,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2239,Z6719,Z2239,Z2239⟩,⟨(R Z3099 u128 128),(R (R Z7642 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4510,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z5662,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,Z6904,Z2576,Z2576⟩,⟨Z3488,(R Z7813 u46 46),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3763,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1123 86),(R Z4783 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1963,Z6022,Z1963,Z1963⟩,⟨(R u117 Z2741 117),(R (R Z7167 u46 46) u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3987 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),Z5207,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2073,Z6450,Z2073,Z2073⟩,⟨(R u57 Z2928 57),(R (R Z7457 u46 46) u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4293,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1470 u61 61),Z5389,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2285,(R (R Z6747 u64 64) u128 128),Z2285,Z2285⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7696 u64 64) u128 128),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u86 Z908 86),Z4549,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1764 u106 106),Z5718,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2639,Z6980,Z2639,Z2639⟩,⟨Z3548,(R (R (R Z7841 u64 64) u111 111) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3803,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1155,(R Z4821 u78 78),Z1155,Z1155⟩,⟨Z1995,Z6150,Z1995,Z1995⟩,⟨(R u117 Z2782 117),Z7248,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z387,(R Z4028 u78 78),Z387,Z387⟩,⟨Z1319,Z5262,Z1319,Z1319⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z6565 u64 64) u128 128),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R Z2998 u106 106) u126 126),(R (R Z7500 u64 64) u128 128),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨Z657,Z4380,Z657,Z657⟩,⟨(R (R Z1521 u22 22) u32 32),Z5531,(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z6814 u46 46),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨Z3355,(R Z7751 u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z976 4),Z4611,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,Z5796,Z1815,Z1815⟩,⟨Z2672,(R (R Z7026 u64 64) u128 128),Z2672,Z2672⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z986 4),Z4651,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1825 4),Z5802,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2678,(R (R Z7036 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u68 Z169 68),Z3827,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1162,(R Z4840 u78 78),Z1162,Z1162⟩,⟨Z2007,(R (R Z6166 u64 64) u128 128),Z2007,Z2007⟩,⟨Z2806,(R Z7275 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z398 1),(R Z4037 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1328,Z5280,Z1328,Z1328⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R Z6598 u64 64) u128 128),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7520,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z666,Z4396,Z666,Z666⟩,⟨Z1553,Z5538,Z1553,Z1553⟩,⟨(R (R Z2423 u15 15) u45 45),Z6834,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3375,(R Z7759 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),Z4693,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1862 68),Z5851,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2703,(R (R Z7094 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R u65 Z213 65),Z3868,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1207 u32 32),(R Z4871 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2034,(R (R Z6290 u64 64) u128 128),Z2034,Z2034⟩,⟨(R u117 Z2844 117),(R Z7359 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z469,Z4218,Z469,Z469⟩,⟨(R u27 Z1353 27),Z5309,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2215,(R Z6678 u111 111),Z2215,Z2215⟩,⟨(R (R Z3074 u58 58) u64 64),Z7603,(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R Z780 u15 15),Z4418,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 Z1637 96),Z5574,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R Z6877 u64 64) u128 128),(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R (R Z2505 u80 80) u111 111) u128 128)⟩,⟨Z3428,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3729,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1108 86),Z4727,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1937,(R Z5970 u80 80),Z1937,Z1937⟩,⟨(R u53 Z2725 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3930,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1228 96),(R Z4898 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2060,(R (R Z6398 u64 64) u128 128),Z2060,Z2060⟩,⟨(R Z2906 u128 128),(R (R (R Z7433 u64 64) u80 80) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4258,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1431 96),Z5360,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u42 Z2244 42),(R Z6728 u111 111),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R Z3104 u128 128),Z7661,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z864,Z4530,Z864,Z864⟩,⟨Z1706,Z5677,Z1706,Z1706⟩,⟨Z2602,(R Z6934 u80 80),Z2602,Z2602⟩,⟨Z3496,(R (R Z7822 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3784,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1128 86),(R Z4792 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1970,Z6082,Z1970,Z1970⟩,⟨(R u117 Z2748 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3996 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1300,Z5229,Z1300,Z1300⟩,⟨Z2080,(R (R Z6490 u64 64) u128 128),Z2080,Z2080⟩,⟨(R u121 Z2934 121),(R (R Z7471 u80 80) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z607,Z4309,Z607,Z607⟩,⟨Z1479,Z5408,Z1479,Z1479⟩,⟨(R Z2292 u106 106),(R Z6775 u46 46),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z7722 u64 64) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u27 Z935 27),Z4596,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1789,Z5734,Z1789,Z1789⟩,⟨Z2659,(R Z6998 u111 111),Z2659,Z2659⟩,⟨Z3569,(R (R (R (R Z7850 u46 46) u64 64) u111 111) u128 128),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3635,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z999 68),Z4672,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),Z5808,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2683,(R Z7053 u80 80),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z173 68),Z3833,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1172,(R Z4845 u78 78),Z1172,Z1172⟩,⟨Z2016,Z6210,Z2016,Z2016⟩,⟨(R u53 Z2810 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4046 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1334,Z5292,Z1334,Z1334⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R Z6638 u46 46),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R u57 Z3013 57),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4401,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u27 Z1571 27),Z5553,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2461,(R Z6845 u111 111),Z2461,Z2461⟩,⟨Z3385,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4698,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u53 Z1874 53),Z5857,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2707,(R Z7114 u46 46),Z2707,Z2707⟩⟩,⟨⟨Z228,Z3876,Z228,Z228⟩,⟨(R u86 Z1212 86),(R Z4883 u78 78),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2042,(R (R Z6334 u46 46) u80 80),Z2042,Z2042⟩,⟨(R u117 Z2848 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4230,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u27 Z1364 27),Z5331,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2224,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2224,Z2224⟩,⟨Z3086,(R (R Z7617 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R Z784 u32 32),Z4480,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5580,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3456,(R Z7800 u111 111),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3754,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1115 86),(R Z4772 u78 78),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z1949 u46 46),Z5990,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2731 53),(R Z7155 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z317,Z3958,Z317,Z317⟩,⟨(R u57 Z1245 57),Z5196,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2065,Z6414,Z2065,Z2065⟩,⟨(R Z2910 u128 128),(R Z7444 u80 80),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4270,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1436,Z5369,Z1436,Z1436⟩,⟨(R u42 Z2254 42),(R Z6733 u80 80),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7672 u64 64) u128 128),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z887 u22 22),Z4536,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1735,Z5697,Z1735,Z1735⟩,⟨Z2609,(R (R (R Z6945 u64 64) u80 80) u128 128),Z2609,Z2609⟩,⟨Z3521,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3791,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1132,(R Z4796 u78 78),Z1132,Z1132⟩,⟨Z1974,(R Z6110 u80 80),Z1974,Z1974⟩,⟨(R u53 Z2754 53),(R (R Z7214 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4005 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1311 u58 58),Z5234,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6514,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2942 121),(R (R Z7480 u80 80) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u109 (R u79 Z640 79) 109),Z4373,(R u109 (R u79 Z640 79) 109),(R u109 (R u79 Z640 79) 109)⟩,⟨(R Z1498 u125 125),Z5521,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u109 Z2330 109),(R Z6784 u80 80),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3331,(R (R (R Z7731 u64 64) u111 111) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R Z964 u91 91),Z4601,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1799,Z5740,Z1799,Z1799⟩,⟨Z2663,Z7007,Z2663,Z2663⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1008 68),Z4678,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),Z5815,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2691,(R Z7071 u80 80),Z2691,Z2691⟩⟩,⟨⟨(R u1 Z181 1),Z3840,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1177,(R Z4852 u78 78),Z1177,Z1177⟩,⟨Z2026,(R Z6234 u80 80),Z2026,Z2026⟩,⟨(R u53 Z2820 53),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4197,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1338,Z5297,Z1338,Z1338⟩,⟨Z2198,(R (R Z6650 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u121 Z3027 121),Z7576,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R (R u79 Z753 79) u80 80) u111 111),Z4405,(R (R (R u79 Z753 79) u80 80) u111 111),(R (R (R u79 Z753 79) u80 80) u111 111)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5558,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6855 u64 64) u128 128),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3415,(R Z7772 u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),Z4708,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1907 117),Z5865,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2714,Z7128,Z2714,Z2714⟩⟩,⟨⟨Z250,Z3880,Z250,Z250⟩,⟨(R u96 Z1217 96),(R Z4888 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2047,(R (R (R Z6346 u64 64) u80 80) u128 128),Z2047,Z2047⟩,⟨(R Z2880 u64 64),(R (R (R Z7396 u64 64) u111 111) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z523,Z4238,Z523,Z523⟩,⟨(R u27 Z1396 27),Z5336,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2236 u111 111),(R (R (R Z6706 u64 64) u111 111) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3093,(R (R (R Z7631 u64 64) u111 111) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z819 1),Z4502,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1659,Z5654,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6899,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3471,(R (R Z7807 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3759,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1119 86),(R Z4779 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1957,Z6010,Z1957,Z1957⟩,⟨(R u117 Z2737 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z330,(R Z3984 u78 78),Z330,Z330⟩,⟨(R u121 Z1270 121),Z5203,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2070,Z6430,Z2070,Z2070⟩,⟨(R u57 Z2922 57),(R (R Z7450 u80 80) u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4289,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,Z5385,Z1447,Z1447⟩,⟨Z2275,Z6740,Z2275,Z2275⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z899,Z4541,Z899,Z899⟩,⟨Z1761,Z5702,Z1761,Z1761⟩,⟨Z2623,Z6969,Z2623,Z2623⟩,⟨Z3545,(R (R Z7836 u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3799,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1143,(R Z4817 u78 78),Z1143,Z1143⟩,⟨Z1984,Z6130,Z1984,Z1984⟩,⟨(R u53 Z2759 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4023 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1315,Z5257,Z1315,Z1315⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6542,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2974 121),(R (R (R (R Z7487 u64 64) u80 80) u111 111) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z653,Z4377,Z653,Z653⟩,⟨(R u62 Z1507 62),Z5527,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R (R Z6792 u64 64) u80 80) u128 128),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3351,(R (R Z7740 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R Z969 u91 91),Z4608,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1808,Z5747,Z1808,Z1808⟩,⟨Z2668,(R Z7013 u111 111),Z2668,Z2668⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),Z4689,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),Z5844,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2698,(R (R Z7079 u80 80) u111 111),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z206 65),Z3859,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1181,(R Z4856 u78 78),Z1181,Z1181⟩,⟨Z2030,Z6270,Z2030,Z2030⟩,⟨(R u117 Z2834 117),(R (R Z7319 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u42 Z447 42),Z4206,(R u42 Z447 42),(R u42 Z447 42)⟩,⟨(R u27 Z1346 27),Z5302,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2210,Z6666,Z2210,Z2210⟩,⟨(R u121 Z3039 121),Z7586,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4409,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u79 Z1595 79),Z5569,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z6866 u111 111),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3422,(R Z7787 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3722,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1103 86),Z4718,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5957,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2718,Z7135,Z2718,Z2718⟩⟩,⟨⟨(R u86 Z270 86),Z3884,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z4893 u78 78),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2055,Z6362,Z2055,Z2055⟩,⟨Z2891,(R (R (R Z7422 u64 64) u80 80) u128 128),Z2891,Z2891⟩⟩,⟨⟨Z546,Z4249,Z546,Z546⟩,⟨(R u27 Z1404 27),Z5354,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2240 u111 111),Z6722,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3100 u128 128),(R Z7649 u111 111),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4512,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z5673,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2581 u58 58),Z6910,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3489,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3776,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u86 Z1124 86),(R Z4785 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1964,(R (R Z6026 u64 64) u128 128),Z1964,Z1964⟩,⟨(R u117 Z2742 117),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3988 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1282 u91 91),Z5223,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2076,Z6454,Z2076,Z2076⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R Z7460 u64 64) u80 80) u128 128),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u68 Z592 68),Z4294,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1471 u61 61),Z5399,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2287,(R Z6749 u80 80),Z2287,Z2287⟩,⟨(R Z3237 u61 61),Z7699,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z914,Z4550,Z914,Z914⟩,⟨Z1765,Z5720,Z1765,Z1765⟩,⟨Z2645,(R (R Z6981 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3550,(R (R Z7842 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3806,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1156,(R Z4822 u78 78),Z1156,Z1156⟩,⟨Z1998,(R Z6154 u46 46),Z1998,Z1998⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7256 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4029 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,Z5265,Z1322,Z1322⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z6566 u64 64) u128 128),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2999,Z7501,Z2999,Z2999⟩⟩,⟨⟨Z658,Z4385,Z658,Z658⟩,⟨(R u96 Z1527 96),Z5533,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2406,(R (R Z6817 u64 64) u128 128),Z2406,Z2406⟩,⟨Z3357,(R (R Z7753 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z978 4),Z4612,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1816,Z5797,Z1816,Z1816⟩,⟨Z2673,(R Z7028 u111 111),Z2673,Z2673⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3621,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z987 4),Z4660,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),Z5804,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2679,(R Z7038 u80 80),Z2679,Z2679⟩⟩,⟨⟨(R u68 Z170 68),Z3828,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1163,(R Z4842 u78 78),Z1163,Z1163⟩,⟨Z2009,Z6182,Z2009,Z2009⟩,⟨(R u53 Z2807 53),(R (R Z7277 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4039 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1329,Z5281,Z1329,Z1329⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R Z6626 u64 64) u128 128),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u57 Z3010 57),(R (R Z7530 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z669,Z4397,Z669,Z669⟩,⟨(R u27 Z1564 27),Z5539,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2425 u15 15) u45 45),(R (R Z6838 u64 64) u128 128),(R (R Z2425 u15 15) u45 45),(R (R Z2425 u15 15) u45 45)⟩,⟨Z3376,(R Z7760 u111 111),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3692,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1041 53),Z4694,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1863 68),Z5853,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2704,(R Z7103 u46 46),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z214 65),Z3873,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4872 u78 78),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2035,(R Z6298 u80 80),Z2035,Z2035⟩,⟨(R u117 Z2845 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4219,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u27 Z1355 27),Z5311,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2217,Z6682,Z2217,Z2217⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R Z7604 u64 64) u128 128),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4420,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u96 Z1643 96),Z5576,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z6878 u46 46) u111 111),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3430,(R (R (R Z7795 u64 64) u111 111) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3732,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1110 86),Z4728,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z1945 u46 46),Z5974,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2726 53),(R Z7148 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3938,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1235,(R Z4900 u78 78),Z1235,Z1235⟩,⟨Z2061,Z6402,Z2061,Z2061⟩,⟨(R Z2907 u128 128),(R Z7439 u80 80),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4265,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1432 96),Z5362,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u42 Z2245 42),(R (R Z6730 u64 64) u128 128),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z7665,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z873,Z4531,Z873,Z873⟩,⟨Z1712,Z5679,Z1712,Z1712⟩,⟨Z2606,(R Z6940 u80 80),Z2606,Z2606⟩,⟨Z3498,(R Z7824 u111 111),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3786,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1129,(R Z4793 u78 78),Z1129,Z1129⟩,⟨Z1971,(R (R Z6098 u64 64) u128 128),Z1971,Z1971⟩,⟨(R u117 Z2751 117),(R Z7191 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4001 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1302,Z5230,Z1302,Z1302⟩,⟨Z2081,Z6494,Z2081,Z2081⟩,⟨(R u121 Z2936 121),(R Z7472 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z4310,(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨(R Z1495 u125 125),Z5411,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2293,(R (R Z6778 u64 64) u128 128),Z2293,Z2293⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7726 u64 64) u128 128),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z940,Z4597,Z940,Z940⟩,⟨Z1790,Z5735,Z1790,Z1790⟩,⟨Z2660,Z6999,Z2660,Z2660⟩,⟨Z3570,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3639,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1002 68),Z4673,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),Z5810,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2684,Z7058,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z174 68),Z3835,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1173,(R Z4846 u78 78),Z1173,Z1173⟩,⟨Z2022,Z6214,Z2022,Z2022⟩,⟨(R u53 Z2817 53),(R (R Z7286 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4047 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1335,Z5293,Z1335,Z1335⟩,⟨Z2189,(R Z6642 u111 111),Z2189,Z2189⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u79 Z743 79),Z4402,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u96 Z1581 96),Z5554,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2463,(R (R Z6847 u64 64) u128 128),Z2463,Z2463⟩,⟨Z3386,(R Z7766 u111 111),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4699,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 Z1900 117),Z5859,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2709,(R (R Z7117 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨Z237,Z3877,Z237,Z237⟩,⟨(R u96 Z1213 96),(R Z4884 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2044,(R (R Z6338 u80 80) u111 111),Z2044,Z2044⟩,⟨Z2857,(R (R Z7391 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4232,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u27 Z1365 27),Z5333,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2225,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2225,Z2225⟩,⟨Z3087,(R (R Z7622 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z811,Z4493,Z811,Z811⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5581,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6883 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3458,Z7801,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3756,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1116 86),(R Z4775 u78 78),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z1950 u46 46),Z5994,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2732 53),Z7156,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3959,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5197,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2066,Z6422,Z2066,Z2066⟩,⟨(R Z2911 u128 128),(R Z7447 u80 80),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4271,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1438 96),Z5370,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2267,Z6734,Z2267,Z2267⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),Z7676,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨Z888,Z4537,Z888,Z888⟩,⟨Z1744,Z5698,Z1744,Z1744⟩,⟨Z2610,Z6957,Z2610,Z2610⟩,⟨Z3524,(R (R (R Z7831 u64 64) u111 111) u128 128),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3793,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1134,(R Z4798 u78 78),Z1134,Z1134⟩,⟨Z1976,Z6114,Z1976,Z1976⟩,⟨(R u62 (R u53 Z2755 53) 62),Z7221,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4008 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1312 u58 58),Z5249,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6526,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z2943 121),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u109 (R u79 Z641 79) 109),Z4374,(R u109 (R u79 Z641 79) 109),(R u109 (R u79 Z641 79) 109)⟩,⟨(R Z1499 u125 125),Z5523,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z6787 u80 80),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3335,Z7734,Z3335,Z3335⟩⟩,⟨⟨Z966,Z4604,Z966,Z966⟩,⟨Z1802,Z5742,Z1802,Z1802⟩,⟨Z2665,(R (R Z7008 u64 64) u128 128),Z2665,Z2665⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),Z4681,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),Z5838,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2693,(R Z7072 u80 80),Z2693,Z2693⟩⟩,⟨⟨(R u1 Z182 1),Z3841,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1178,(R Z4853 u78 78),Z1178,Z1178⟩,⟨(R Z2027 u111 111),Z6250,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2821 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4198,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1339,Z5298,Z1339,Z1339⟩,⟨Z2202,Z6654,Z2202,Z2202⟩,⟨(R u121 Z3028 121),(R (R Z7577 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u111 111),Z4406,(R (R (R u79 Z754 79) u80 80) u111 111),(R (R (R u79 Z754 79) u80 80) u111 111)⟩,⟨(R u96 Z1588 96),Z5566,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6859 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3417,(R Z7773 u111 111),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨(R u117 Z1065 117),Z4710,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1909 117),Z5867,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2715,Z7131,Z2715,Z2715⟩⟩,⟨⟨(R Z251 u22 22),Z3881,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1218,(R Z4889 u78 78),Z1218,Z1218⟩,⟨Z2050,Z6350,Z2050,Z2050⟩,⟨(R Z2881 u64 64),(R (R Z7397 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z526 79),Z4240,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u27 Z1397 27),Z5337,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2237 u111 111),(R (R Z6710 u64 64) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3094,(R (R Z7632 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z828 1),Z4504,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1663 1),Z5657,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6900 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3472,(R (R Z7811 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3760,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1120 86),(R Z4780 u78 78),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1959,(R Z6014 u46 46),Z1959,Z1959⟩,⟨(R u117 Z2738 117),(R Z7164 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z334,(R Z3985 u78 78),Z334,Z334⟩,⟨(R u121 Z1271 121),Z5204,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2071,Z6442,Z2071,Z2071⟩,⟨(R u57 Z2926 57),(R Z7451 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4290,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1450,Z5386,Z1450,Z1450⟩,⟨Z2276,(R Z6744 u46 46),Z2276,Z2276⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7686 u64 64) u111 111) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u86 Z901 86),Z4543,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R Z1762 u106 106),Z5704,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2634,(R (R Z6970 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3546,(R (R Z7837 u46 46) u111 111),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3800,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1146,(R Z4819 u78 78),Z1146,Z1146⟩,⟨Z1986,Z6142,Z1986,Z1986⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7242,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4024 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1316,Z5259,Z1316,Z1316⟩,⟨(R u121 Z2123 121),Z6546,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2976 121),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z654,Z4378,Z654,Z654⟩,⟨(R u62 Z1510 62),Z5528,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z6798,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨Z3352,(R Z7744 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z970,Z4609,Z970,Z970⟩,⟨Z1813,Z5749,Z1813,Z1813⟩,⟨Z2669,(R (R Z7015 u64 64) u128 128),Z2669,Z2669⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),Z4690,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1857 68),Z5846,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2699,(R (R (R Z7081 u64 64) u80 80) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z207 65),Z3860,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1182,(R Z4858 u78 78),Z1182,Z1182⟩,⟨Z2031,Z6274,Z2031,Z2031⟩,⟨(R u117 Z2835 117),(R (R Z7331 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u42 Z453 42),Z4210,(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R u27 Z1347 27),Z5303,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2212,(R (R Z6669 u64 64) u128 128),Z2212,Z2212⟩,⟨Z3052,(R (R Z7587 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z771,Z4410,Z771,Z771⟩,⟨(R u79 Z1599 79),Z5571,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R (R Z2502 u80 80) u111 111),(R (R Z6868 u64 64) u128 128),(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,⟨Z3424,(R Z7788 u111 111),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3725,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1104 86),Z4720,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5958,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2721 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3885,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z4894 u78 78),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2057,Z6378,Z2057,Z2057⟩,⟨Z2895,(R Z7424 u80 80),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z548 4),Z4250,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1409,Z5357,Z1409,Z1409⟩,⟨(R Z2241 u111 111),Z6724,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3101 u128 128),(R (R Z7651 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4517,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),Z5674,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2582 u58 58),(R Z6913 u46 46),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3491,(R (R (R Z7816 u64 64) u111 111) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3778,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u86 Z1125 86),(R Z4787 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1965,Z6062,Z1965,Z1965⟩,⟨(R u117 Z2744 117),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3993 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1288,Z5224,Z1288,Z1288⟩,⟨Z2077,(R Z6478 u46 46),Z2077,Z2077⟩,⟨(R u121 Z2930 121),(R Z7461 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z595 u80 80),Z4298,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R Z1472 u61 61),Z5402,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2289 u106 106),(R (R Z6763 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z7711 u64 64) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z917,Z4552,Z917,Z917⟩,⟨Z1782,Z5721,Z1782,Z1782⟩,⟨Z2646,Z6986,Z2646,Z2646⟩,⟨Z3563,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3809,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1158,(R Z4823 u78 78),Z1158,Z1158⟩,⟨Z2000,(R Z6158 u111 111),Z2000,Z2000⟩,⟨(R u117 Z2785 117),Z7259,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4032 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1325,Z5267,Z1325,Z1325⟩,⟨(R u42 Z2138 42),Z6578,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z3000 57),Z7506,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z660,Z4387,Z660,Z660⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5535,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2407,Z6823,Z2407,Z2407⟩,⟨Z3359,Z7754,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z980 4),Z4617,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1817,Z5798,Z1817,Z1817⟩,⟨Z2674,(R (R Z7030 u64 64) u128 128),Z2674,Z2674⟩,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z989 4),Z4663,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),Z5806,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2680,Z7042,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z171 68),Z3829,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1165,(R Z4843 u78 78),Z1165,Z1165⟩,⟨Z2010,Z6194,Z2010,Z2010⟩,⟨(R u53 Z2808 53),(R Z7279 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4040 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1330,Z5282,Z1330,Z1330⟩,⟨(R (R u42 Z2160 42) u58 58),Z6630,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u57 Z3011 57),Z7550,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4398,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u27 Z1566 27),Z5541,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2454,Z6839,Z2454,Z2454⟩,⟨Z3382,(R (R Z7762 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1044 u22 22),Z4696,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u68 Z1864 68),Z5854,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2705,(R (R Z7106 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z218 65),Z3874,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z4873 u78 78),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2038,(R Z6310 u80 80),Z2038,Z2038⟩,⟨(R u117 Z2846 117),(R Z7380 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4220,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u27 Z1358 27),Z5328,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2219,(R (R Z6685 u64 64) u128 128),Z2219,Z2219⟩,⟨(R Z3076 u58 58),(R Z7614 u46 46),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4469,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u96 (R Z1653 u80 80) 96),Z5577,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6879 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3441,(R (R Z7796 u64 64) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3750,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1113 86),(R Z4768 u78 78),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z1946 u46 46),Z5978,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2728 53),(R Z7149 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3950,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z4902 u78 78),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2062,Z6406,Z2062,Z2062⟩,⟨Z2908,(R (R Z7440 u46 46) u80 80),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z560 4),Z4266,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1433 96),Z5364,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u42 Z2246 42),Z6731,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R Z7666 u64 64) u128 128),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z879,Z4533,Z879,Z879⟩,⟨(R u42 Z1723 42),Z5690,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2607,(R Z6941 u80 80),Z2607,Z2607⟩,⟨Z3505,(R (R Z7826 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3787,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1130,(R Z4794 u78 78),Z1130,Z1130⟩,⟨Z1972,Z6106,Z1972,Z1972⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7198 u46 46) u80 80),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4002 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1305,Z5231,Z1305,Z1305⟩,⟨Z2082,Z6506,Z2082,Z2082⟩,⟨(R u121 Z2937 121),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u109 (R u79 Z638 79) 109),Z4311,(R u109 (R u79 Z638 79) 109),(R u109 (R u79 Z638 79) 109)⟩,⟨(R Z1496 u125 125),Z5414,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2294 u106 106),(R Z6781 u80 80),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3317,(R (R Z7727 u46 46) u111 111),Z3317,Z3317⟩⟩,⟨⟨Z944,Z4599,Z944,Z944⟩,⟨Z1796,Z5737,Z1796,Z1796⟩,⟨Z2661,(R (R Z7000 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3574,(R (R (R Z7852 u64 64) u111 111) u128 128),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),Z4674,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),Z5811,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2689,(R Z7064 u46 46),Z2689,Z2689⟩⟩,⟨⟨(R u1 Z176 1),Z3837,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1174,(R Z4848 u78 78),Z1174,Z1174⟩,⟨(R Z2024 u111 111),(R Z6222 u111 111),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2818 53),(R (R Z7287 u46 46) u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4048 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1336,Z5294,Z1336,Z1336⟩,⟨Z2194,Z6646,Z2194,Z2194⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7566 u64 64) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u79 Z745 79),Z4403,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5555,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2472,(R Z6852 u46 46),Z2472,Z2472⟩,⟨Z3390,(R (R (R Z7767 u64 64) u111 111) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4705,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u117 Z1903 117),Z5861,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2710,Z7123,Z2710,Z2710⟩⟩,⟨⟨Z243,Z3878,Z243,Z243⟩,⟨Z1215,(R Z4885 u78 78),Z1215,Z1215⟩,⟨Z2045,(R Z6342 u80 80),Z2045,Z2045⟩,⟨Z2859,(R (R Z7392 u46 46) u111 111),Z2859,Z2859⟩⟩,⟨⟨Z493,Z4233,Z493,Z493⟩,⟨(R u27 Z1367 27),Z5334,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2230,(R Z6702 u111 111),Z2230,Z2230⟩,⟨Z3088,(R (R Z7626 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u1 Z814 1),Z4498,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5583,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6896,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3469,(R (R Z7802 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3757,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1117 86),(R Z4777 u78 78),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1952,Z6002,Z1952,Z1952⟩,⟨(R u53 Z2735 53),(R (R Z7157 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3970,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5199,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2067,Z6425,Z2067,Z2067⟩,⟨(R u57 Z2920 57),(R Z7448 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4277,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1439 96),Z5372,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2273,Z6738,Z2273,Z2273⟩,⟨(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R (R Z7677 u64 64) u128 128),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u86 Z895 86),Z4538,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1750,Z5699,Z1750,Z1750⟩,⟨Z2611,(R (R Z6958 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3538,(R (R Z7832 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3794,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1135,(R Z4814 u78 78),Z1135,Z1135⟩,⟨Z1977,Z6118,Z1977,Z1977⟩,⟨(R u53 Z2756 53),Z7225,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4013 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1313 u58 58),Z5252,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R Z6530 u64 64) u128 128),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2944 121),(R (R (R Z7483 u46 46) u80 80) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u109 Z644 109),Z4375,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1500,Z5525,Z1500,Z1500⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R Z6789 u46 46) u80 80),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3337,Z7735,Z3337,Z3337⟩⟩,⟨⟨(R Z967 u91 91),Z4605,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1803,Z5743,Z1803,Z1803⟩,⟨Z2666,Z7009,Z2666,Z2666⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3671,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),Z4682,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1851 68),Z5842,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2694,(R Z7073 u80 80),Z2694,Z2694⟩⟩,⟨⟨(R u1 Z186 1),Z3854,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1179,(R Z4854 u78 78),Z1179,Z1179⟩,⟨(R Z2028 u111 111),Z6254,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2822 53),(R Z7297 u80 80),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z436,Z4199,Z436,Z436⟩,⟨Z1340,Z5299,Z1340,Z1340⟩,⟨Z2207,(R Z6657 u46 46),Z2207,Z2207⟩,⟨(R u121 Z3036 121),Z7580,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u111 111),Z4407,(R (R (R u79 Z755 79) u80 80) u111 111),(R (R (R u79 Z755 79) u80 80) u111 111)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5567,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6862 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3418,(R Z7779 u111 111),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3719,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),Z4712,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5870,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2716,(R Z7133 u46 46),Z2716,Z2716⟩⟩,⟨⟨(R Z254 u22 22),Z3882,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z4890 u78 78),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2052,Z6354,Z2052,Z2052⟩,⟨Z2882,(R (R (R Z7410 u64 64) u80 80) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u79 Z532 79),Z4241,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u27 Z1398 27),Z5339,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2238 u111 111),(R Z6716 u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3098,Z7641,Z3098,Z3098⟩⟩,⟨⟨(R u65 Z840 65),Z4509,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1680,Z5660,Z1680,Z1680⟩,⟨Z2560,(R Z6902 u80 80),Z2560,Z2560⟩,⟨Z3475,(R (R Z7812 u46 46) u111 111),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3762,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u86 Z1122 86),(R Z4781 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1961,(R Z6018 u111 111),Z1961,Z1961⟩,⟨(R u117 Z2740 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3986 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),Z5205,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2072,(R (R Z6446 u64 64) u128 128),Z2072,Z2072⟩,⟨(R u57 Z2927 57),(R (R (R Z7452 u64 64) u80 80) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4291,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1469 u61 61),Z5387,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2278,(R Z6745 u111 111),Z2278,Z2278⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7687 u64 64) u128 128),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u86 Z903 86),Z4544,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1763 u106 106),Z5706,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2635,Z6976,Z2635,Z2635⟩,⟨Z3547,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3801,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1151,(R Z4820 u78 78),Z1151,Z1151⟩,⟨Z1990,Z6146,Z1990,Z1990⟩,⟨(R u117 Z2780 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4025 u78 78),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1317,Z5261,Z1317,Z1317⟩,⟨(R u121 Z2125 121),Z6562,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2981 121),Z7490,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z655,Z4379,Z655,Z655⟩,⟨(R u62 Z1519 62),Z5529,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u109 Z2376 109),(R Z6802 u46 46),(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3353,(R (R Z7747 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z973 4),Z4610,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1814,Z5751,Z1814,Z1814⟩,⟨Z2671,(R (R Z7021 u64 64) u128 128),Z2671,Z2671⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,Z4691,Z1018,Z1018⟩,⟨(R u68 Z1859 68),Z5847,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2700,Z7087,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z208 65),Z3861,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1189,(R Z4869 u78 78),Z1189,Z1189⟩,⟨Z2032,Z6286,Z2032,Z2032⟩,⟨(R u117 Z2836 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u42 Z459 42),Z4212,(R u42 Z459 42),(R u42 Z459 42)⟩,⟨(R u27 Z1349 27),Z5306,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2213,(R (R Z6670 u64 64) u128 128),Z2213,Z2213⟩,⟨Z3072,(R (R Z7596 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z773,Z4412,Z773,Z773⟩,⟨(R u96 Z1633 96),Z5572,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R Z6873 u64 64) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3425,(R (R Z7790 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3726,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1105 86),Z4725,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1924,Z5962,Z1924,Z1924⟩,⟨(R u53 Z2722 53),Z7137,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z281,Z3886,Z281,Z281⟩,⟨(R u86 Z1224 86),(R Z4895 u78 78),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2058,Z6381,Z2058,Z2058⟩,⟨Z2901,(R Z7428 u80 80),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z551 4),Z4252,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1410,Z5358,Z1410,Z1410⟩,⟨Z2242,Z6726,Z2242,Z2242⟩,⟨Z3102,(R (R Z7659 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z854 65),Z4520,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z5675,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u58 58),(R Z6914 u111 111),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3493,(R (R Z7817 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3780,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u86 Z1126 86),(R Z4788 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1966,Z6077,Z1966,Z1966⟩,⟨(R u117 Z2745 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3994 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1296,Z5226,Z1296,Z1296⟩,⟨Z2078,Z6486,Z2078,Z2078⟩,⟨(R u121 Z2932 121),(R Z7466 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z599,Z4302,Z599,Z599⟩,⟨(R Z1473 u61 61),Z5403,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2290 u106 106),(R Z6764 u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7715 u111 111),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u27 Z926 27),Z4593,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1787,Z5722,Z1787,Z1787⟩,⟨Z2649,Z6990,Z2649,Z2649⟩,⟨Z3564,(R (R (R Z7847 u64 64) u111 111) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3823,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1160,(R Z4825 u78 78),Z1160,Z1160⟩,⟨Z2003,Z6162,Z2003,Z2003⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7271 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4034 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1326,Z5278,Z1326,Z1326⟩,⟨(R u42 Z2140 42),Z6581,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z3001 57),Z7510,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z663,Z4388,Z663,Z663⟩,⟨(R u86 Z1531 86),Z5536,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2409,(R Z6825 u46 46),Z2409,Z2409⟩,⟨Z3372,(R Z7756 u111 111),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z982 4),Z4618,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,Z5799,Z1818,Z1818⟩,⟨Z2675,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2675,Z2675⟩,Z3601⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39123 ok39123)
