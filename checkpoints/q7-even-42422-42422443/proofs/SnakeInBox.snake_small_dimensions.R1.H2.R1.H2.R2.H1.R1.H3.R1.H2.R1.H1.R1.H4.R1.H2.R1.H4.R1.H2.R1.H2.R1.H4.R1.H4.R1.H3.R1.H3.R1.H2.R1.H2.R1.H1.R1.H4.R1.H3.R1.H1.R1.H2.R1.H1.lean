import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s37980 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227943) (lf 8117360113933724549152) (lf 90117)) (node (lf 12282306727) (lf 981886979388424197) (lf 12282306727) (lf 12282306727)) (node (lf 7047159881) (lf 7896044233139708969014) (lf 7047159881) (lf 7047159881)) (node (lf 135805189808295) (lf 103365904982064) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1384581) (lf 3359067) (lf 1153018272770555942) (lf 1384581)) (node (lf 3288703017) (lf 1035951068658057312) (lf 3288703017) (lf 3288703017)) (node (lf 6107586579) (lf 8265123242996786741326) (lf 6107586579) (lf 6107586579)) (node (lf 17114718439) (lf 138003608305758) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 1089543) (lf 891817192441036862) (lf 14161191059)) (node (lf 34638307581975) (lf 138550679928886) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509769) (lf 9298240000213807661152) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023639) (lf 1153040261392826382) (lf 2023639) (lf 2023639))) (node (node (lf 10805797005) (lf 100064618266668) (lf 10805797005) (lf 10805797005)) (node (lf 8523341879) (lf 1144013269854748716) (lf 8523341879) (lf 8523341879)) (node (lf 122610245099727) (lf 124807187447830) (lf 122610245099727) (lf 122610245099727)) (node (lf 141304359002353) (lf 8191093041535610290198) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1138823) (lf 3227961) (lf 140750106132512) (lf 1138823)) (node (lf 3825606697) (lf 1035941173053407310) (lf 3825606697) (lf 3825606697)) (node (lf 14698504331) (lf 9298140897932261146678) (lf 14698504331) (lf 14698504331)) (node (lf 893027) (lf 1130525564609478712) (lf 893027) (lf 893027))) (node (node (lf 5033385995) (lf 3375461) (lf 1153022671488221232) (lf 5033385995)) (node (lf 3959840803) (lf 1135032458745249799) (lf 3959840803) (lf 3959840803)) (node (lf 64327135043605) (lf 1135024762163740756) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753663525040) (lf 7010483400919983849484) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 810731505810817156) (lf 12214255621) (lf 140752388063326) (lf 810731505810817156)) (node (lf 7010591510958326464662) (lf 125358150811726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350219) (lf 1022398488668962828) (lf 122610379350219) (lf 122610379350219)) (node (lf 140753999134904) (lf 846764700808249364) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 14832279693) (lf 126450682658823) (lf 14832279693) (lf 14832279693)) (node (lf 1597507) (lf 138546787287084) (lf 1597507) (lf 1597507)) (node (lf 6510338081) (lf 1130525562596212762) (lf 6510338081) (lf 6510338081)) (node (lf 3383707) (lf 855787293360242710) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155205) (lf 3547567) (lf 999887085186564128) (lf 1155205)) (node (lf 1400995) (lf 138547525812308) (lf 1400995) (lf 1400995)) (node (lf 5302181903) (lf 1008908577555513402) (lf 5302181903) (lf 5302181903)) (node (lf 1958115) (lf 138003608993886) (lf 1958115) (lf 1958115))) (node (node (lf 1171471) (lf 3457387) (lf 1153029268558086192) (lf 1171471)) (node (lf 11363716797751741530132) (lf 12482723884) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 103367511432038389123694614) (lf 1144046255204073556) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007219) (lf 140746884448268) (lf 2007219) (lf 2007219))) (node (node (lf 5972893719) (lf 14362386518) (lf 140750776762438) (lf 5972893719)) (node (lf 12416639145) (lf 126458199326806) (lf 12416639145) (lf 12416639145)) (node (lf 68725718605909) (lf 1022407284896333838) (lf 68725718605909) (lf 68725718605909)) (node (lf 1711436586065756268) (lf 1153018271562596372) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1335331) (lf 1026919677798285317) (lf 1335331) (lf 1335331)) (node (lf 11953940565910847266820) (lf 1135033558256893996) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1153045214564942040) (lf 1022435873407041568) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260687) (lf 140747555536918) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598023) (lf 3244369) (lf 855787294299766820) (lf 598023)) (node (lf 16040583345) (lf 1144031962157006934) (lf 16040583345) (lf 16040583345)) (node (lf 7583948873) (lf 9298167921729048674362) (lf 7583948873) (lf 7583948873)) (node (lf 16175177957) (lf 1022435875957178438) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288604689) (lf 3219847) (lf 990895284463304760) (lf 3288604689)) (node (lf 9002857885867424759972) (lf 119858847760436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 8855446081551400173658) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852433461) (lf 6494001589552452780046) (lf 7852433461) (lf 7852433461))) (node (node (lf 14564139161) (lf 15436144742) (lf 14564139161) (lf 14564139161)) (node (lf 103916399648923) (lf 131956697071716) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701915) (lf 1022413882368851988) (lf 69825498701915) (lf 69825498701915)) (node (lf 14093884496544902529086) (lf 1153030366190682132) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99517145063587) (lf 1008906381015384118) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023044291) (lf 8412679166894570913844) (lf 127008023044291) (lf 127008023044291)) (node (lf 64328208785445) (lf 1022424878559035428) (lf 64328208785445) (lf 64328208785445)) (node (lf 3244315) (lf 1153043560733065242) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548871) (lf 3375405) (lf 846777895753285664) (lf 548871)) (node (lf 15503515811) (lf 1080966174076698682) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 9297996782744185028662) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 1022424879364341808) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1646737) (lf 3490139) (lf 855787294433984550) (lf 1646737)) (node (lf 7583703057) (lf 1135030260326170720) (lf 7583703057) (lf 7583703057)) (node (lf 14698569923) (lf 8412724217184495861838) (lf 14698569923) (lf 14698569923)) (node (lf 2089199) (lf 1152999579327774732) (lf 2089199) (lf 2089199))) (node (node (lf 12013756563) (lf 9060384773) (lf 140750240579646) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 117660227125306) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272265) (lf 9298194966416557129828) (lf 15101272265) (lf 15101272265)) (node (lf 17114783927) (lf 1153043559927758862) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684845205) (lf 113258757996588) (lf 12684845205) (lf 12684845205)) (node (lf 140200551866551) (lf 927843783054671916) (lf 140200551866551) (lf 140200551866551)) (node (lf 9371954918371161194702) (lf 1022439171270885398) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17249050865) (lf 8191102048734865047574) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1204363) (lf 3359035) (lf 855771897110446112) (lf 1204363)) (node (lf 11879653543) (lf 1144027563506122757) (lf 11879653543) (lf 11879653543)) (node (lf 15906611397) (lf 9371972910223507357750) (lf 15906611397) (lf 15906611397)) (node (lf 909411) (lf 124807321976894) (lf 909411) (lf 909411))) (node (node (lf 10403045515) (lf 3506533) (lf 972880885416919088) (lf 10403045515)) (node (lf 12148170915) (lf 1135033558256893957) (lf 12148170915) (lf 12148170915)) (node (lf 102762974708232082422267924) (lf 1080983764853276756) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958515) (lf 846773496364531724) (lf 958515) (lf 958515))) (node (node (lf 84023517546404981246148614) (lf 12482723845) (lf 1153030369009254462) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 139651802185806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 1022408384273760268) (lf 121510733373595) (lf 121510733373595)) (node (lf 140753864687800) (lf 1153009475469443092) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 990879889287708812) (lf 138547391594540) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 14161584323) (lf 1008926169741606956) (lf 14161584323) (lf 14161584323)) (node (lf 6510288929) (lf 1022413883174158368) (lf 6510288929) (lf 6510288929)) (node (lf 3260681) (lf 999902481436360726) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3260741) (lf 6789194542823244169252) (lf 1105927)) (node (lf 12550758539) (lf 139647037456468) (lf 12550758539) (lf 12550758539)) (node (lf 113813078204559) (lf 1144016568389894202) (lf 113813078204559) (lf 113813078204559)) (node (lf 1859787) (lf 17181728956) (lf 1859787) (lf 1859787))) (node (node (lf 9731956875) (lf 3441009) (lf 891809490222497840) (lf 9731956875)) (node (lf 101716973740197) (lf 14630469676) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 9298140915524447191126) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 6124994650483552600078) (lf 2023603) (lf 2023603))) (node (node (lf 3825475609) (lf 14630821978) (lf 1153043564893814872) (lf 3825475609)) (node (lf 833265998702641304) (lf 123159932829786) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101305051) (lf 1022435872199081998) (lf 15101305051) (lf 15101305051)) (node (lf 141304224653501) (lf 1153022669609173012) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11476967587) (lf 1080962874132037637) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1144052852273938476) (lf 1630279) (lf 1630279)) (node (lf 1153045214564909216) (lf 1022439171941974048) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227925) (lf 6789194537325686030362) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335889) (lf 3424597) (lf 1153029267752779812) (lf 335889)) (node (lf 12819193999) (lf 1035947769988956250) (lf 12819193999) (lf 12819193999)) (node (lf 7584096329) (lf 9371981919621785370682) (lf 7584096329) (lf 7584096329)) (node (lf 1941733) (lf 124807858159686) (lf 1941733) (lf 1941733))) (node (node (lf 10805715087) (lf 3441021) (lf 8117423177522647384120) (lf 10805715087)) (node (lf 9002857885867424645268) (lf 131953475846196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 9371972930014716657754) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549861) (lf 846773496498749454) (lf 16980549861) (lf 16980549861))) (node (node (lf 1270046982567772170) (lf 16107233392) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224227824150620029082) (lf 138553901154406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909938767) (lf 1022425976996937748) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304358953183) (lf 999880488116797460) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 810740302977712260) (lf 1035927978913873974) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486466154191170060422) (lf 9298140896832749518900) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076771388835266596) (lf 124805576458276) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244321) (lf 7010501426313609642016) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286739) (lf 3522861) (lf 8191183119025716002848) (lf 286739)) (node (lf 1384489) (lf 113258758045774) (lf 1384489) (lf 1384489)) (node (lf 1695947) (lf 963870381587464246) (lf 1695947) (lf 1695947)) (node (lf 62129454243881) (lf 124806381764656) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7379454317793767374980) (lf 3162463) (lf 8191246172719034187814) (lf 7379454317793767374980)) (node (lf 1466419) (lf 1144037459715145824) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 9371954909019137376334) (lf 48933972369429) (lf 48933972369429)) (node (lf 13577312605488510992432) (lf 7231790286609372577804) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 46732801122323) (lf 360453) (lf 972886383780364358) (lf 46732801122323)) (node (lf 105015777091735) (lf 126456320278586) (lf 105015777091735) (lf 105015777091735)) (node (lf 52233044189211) (lf 9372081021903331885156) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249001689) (lf 7969669061156398088212) (lf 17249001689) (lf 17249001689))) (node (node (lf 14832607387) (lf 117656804573228) (lf 14832607387) (lf 14832607387)) (node (lf 4228325425) (lf 113255335444524) (lf 4228325425) (lf 4228325425)) (node (lf 1144037465621446862) (lf 1130491477735243802) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3162371) (lf 7305703369191469744150) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3506491) (lf 1153030366995988512) (lf 1597587)) (node (lf 12416589993) (lf 117653516222469) (lf 12416589993) (lf 12416589993)) (node (lf 129757137682628) (lf 9372026953419035902006) (lf 129757137682628) (lf 129757137682628)) (node (lf 811051) (lf 124807858847814) (lf 811051) (lf 811051))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 140750106263600) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 1144046255204073477) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 1080987063388209236) (lf 52232775721031) (lf 52232775721031)) (node (lf 811091) (lf 846777894411108364) (lf 811091) (lf 811091))) (node (node (lf 963853893275631750) (lf 13825064965) (lf 1153042463637340222) (lf 963853893275631750)) (node (lf 31339772813353) (lf 15301640276) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675210) (lf 124807187365900) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007675) (lf 8117306064141126238228) (lf 1007675) (lf 1007675))) (node (node (lf 990895282853150860) (lf 139647037456428) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 8338874188302428700867) (lf 1035951066443415596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212065) (lf 124807187529760) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195149) (lf 8191237156723686408214) (lf 3195149) (lf 3195149)))) (node (node (node (lf 581639) (lf 3211591) (lf 8117360116132747804708) (lf 581639)) (node (lf 11068532859376786292748) (lf 1008923973201428566) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 131405532684431) (lf 9371909862027747311674) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224444023323630321834) (lf 1130512370872401982) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1187857) (lf 3391859) (lf 1153040263674527792) (lf 1187857)) (node (lf 99517816152213) (lf 16107044908) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 9298167937122211463254) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 8191029986742780477454) (lf 1859763) (lf 1859763))) (node (node (lf 10805780631) (lf 15033171975) (lf 140752387375198) (lf 10805780631)) (node (lf 11585104751532957909018) (lf 138553095848026) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16980353243) (lf 124804100063246) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131228) (lf 990895282047385620) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8338730055520019054755) (lf 1144013269854748679) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 8412553066105004310580) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811075) (lf 140752723378208) (lf 811075) (lf 811075)) (node (lf 3162391) (lf 8191147086930162090010) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598057) (lf 3424599) (lf 990882084955062308) (lf 598057)) (node (lf 16040583311) (lf 1135026961791287386) (lf 16040583311) (lf 16040583311)) (node (lf 12396716473472877395984) (lf 963883575726997582) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 7584211023) (lf 1022439175700070488) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879587985) (lf 3359103) (lf 8191246182614638837816) (lf 11879587985)) (node (lf 31339772796951) (lf 113261912113206) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287348821) (lf 9372026973210245202010) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800679) (lf 1153022669206519822) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627475) (lf 16912539772) (lf 12550627475) (lf 12550627475)) (node (lf 12685107381) (lf 139654889193596) (lf 12685107381) (lf 12685107381)) (node (lf 12913153249393756520526) (lf 140752723279892) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 141304358756543) (lf 6493974572352735019030) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1026919682362613892) (lf 1135007170581987382) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 598087) (lf 9371954894725486215220) (lf 598087) (lf 598087)) (node (lf 9003074083391570215076) (lf 124807187578918) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424547) (lf 7231871362397781671968) (lf 3424547) (lf 3424547))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 972880884343177248) (lf 1138821)) (node (lf 7046766631) (lf 981897977390645326) (lf 7046766631) (lf 7046766631)) (node (lf 13893198019) (lf 8486466144289054965814) (lf 13893198019) (lf 13893198019)) (node (lf 13282128667113555558440) (lf 140754334122032) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2885787659) (lf 3375457) (lf 7969822198936891752496) (lf 2885787659)) (node (lf 3557187603) (lf 1080989262411497477) (lf 3557187603) (lf 3557187603)) (node (lf 64327403610181) (lf 9372026966613175435342) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153054011731837104) (lf 8191029985643268849676) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 83418980840614172431630340) (lf 12080021509) (lf 999917877149286488) (lf 83418980840614172431630340)) (node (lf 105015642841239) (lf 13825114190) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357895706) (lf 9372081028500401651824) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17248985273) (lf 693635713455046676) (lf 17248985273) (lf 17248985273))) (node (node (lf 12684894349) (lf 123154362794028) (lf 12684894349) (lf 12684894349)) (node (lf 175926021652528) (lf 123151745450028) (lf 175926021652528) (lf 175926021652528)) (node (lf 6510338141) (lf 124807187480602) (lf 6510338141) (lf 6510338141)) (node (lf 3260675) (lf 846777895082197014) (lf 3260675) (lf 3260675)))) (node (node (node (lf 106501) (lf 3375425) (lf 1153040262600785952) (lf 106501)) (node (lf 3959791659) (lf 125351037140997) (lf 3959791659) (lf 3959791659)) (node (lf 1062970471896088716) (lf 9298086856935755857978) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1941731) (lf 124809335242844) (lf 1941731) (lf 1941731))) (node (node (lf 1206988890263601156) (lf 3309929) (lf 855780693203468336) (lf 1206988890263601156)) (node (lf 1482805) (lf 1144052852273938439) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 1144039658134208596) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023669) (lf 1153025967607234572) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 688133) (lf 8191345269503022563398) (lf 1253401)) (node (lf 3825639449) (lf 17046683732) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956382669815962) (lf 124803965845516) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056379) (lf 846773496901402644) (lf 2056379) (lf 2056379))) (node (node (lf 1297089471455625232) (lf 927840488345157684) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 11953868501719538221060) (lf 1035953265466703916) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 141302345474265) (lf 1022424878290599968) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326221) (lf 8191345243114743496726) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1630343) (lf 3342663) (lf 7231952429390097743908) (lf 1630343)) (node (lf 11879669903) (lf 1080981567373705302) (lf 11879669903) (lf 11879669903)) (node (lf 1071970524325265550) (lf 9298140900131284402234) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584194605) (lf 1022425980218163268) (lf 7584194605) (lf 7584194605))) (node (node (lf 139279) (lf 3539315) (lf 1153043562209460272) (lf 139279)) (node (lf 134702591025317) (lf 102266661453876) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 9298239994716249522262) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566549) (lf 6493974567954688507918) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393365) (lf 15301927012) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559987) (lf 131956428636256) (lf 105016045559987) (lf 105016045559987)) (node (lf 2072797) (lf 1022405086275698708) (lf 2072797) (lf 2072797)) (node (lf 9335178535360133824700) (lf 7969849205141493235732) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 55528357437477) (lf 100064618512438) (lf 55528357437477) (lf 55528357437477)) (node (lf 118210990497987) (lf 963869282075836468) (lf 118210990497987) (lf 118210990497987)) (node (lf 1859779) (lf 1022418281489170468) (lf 1859779) (lf 1859779)) (node (lf 3293463) (lf 1153025968546758682) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1384583) (lf 3211609) (lf 846773498109362214) (lf 1384583)) (node (lf 1071961176731369614) (lf 1144034161180262490) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 6107603027) (lf 1144027563506171982) (lf 6107603027) (lf 6107603027)) (node (lf 16175194343) (lf 1130525567025397852) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812127763) (lf 3473791) (lf 1153042463234687032) (lf 1812127763)) (node (lf 31339772698647) (lf 123157516910646) (lf 31339772698647) (lf 31339772698647)) (node (lf 103971162662587912732344344) (lf 9371972933313251541088) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986798647) (lf 1153029266276384782) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698373275) (lf 17046757502) (lf 14698373275) (lf 14698373275)) (node (lf 138551150198964) (lf 981883680853491756) (lf 138551150198964) (lf 138551150198964)) (node (lf 140202833862875) (lf 1022408384944848918) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445881521099734106302) (lf 7969714098252183502870) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88859811120682653817520134) (lf 927843786745823290) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286981) (lf 9371981916323250487348) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798918) (lf 1022435873809694758) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260709) (lf 7010555469509138186272) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 548869) (lf 3260711) (lf 8191147090228696973344) (lf 548869)) (node (lf 15503532199) (lf 981886982274367546) (lf 15503532199) (lf 15503532199)) (node (lf 13490512069) (lf 8043618185729653817398) (lf 13490512069) (lf 13490512069)) (node (lf 1108016365720846534) (lf 124807187660848) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1646725) (lf 3391835) (lf 846777896155938854) (lf 1646725)) (node (lf 3288702993) (lf 1080987063388209157) (lf 3288702993) (lf 3288702993)) (node (lf 14698602707) (lf 8412697195586731589710) (lf 14698602707) (lf 14698602707)) (node (lf 16040911055) (lf 140754334498910) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 9060057093) (lf 972881985733853246) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 139650191573046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272279) (lf 9372026976508780085344) (lf 15101272279) (lf 15101272279)) (node (lf 2023607) (lf 8191345238716696985614) (lf 2023607) (lf 2023607))) (node (node (lf 12684894363) (lf 102258474057733) (lf 12684894363) (lf 12684894363)) (node (lf 69823216705591) (lf 837769590141796396) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612375) (lf 1022425977131155478) (lf 140202699612375) (lf 140202699612375)) (node (lf 17249067249) (lf 1153011674626949142) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1204359) (lf 3277113) (lf 7969849211738563002400) (lf 1204359)) (node (lf 7046832169) (lf 1080977169327194190) (lf 7046832169) (lf 7046832169)) (node (lf 14832722117) (lf 9371927874227233570870) (lf 14832722117) (lf 14832722117)) (node (lf 1007725) (lf 124806918635576) (lf 1007725) (lf 1007725))) (node (node (lf 9597722763) (lf 3391845) (lf 855787295105073200) (lf 9597722763)) (node (lf 3959840787) (lf 1144039658604183652) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726248130400632900) (lf 1144031961552699476) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974965) (lf 1153009474932572172) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 12214902838) (lf 17181409384) (lf 1237015)) (node (lf 9076653869361651925158) (lf 126457662455886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350171) (lf 1022405085738827788) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153056760913395896) (lf 7969714097152671875092) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14832607381) (lf 131948911886341) (lf 14832607381) (lf 14832607381)) (node (lf 4765294659) (lf 139646433132588) (lf 4765294659) (lf 4765294659)) (node (lf 6510321753) (lf 124804905369626) (lf 6510321753) (lf 6510321753)) (node (lf 3178761) (lf 891816090379272214) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1220741) (lf 3178821) (lf 1153043561135718432) (lf 1220741)) (node (lf 1532075) (lf 139646433132549) (lf 1532075) (lf 1532075)) (node (lf 6375989263) (lf 1026922976333430842) (lf 6375989263) (lf 6375989263)) (node (lf 2056431) (lf 12617318499) (lf 2056431) (lf 2056431))) (node (node (lf 1215980696489771014) (lf 3285391) (lf 7969885249331675054128) (lf 1215980696489771014)) (node (lf 11363716796102272647188) (lf 13825065004) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610110882003) (lf 1144052852273938516) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056439) (lf 6493920524759159963662) (lf 2056439) (lf 2056439))) (node (node (lf 2214797333) (lf 14362001415) (lf 8191345279398627213400) (lf 2214797333)) (node (lf 12416639129) (lf 131955757547606) (lf 12416639129) (lf 12416639129)) (node (lf 68725987057749) (lf 1022413881966198798) (lf 68725987057749) (lf 68725987057749)) (node (lf 1711436586065756252) (lf 846777894947979284) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 2617548835) (lf 1026919677798285319) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 1144040757645852716) (lf 15369543875) (lf 15369543875)) (node (lf 1013431976714764448) (lf 1130522264463933472) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326223) (lf 6493974574551758274586) (lf 3326223) (lf 3326223)))) (node (node (node (lf 204805) (lf 3260753) (lf 103365099716644) (lf 204805)) (node (lf 16040468623) (lf 1008926172224684122) (lf 16040468623) (lf 16040468623)) (node (lf 7584096335) (lf 9371954898024021098554) (lf 7584096335) (lf 7584096335)) (node (lf 16980517101) (lf 1022438074980466758) (lf 16980517101) (lf 16980517101))) (node (node (lf 270353) (lf 3375485) (lf 103366441893944) (lf 270353)) (node (lf 9002857885867424759956) (lf 123157382692916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 9298167939321234718810) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072821) (lf 8191102044336818536462) (lf 2072821) (lf 2072821))) (node (node (lf 1269787) (lf 16107044869) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 138553766936676) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690001999) (lf 103364025933844) (lf 53332690001999) (lf 53332690001999)) (node (lf 14093884496544902398014) (lf 8191345242015231868948) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 125905424130211) (lf 1008906381149601846) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023109831) (lf 8265123228703135580212) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076773038304280644) (lf 1022425978070679588) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277083) (lf 140747823972378) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155659) (lf 3440941) (lf 7231952427191074488352) (lf 155659)) (node (lf 127005875298467) (lf 1135009369605242938) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107553867) (lf 9371783759039157452854) (lf 6107553867) (lf 6107553867)) (node (lf 62129454243941) (lf 1022425978875985968) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1384601) (lf 3539291) (lf 103365233934374) (lf 1384601)) (node (lf 16174686377) (lf 1135030260460388448) (lf 16174686377) (lf 16174686377)) (node (lf 14698569875) (lf 8486511193479468286030) (lf 14698569875) (lf 14698569875)) (node (lf 1958095) (lf 5903624713299868942348) (lf 1958095) (lf 1958095))) (node (node (lf 14161240211) (lf 117656804573189) (lf 972885284268736580) (lf 14161240211)) (node (lf 105015777091763) (lf 119859250413626) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101272217) (lf 9371981942711529554020) (lf 15101272217) (lf 15101272217)) (node (lf 16577781975) (lf 140747018665998) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832328853) (lf 5637505029) (lf 14832328853) (lf 14832328853)) (node (lf 17114325179) (lf 981886979388424236) (lf 17114325179) (lf 17114325179)) (node (lf 1008928926708973774) (lf 1130525562327777302) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 17249050849) (lf 6789194535126662774806) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335435) (lf 3391803) (lf 1153025968949411872) (lf 1335435)) (node (lf 12416524455) (lf 1144027563976278094) (lf 12416524455) (lf 12416524455)) (node (lf 14832672909) (lf 9298194941127789690934) (lf 14832672909) (lf 14832672909)) (node (lf 909387) (lf 107764756799556) (lf 909387) (lf 909387))) (node (node (lf 13624270987) (lf 3408231) (lf 990895283926433840) (lf 13624270987)) (node (lf 12148170899) (lf 1135033558861054054) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 1144034160575987796) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974947) (lf 7010555458514021908492) (lf 974947) (lf 974947))) (node (node (lf 118209782161559) (lf 12483338298) (lf 8117540274411494113342) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 14362001492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 1022413881831981068) (lf 122610245066907) (lf 122610245066907)) (node (lf 1024123) (lf 6493992585651732906004) (lf 1024123) (lf 1024123))) (node (node (lf 990895282853200020) (lf 138547525812268) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 13624729795) (lf 1035947767908483116) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517664) (lf 1022418281220735008) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293449) (lf 140750106050582) (lf 3293449) (lf 3293449)))) (node (node (node (lf 122887) (lf 3293509) (lf 846773497975144484) (lf 122887)) (node (lf 26941055082509) (lf 981902372551442437) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609439694991) (lf 8265105217603160948794) (lf 122609439694991) (lf 122609439694991)) (node (lf 1859755) (lf 17181409403) (lf 1859755) (lf 1859755))) (node (node (lf 13892722831) (lf 3457393) (lf 1153030368069730352) (lf 13892722831)) (node (lf 101716973740181) (lf 15033172012) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653084887) (lf 9371927891819419615318) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056419) (lf 6493929531958414721038) (lf 2056419) (lf 2056419))) (node (node (lf 5972959257) (lf 14630838362) (lf 999920070535397468) (lf 5972959257)) (node (lf 1531963) (lf 125358956118106) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 1022438071222370318) (lf 15101305051) (lf 15101305051)) (node (lf 141304224522429) (lf 855787293226024980) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12013838499) (lf 1080962875541815348) (lf 12013838499) (lf 12013838499)) (node (lf 47834057990211) (lf 9371765743541136310324) (lf 47834057990211) (lf 47834057990211)) (node (lf 1153045214430691488) (lf 1130525562998865952) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3277077) (lf 846773497304055834) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598033) (lf 3473749) (lf 1153030367264423972) (lf 598033)) (node (lf 12819161231) (lf 1035947770123173978) (lf 12819161231) (lf 12819161231)) (node (lf 7584096273) (lf 9298239979323086733370) (lf 7584096273) (lf 7584096273)) (node (lf 2072813) (lf 140752723689542) (lf 2072813) (lf 2072813))) (node (node (lf 11879456911) (lf 3473789) (lf 8191210153817619808312) (lf 11879456911)) (node (lf 1499191) (lf 138550545711156) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 8855473103149164445786) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549813) (lf 7305703364793423233038) (lf 16980549813) (lf 16980549813))) (node (node (lf 1270064574753816586) (lf 16912449541) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224227824150619963546) (lf 139653412798566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451415) (lf 1022435872601735188) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358953151) (lf 1153043560330412052) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1026913085091496068) (lf 1080963975053443126) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466157489772093574) (lf 9371927873127721943092) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1099008066820260036) (lf 140752723410980) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3277089) (lf 7231862355198526914592) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548883) (lf 3375413) (lf 828750299346173984) (lf 548883)) (node (lf 2751782949) (lf 963883578881130574) (lf 2751782949) (lf 2751782949)) (node (lf 1663171) (lf 1080963973643927606) (lf 1663171) (lf 1663171)) (node (lf 62129454227529) (lf 140749300326448) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1138699) (lf 3277151) (lf 1153030367398641702) (lf 1138699)) (node (lf 3691421747) (lf 1035953265466703877) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 9371972923417646891086) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419363505) (lf 666609717644263436) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 46732801155093) (lf 1089580) (lf 999907981544636486) (lf 46732801155093)) (node (lf 135802505339063) (lf 131953878499386) (lf 135802505339063) (lf 135802505339063)) (node (lf 51133398212635) (lf 9298240003512342544486) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249001657) (lf 8191029990041315360788) (lf 17249001657) (lf 17249001657))) (node (node (lf 10805747853) (lf 119855693643820) (lf 10805747853) (lf 10805747853)) (node (lf 4228325409) (lf 981897974504865836) (lf 4228325409) (lf 4228325409)) (node (lf 1144036915530088654) (lf 1022407285701640218) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3187075) (lf 8117360108436166410262) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597603) (lf 3522875) (lf 8117540257918819696672) (lf 1597603)) (node (lf 828759099802173604) (lf 117656804573268) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 120959836651660) (lf 9372080996614564446262) (lf 120959836651660) (lf 120959836651660)) (node (lf 614443) (lf 118759873077336) (lf 614443) (lf 614443))) (node (node (lf 1155085) (lf 3211625) (lf 7969849220534656024624) (lf 1155085)) (node (lf 12550824099) (lf 1144046255673950320) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 1135030259721961556) (lf 52232775720983) (lf 52232775720983)) (node (lf 811059) (lf 855787292689154060) (lf 811059) (lf 811059))) (node (node (lf 7896026202252887867526) (lf 13825515598) (lf 1153043563148984382) (lf 7896026202252887867526)) (node (lf 3825655849) (lf 15435874388) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956933029675162) (lf 1022425976460066828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072827) (lf 1153011674492731412) (lf 2072827) (lf 2072827))) (node (node (lf 1318945) (lf 819754097153851444) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1080987063388209196) (lf 1613893) (lf 1613893)) (node (lf 141302345490649) (lf 138001327063072) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244301) (lf 8191246163922941165590) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1171591) (lf 3227975) (lf 792723701350400036) (lf 1171591)) (node (lf 11068532857727317475340) (lf 1008923973335646294) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 131406606491791) (lf 8265123232001670463546) (lf 131406606491791) (lf 131406606491791)) (node (lf 1941613) (lf 1130522266477199422) (lf 1941613) (lf 1941613))) (node (node (lf 1140973581) (lf 3424627) (lf 8191345257408394657840) (lf 1140973581)) (node (lf 103916265447589) (lf 16912449580) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 9371954913417183887446) (lf 135804250415255) (lf 135804250415255)) (node (lf 1728691) (lf 1153003977508569102) (lf 1728691) (lf 1728691))) (node (node (lf 12416393367) (lf 15033491552) (lf 12416393367) (lf 12416393367)) (node (lf 11585104751532957843482) (lf 139652607492186) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16980386013) (lf 140752723230734) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131196) (lf 103364025974804) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1351717) (lf 927841587722567734) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 8855274923874838855732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811043) (lf 140754333990944) (lf 811043) (lf 811043)) (node (lf 3211543) (lf 1153018271965249562) (lf 3211543) (lf 3211543)))) (node (node (node (lf 79791760605869320014184452) (lf 3473751) (lf 1153042461892509732) (lf 79791760605869320014184452)) (node (lf 855780697633505422) (lf 1135026961925505114) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1513271053890682896) (lf 981897974504915022) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 8523735143) (lf 1130525566756962392) (lf 8523735143) (lf 8523735143))) (node (node (lf 1204243) (lf 3383707) (lf 8117540271112959230008) (lf 1204243)) (node (lf 34638441930791) (lf 12214501430) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348809) (lf 9372081016405773746266) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800663) (lf 855787292823371790) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698111123) (lf 17046683653) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021045) (lf 837768490630152236) (lf 139100906021045) (lf 139100906021045)) (node (lf 12913288357932669026382) (lf 1022405086409916438) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 140204310257855) (lf 6789122477532624715798) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1368103) (lf 1144014369836744758) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 8855464075059188760628) (lf 5973286983) (lf 5973286983)) (node (lf 1892455) (lf 1130507971215212582) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 1153012774809681952) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 990895282852692000) (lf 1204357)) (node (lf 3288670245) (lf 1008919575154917454) (lf 3288670245) (lf 3288670245)) (node (lf 14698537163) (lf 9298122883533751631926) (lf 14698537163) (lf 14698537163)) (node (lf 13282160193960348811304) (lf 103366441852984) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 5033271307) (lf 3408225) (lf 8117396151526836600880) (lf 5033271307)) (node (lf 3959873587) (lf 1080989263820882020) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 981902372551442516) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507124990128) (lf 6125039685380314759180) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10182981059645284720644) (lf 12080685108) (lf 140751985410136) (lf 10182981059645284720644)) (node (lf 100617327796375) (lf 117661569302606) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584816600607743361050) (lf 16845865059) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16443449529) (lf 1153006176934510612) (lf 16443449529) (lf 16443449529))) (node (node (lf 14832377997) (lf 125351036813317) (lf 14832377997) (lf 14832377997)) (node (lf 175926021652512) (lf 125351037141036) (lf 175926021652512) (lf 175926021652512)) (node (lf 53332690051105) (lf 1022425977399590938) (lf 53332690051105) (lf 53332690051105)) (node (lf 3416479) (lf 8191183113528157863958) (lf 3416479) (lf 3416479)))) (node (node (node (lf 172037) (lf 3408193) (lf 8191345248612301635616) (lf 172037)) (node (lf 3020251147) (lf 125351037140999) (lf 3020251147) (lf 3020251147)) (node (lf 129757137633420) (lf 9371873833230728282170) (lf 129757137633420) (lf 129757137633420)) (node (lf 2056429) (lf 138003474776156) (lf 2056429) (lf 2056429))) (node (node (lf 1206988890464952324) (lf 3342697) (lf 1153025970023153712) (lf 1206988890464952324)) (node (lf 31339638579221) (lf 1144052852877934716) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215151174) (lf 1080990361923141716) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056437) (lf 882782499758440460) (lf 2056437) (lf 2056437))) (node (node (lf 1677910037) (lf 1089620) (lf 1153042464174211142) (lf 1677910037)) (node (lf 11511025036863824265240) (lf 119861129461846) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810525) (lf 140752723214348) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 7010555462912068419604) (lf 2072701) (lf 2072701))) (node (node (lf 15100813465) (lf 98961684070405) (lf 15100813465) (lf 15100813465)) (node (lf 11953940559313576148996) (lf 1080989262411497516) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123709890961569) (lf 1130511269347491872) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162383) (lf 1153042460952985622) (lf 3162383) (lf 3162383)))) (node (node (node (lf 139271) (lf 3457359) (lf 7305739405685070168100) (lf 139271)) (node (lf 12819243175) (lf 1135024762768031830) (lf 12819243175) (lf 12819243175)) (node (lf 1071978770998050958) (lf 9371927876426256826426) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389501029) (lf 1022438074846249028) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731789) (lf 3252619) (lf 140749300367408) (lf 2214731789)) (node (lf 134702591025301) (lf 113261777895476) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653068487) (lf 9372026971011221946454) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566517) (lf 846764700405596174) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877013) (lf 15435874309) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559979) (lf 138553498501216) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826911) (lf 1130491477332590612) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 8117423157731438084116) (lf 2089087) (lf 2089087))) (node (node (lf 55528894341157) (lf 963870384741597238) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393167559) (lf 1035926877187506228) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859747) (lf 103365099675684) (lf 1859747) (lf 1859747)) (node (lf 3326231) (lf 972862188887408666) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646727) (lf 3227993) (lf 7305703377987562766374) (lf 1646727)) (node (lf 1071961176731336846) (lf 1026943867054456839) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 5704933443) (lf 8043744299713359953998) (lf 5704933443) (lf 5704933443)) (node (lf 17114734831) (lf 124809334554716) (lf 17114734831) (lf 17114734831))) (node (node (lf 10134659219) (lf 3506559) (lf 999900279326097464) (lf 10134659219)) (node (lf 65424767508503) (lf 125356540198966) (lf 65424767508503) (lf 65424767508503)) (node (lf 12691760790363645214744) (lf 8855473106447699329120) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7986667575) (lf 8117459183229922230286) (lf 7986667575) (lf 7986667575))) (node (node (lf 120409073868939) (lf 98959536521221) (lf 120409073868939) (lf 120409073868939)) (node (lf 1564735) (lf 1008905279020367916) (lf 1564735) (lf 1564735)) (node (lf 123710025162959) (lf 1022413882503069718) (lf 123710025162959) (lf 123710025162959)) (node (lf 9445881521099733975230) (lf 8191075027137100775446) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10847144912192706764806) (lf 927843786880041018) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7047028805) (lf 9298239976024551850036) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798886) (lf 1130525563401519142) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309861) (lf 7231916398394055458848) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 792721502327144480) (lf 90119)) (node (lf 127005875314855) (lf 1008908580038639674) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564270279) (lf 8264979114614571089974) (lf 14564270279) (lf 14564270279)) (node (lf 1108016365720846502) (lf 103365905178672) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1253521) (lf 3440987) (lf 828753597881057318) (lf 1253521)) (node (lf 7583703085) (lf 1080987063388209159) (lf 7583703085) (lf 7583703085)) (node (lf 14430134467) (lf 9298140911126400680014) (lf 14430134467) (lf 14430134467)) (node (lf 1958119) (lf 17181728872) (lf 1958119) (lf 1958119))) (node (node (lf 12013723795) (lf 98965106622469) (lf 990896384243367998) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 113262180548666) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384969) (lf 9372081019704308629600) (lf 14564384969) (lf 14564384969)) (node (lf 17114783975) (lf 1153042460416114702) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832378011) (lf 102263507337260) (lf 14832378011) (lf 14832378011)) (node (lf 1432213954964701238) (lf 1008906378532012076) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 140202699612367) (lf 1022435872735952918) (lf 140202699612367) (lf 140202699612367)) (node (lf 17249067233) (lf 846767999477399574) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1335431) (lf 3309881) (lf 8117423164328507850784) (lf 1335431)) (node (lf 7046897705) (lf 1135020364721520718) (lf 7046897705) (lf 7046897705)) (node (lf 13624713357) (lf 8486511180285328752694) (lf 13624713357) (lf 13624713357)) (node (lf 893003) (lf 140752723574840) (lf 893003) (lf 893003))) (node (node (lf 10403029131) (lf 3424613) (lf 882808892869345328) (lf 10403029131)) (node (lf 12282405043) (lf 1144039658738401380) (lf 12282405043) (lf 12282405043)) (node (lf 102762089264516544363790356) (lf 1008926169741606996) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 958563) (lf 6494001588452941152268) (lf 958563) (lf 958563))) (node (node (lf 10256632912558071889926) (lf 12214255623) (lf 7969876249829001691198) (lf 10256632912558071889926)) (node (lf 9076653869361651925142) (lf 131955220676686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 1130491476795719692) (lf 121510733439179) (lf 121510733439179)) (node (lf 135256306548920) (lf 8191075026037589147668) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 14832607373) (lf 131950321729580) (lf 14832607373) (lf 14832607373)) (node (lf 13356277955) (lf 1080981565829988396) (lf 13356277955) (lf 13356277955)) (node (lf 53332555800609) (lf 1022407286104293408) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211529) (lf 972880883672088598) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1351813) (lf 3195205) (lf 140748226625568) (lf 1351813)) (node (lf 1400971) (lf 139646903238740) (lf 1400971) (lf 1400971)) (node (lf 52232104501263) (lf 1080966172667183162) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958091) (lf 15235252328) (lf 1958091) (lf 1958091))) (node (node (lf 9961593089371192508422) (lf 3375473) (lf 8117459201921619902512) (lf 9961593089371192508422)) (node (lf 11363716797751741415444) (lf 688172) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 119311441748167) (lf 8265123247394833252438) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023651) (lf 8191020979543525720078) (lf 2023651) (lf 2023651))) (node (node (lf 3825410069) (lf 14362402902) (lf 990910672257384536) (lf 3825410069)) (node (lf 12416622761) (lf 138552827412566) (lf 12416622761) (lf 12416622761)) (node (lf 1567305453124927572) (lf 103363623280654) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 1711436586065690716) (lf 7010591491709087449108) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 87650737709102135901454371) (lf 1026919680147488820) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15369576645) (lf 1135039055815114796) (lf 15369576645) (lf 15369576645)) (node (lf 9445746397716005191840) (lf 1022438072430329888) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178773) (lf 720660609754202138) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335877) (lf 3342673) (lf 140750106165284) (lf 335877)) (node (lf 12819194023) (lf 1008926172358901850) (lf 12819194023) (lf 12819194023)) (node (lf 6510206993) (lf 8855464078357723643962) (lf 6510206993) (lf 6510206993)) (node (lf 1974509) (lf 1022439174492110918) (lf 1974509) (lf 1974509))) (node (node (lf 401425) (lf 3391869) (lf 140750106329144) (lf 401425)) (node (lf 9002839869819446395028) (lf 125356405981236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 9371954915616207143002) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007269) (lf 1153012773601722382) (lf 2007269) (lf 2007269))) (node (node (lf 50031738707987) (lf 16107217008) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911211163) (lf 139653278580836) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 124807187431444) (lf 69825498701911) (lf 69825498701911)) (node (lf 14093884496544365527102) (lf 990873288862040084) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125906229436579) (lf 1026920779524898870) (lf 125906229436579) (lf 125906229436579)) (node (lf 7896134315035445444742) (lf 8486484157588052852788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076773038304280612) (lf 1022435873675477028) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178785) (lf 6493992592248802672672) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286731) (lf 3457325) (lf 7969822190140798730272) (lf 286731)) (node (lf 15503646887) (lf 1144016568389681157) (lf 15503646887) (lf 15503646887)) (node (lf 6107521091) (lf 8486430115492035936310) (lf 6107521091) (lf 6107521091)) (node (lf 57731273498665) (lf 1022435874480783408) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1646745) (lf 3195229) (lf 140750106181670) (lf 1646745)) (node (lf 16174686353) (lf 1144037459110920197) (lf 16174686353) (lf 16174686353)) (node (lf 981902380672499858) (lf 8855446074954330406990) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1974385) (lf 6051198665889813790732) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 119855827861509) (lf 990899682778251332) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 123157785346106) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008925627905540248) (lf 9298240002412830916708) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577781943) (lf 5903633724897170210836) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684845197) (lf 9060384812) (lf 12684845197) (lf 12684845197)) (node (lf 17114325175) (lf 1008908577555300396) (lf 17114325175) (lf 17114325175)) (node (lf 1144037465621479638) (lf 124804636934166) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 17248952545) (lf 846773497035620374) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597579) (lf 3440955) (lf 882793494874718240) (lf 1597579)) (node (lf 11879653541) (lf 1144027563506122759) (lf 11879653541) (lf 11879653541)) (node (lf 15906414733) (lf 9371981917422762115126) (lf 15906414733) (lf 15906414733)) (node (lf 909355) (lf 124807724630084) (lf 909355) (lf 909355))) (node (node (lf 11476885643) (lf 3424615) (lf 999902483181191216) (lf 11476885643)) (node (lf 12550856883) (lf 1135033558995271782) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400518164) (lf 1026943867054456916) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974931) (lf 7231916387398939181068) (lf 974931) (lf 974931))) (node (node (lf 118209782145171) (lf 12482723847) (lf 8191345265104976052286) (lf 118209782145171)) (node (lf 1515577) (lf 14630469716) (lf 1515577) (lf 1515577)) (node (lf 122610245001371) (lf 1022418279878557708) (lf 122610245001371) (lf 122610245001371)) (node (lf 1040507) (lf 6789140490831622602772) (lf 1040507) (lf 1040507))) (node (node (lf 990895282853200012) (lf 139646903238700) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 14161600707) (lf 1135026961187029036) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212121) (lf 1130504672277626912) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326217) (lf 8191210135125922136086) (lf 3326217) (lf 3326217)))) (node (node (node (lf 188423) (lf 3342661) (lf 7231916400593078714404) (lf 188423)) (node (lf 11068262641749675245580) (lf 981902375437156438) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 131406606491847) (lf 8855401027962940342330) (lf 131406606491847) (lf 131406606491847)) (node (lf 2056395) (lf 17181925564) (lf 2056395) (lf 2056395))) (node (node (lf 13892706443) (lf 3482023) (lf 8117540266714912718896) (lf 13892706443)) (node (lf 103915996995749) (lf 15301640236) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110881943) (lf 8486511197877514797142) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056403) (lf 846759202847375374) (lf 2056403) (lf 2056403))) (node (node (lf 5973155865) (lf 15033171973) (lf 1153043565162250332) (lf 5973155865)) (node (lf 32439015923739) (lf 126458467762266) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353243) (lf 1022439170734014478) (lf 16980353243) (lf 16980353243)) (node (lf 139104664395965) (lf 882808890990297108) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12013854883) (lf 1135006071070359604) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 837768492375031860) (lf 56630687948871) (lf 56630687948871)) (node (lf 827491) (lf 124805308022816) (lf 827491) (lf 827491)) (node (lf 3293461) (lf 7010555466210603302938) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335897) (lf 3490133) (lf 8117540260117842952228) (lf 335897)) (node (lf 16040583335) (lf 1080983766262743130) (lf 16040583335) (lf 16040583335)) (node (lf 1513262256589701136) (lf 9372026955618059157562) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 7584211047) (lf 990910671921840216) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715085) (lf 3506557) (lf 855785091249979448) (lf 10805715085)) (node (lf 34638441930803) (lf 139650057355316) (lf 34638441930803) (lf 34638441930803)) (node (lf 9076798001593970114710) (lf 9298194960918998990938) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547829) (lf 8191147080333092323342) (lf 16443547829) (lf 16443547829))) (node (node (lf 1270064576834265106) (lf 16912523388) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9224218816401005428890) (lf 138554572243056) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451407) (lf 1130525562193559572) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304358887647) (lf 140747421319188) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8412526037914533249156) (lf 1080963973643681799) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 8855446060660679245876) (lf 1646665) (lf 1646665)) (node (lf 1099008066820260004) (lf 1022413883576811558) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326241) (lf 8191093047033168429088) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548899) (lf 3424565) (lf 1153022670414479392) (lf 548899)) (node (lf 3288670247) (lf 963883579015348302) (lf 3288670247) (lf 3288670247)) (node (lf 1794251) (lf 1135007169977679926) (lf 1794251) (lf 1794251)) (node (lf 62129454227497) (lf 140752723509296) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1006739467) (lf 3318163) (lf 1153042462026727462) (lf 1006739467)) (node (lf 3959857203) (lf 1035953267547095140) (lf 3959857203) (lf 3959857203)) (node (lf 51133264076869) (lf 9298194954321929224270) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303419347121) (lf 5903633720499123699724) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10182836929063844724740) (lf 360455) (lf 140750777450566) (lf 10182836929063844724740)) (node (lf 101717107859607) (lf 138550948364346) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961290) (lf 9372026979807314968678) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577667257) (lf 1153003977911222292) (lf 16577667257) (lf 16577667257))) (node (node (lf 12684894357) (lf 119855827861548) (lf 12684894357) (lf 12684894357)) (node (lf 4228259873) (lf 1144027563506122796) (lf 4228259873) (lf 4228259873)) (node (lf 1843297) (lf 1022413882771505178) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 8191147084731138834454) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3277119) (lf 8191327234213792120864) (lf 7158066364012550996100)) (node (lf 1400875) (lf 119855827861588) (lf 1400875) (lf 1400875)) (node (lf 129755929673868) (lf 8265069188806141919290) (lf 129755929673868) (lf 129755929673868)) (node (lf 109412288176133264657432618) (lf 124809066807384) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9887652990688889487364) (lf 3228009) (lf 8117423173124600873008) (lf 9887652990688889487364)) (node (lf 12550824083) (lf 1144046255204073479) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 1144037459110920276) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 140750105968652) (lf 679987) (lf 679987))) (node (node (lf 963870386017198214) (lf 13825064967) (lf 891820485338775620) (lf 963870386017198214)) (node (lf 3825655833) (lf 16107044948) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956933029609626) (lf 1022435872064864268) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2089211) (lf 1153012774004375572) (lf 2089211) (lf 2089211))) (node (node (lf 6509830169) (lf 819754097288069172) (lf 6509830169) (lf 6509830169)) (node (lf 55531042021443) (lf 1135030259721961516) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025179297) (lf 1022421579755667488) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260685) (lf 1153030366324899862) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1237127) (lf 3260743) (lf 1153018272636338212) (lf 1237127)) (node (lf 11068532859376786243596) (lf 1026938371710943318) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1071978770998051014) (lf 8412697184591615311930) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584194661) (lf 124807321288766) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731791) (lf 3473779) (lf 1153042462697816112) (lf 2214731791)) (node (lf 103916265447573) (lf 17046683692) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976631495) (lf 9371972927815693402198) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 6493947546356924235790) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563877015) (lf 15301910628) (lf 14563877015) (lf 14563877015)) (node (lf 11585104749883086422042) (lf 125359358771296) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843421) (lf 140754333843470) (lf 1843421) (lf 1843421)) (node (lf 9445872513900345000124) (lf 140750106034196) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 29140078338083) (lf 927841587856785462) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821735768226848774) (lf 9371783757939645825076) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876195) (lf 1022408385884373028) (lf 1876195) (lf 1876195)) (node (lf 3227927) (lf 855787293628678170) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1187975) (lf 3490135) (lf 1153043561404153892) (lf 1187975)) (node (lf 1071961176731369638) (lf 1144034160575987717) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728595) (lf 1080977167783460942) (lf 1728595) (lf 1728595)) (node (lf 7449927759) (lf 124809066119256) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 3408255) (lf 8191345261806441168952) (lf 1543675923)) (node (lf 34638441930775) (lf 117659958689846) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348761) (lf 8855464099248444571744) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523800631) (lf 140750105985038) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550627467) (lf 17046741118) (lf 12550627467) (lf 12550627467)) (node (lf 16980091067) (lf 927840484519739436) (lf 16980091067) (lf 16980091067)) (node (lf 123710025195735) (lf 1130491477466808342) (lf 123710025195735) (lf 123710025195735)) (node (lf 140203773386943) (lf 7231844335302459260950) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10846928731713944436742) (lf 1144014369366392839) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7047028807) (lf 9298185932829023305780) (lf 7047028807) (lf 7047028807)) (node (lf 65427989127207) (lf 1022424878693253158) (lf 65427989127207) (lf 65427989127207)) (node (lf 3195173) (lf 6789194540624220913696) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 999902482107449376) (lf 1335429)) (node (lf 3825541157) (lf 1008919575289135182) (lf 3825541157) (lf 3825541157)) (node (lf 13893197963) (lf 9371909859828724056118) (lf 13893197963) (lf 13893197963)) (node (lf 13282160193960214593576) (lf 124807187726392) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1812062219) (lf 3490145) (lf 8191183127821809025072) (lf 1812062219)) (node (lf 3691405347) (lf 1135032458745249797) (lf 3691405347) (lf 3691405347)) (node (lf 64327403610133) (lf 1008923970718318676) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153054011731837104) (lf 6493974566855176880140) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12147925139) (lf 12080021511) (lf 999920076172542044) (lf 12147925139)) (node (lf 105015642742935) (lf 119860592590926) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825607806998102042) (lf 15235252347) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17248755897) (lf 6493974571253223391252) (lf 17248755897) (lf 17248755897))) (node (node (lf 14832607393) (lf 125353251864620) (lf 14832607393) (lf 14832607393)) (node (lf 175926021586976) (lf 126450682986540) (lf 175926021586976) (lf 175926021586976)) (node (lf 6510338137) (lf 1022435873004388378) (lf 6510338137) (lf 6510338137)) (node (lf 3514795) (lf 828744801788035094) (lf 3514795) (lf 3514795)))) (node (node (node (lf 303109) (lf 3473729) (lf 990879885931806752) (lf 303109)) (node (lf 3959775267) (lf 131948912214021) (lf 3959775267) (lf 3959775267)) (node (lf 1695823) (lf 963872580610719802) (lf 1695823) (lf 1695823)) (node (lf 1941707) (lf 122058407960670) (lf 1941707) (lf 1941707))) (node (node (lf 1155211) (lf 3359083) (lf 8191237171017337569328) (lf 1155211)) (node (lf 31339638464533) (lf 12080021548) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 1135033558256894036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007267) (lf 1153042460281896972) (lf 2007267) (lf 2007267))) (node (node (lf 2214797335) (lf 688135) (lf 999907975907491910) (lf 2214797335)) (node (lf 101717107974297) (lf 123159664394326) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332555817045) (lf 1022398488803180558) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366109) (lf 8117360107336654782484) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15100813457) (lf 963869282075574277) (lf 15100813457) (lf 15100813457)) (node (lf 97926681115941660810297348) (lf 1135032458745249836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345474209) (lf 1022425977802244128) (lf 141302345474209) (lf 141302345474209)) (node (lf 3211535) (lf 999881587628425238) (lf 3211535) (lf 3211535)))) (node (node (node (lf 204807) (lf 3178833) (lf 8117396144929766834212) (lf 204807)) (node (lf 11879637135) (lf 1144031961552699397) (lf 11879637135) (lf 11879637135)) (node (lf 1071978770998018190) (lf 8412724206189379584058) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7315693613) (lf 124807723941956) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 3449251) (lf 855787295641944120) (lf 3288473613)) (node (lf 103915996881045) (lf 12080283700) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976533143) (lf 8412724223781565628506) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564565) (lf 1153009475066789902) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416458905) (lf 15436128358) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559963) (lf 139653010145376) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034775) (lf 1022407285298987028) (lf 53332690034775) (lf 53332690034775)) (node (lf 69826975096895) (lf 1153025968144105492) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 88253503491431971867082756) (lf 981884783251111990) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118211393151171) (lf 1080962874132299828) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876069) (lf 124807187562532) (lf 1876069) (lf 1876069)) (node (lf 3162395) (lf 990876587396923418) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1187973) (lf 3277145) (lf 8117360117232259432486) (lf 1187973)) (node (lf 1071961176328683662) (lf 1026943869403299936) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5704933395) (lf 8265105228598277226574) (lf 5704933395) (lf 5704933395)) (node (lf 16175194319) (lf 140754334482524) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 3539327) (lf 1153043562746331192) (lf 10403094675)) (node (lf 34638307680279) (lf 126456051843126) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691792317210438467608) (lf 9298194964217533874272) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089207) (lf 1153030365788028942) (lf 2089207) (lf 2089207))) (node (node (lf 981886983751221386) (lf 98964972404780) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228341815) (lf 1080962874132037676) (lf 4228341815) (lf 4228341815)) (node (lf 140202833862871) (lf 1022418280549646358) (lf 140202833862871) (lf 140202833862871)) (node (lf 9408965512754617893054) (lf 720658410730946582) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 100616656707747) (lf 102260219002885) (lf 100616656707747) (lf 100616656707747)) (node (lf 729161) (lf 9372026952319524274228) (lf 729161) (lf 729161)) (node (lf 108203214782563297027211302) (lf 124805710676006) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162407) (lf 7305703374689027883040) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 1153018272367902752) (lf 155655)) (node (lf 12282290339) (lf 1026922978548154426) (lf 12282290339) (lf 12282290339)) (node (lf 14564270277) (lf 8855274924974350483510) (lf 14564270277) (lf 14564270277)) (node (lf 1108012517094375590) (lf 138001327194160) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1384593) (lf 3473755) (lf 1153022670817132582) (lf 1384593)) (node (lf 7583703081) (lf 1080987064931844192) (lf 7583703081) (lf 7583703081)) (node (lf 14430134419) (lf 9371927887421373104206) (lf 14430134419) (lf 14430134419)) (node (lf 17114718415) (lf 5903597691702104670220) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161207443) (lf 100064618266629) (lf 104466221957182) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 12482936890) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384921) (lf 8855473108646722584676) (lf 14564384921) (lf 14564384921)) (node (lf 17114783959) (lf 999877189581914126) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403094669) (lf 113258623778860) (lf 10403094669) (lf 10403094669)) (node (lf 12819325111) (lf 1144014369366392876) (lf 12819325111) (lf 12819325111)) (node (lf 140202699579599) (lf 1022438071759241238) (lf 140202699579599) (lf 140202699579599)) (node (lf 141304358904033) (lf 7305658333195195957270) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1597575) (lf 3326265) (lf 8191210140623480274976) (lf 1597575)) (node (lf 11342766245) (lf 1135020364855738446) (lf 11342766245) (lf 11342766245)) (node (lf 14832722061) (lf 9371954895824997842998) (lf 14832722061) (lf 14832722061)) (node (lf 892971) (lf 104466221916222) (lf 892971) (lf 892971))) (node (node (lf 11476770955) (lf 3457381) (lf 891816092124102704) (lf 11476770955)) (node (lf 12550840499) (lf 1080990363332509798) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726248130400632852) (lf 1035947767908483156) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958547) (lf 6789194529629104635916) (lf 958547) (lf 958547))) (node (node (lf 10256777027746147745798) (lf 12214919222) (lf 8117450202418946539582) (lf 10256777027746147745798)) (node (lf 9076626847213796245654) (lf 138552290541646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733439131) (lf 1022407284762116108) (lf 121510733439131) (lf 121510733439131)) (node (lf 140753998905528) (lf 720657311219318804) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 846764701211852940) (lf 131948911886343) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 13624713411) (lf 1144031961552699436) (lf 13624713411) (lf 13624713411)) (node (lf 6510321697) (lf 1022408385615937568) (lf 6510321697) (lf 6510321697)) (node (lf 3227913) (lf 990895282181603350) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1613957) (lf 3227973) (lf 6789149506826970382372) (lf 1613957)) (node (lf 12550758563) (lf 139646433132551) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644899552838074382) (lf 1135009369000935482) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958059) (lf 17181409379) (lf 1958059) (lf 1958059))) (node (node (lf 1216014781417381894) (lf 3408241) (lf 8191246178216592326704) (lf 1216014781417381894)) (node (lf 103916265447603) (lf 14362001452) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441748119) (lf 8855419057754612645974) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023635) (lf 1153002877996924942) (lf 2023635) (lf 2023635))) (node (node (lf 5972893717) (lf 14630469637) (lf 1153042465382170712) (lf 5972893717)) (node (lf 12416622745) (lf 139652339056726) (lf 12416622745) (lf 12416622745)) (node (lf 1567320846489067610) (lf 1022425976594284558) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 14020088513050675347548) (lf 7969822183543728963604) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11208532131) (lf 1035926879268028468) (lf 11208532131) (lf 11208532131)) (node (lf 1026930679425286276) (lf 1144046255204073516) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153045214564941984) (lf 1130524463487221792) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195157) (lf 1153009475872096282) (lf 3195157) (lf 3195157)))) (node (node (node (lf 204817) (lf 3375445) (lf 1153025969217847332) (lf 204817)) (node (lf 11476983951) (lf 1026940570734198874) (lf 11476983951) (lf 11476983951)) (node (lf 7583948817) (lf 9371972912422530613306) (lf 7583948817) (lf 7583948817)) (node (lf 16980484325) (lf 1130525565549002822) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956877) (lf 3416479) (lf 7969849224932702535736) (lf 9731956877)) (node (lf 9002857884217955877012) (lf 126455917625396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 8486529214475047567450) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007221) (lf 6789194530728616263694) (lf 2007221) (lf 2007221))) (node (node (lf 50031738707979) (lf 16107044871) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150620029098) (lf 131956831289446) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701903) (lf 1130507970007253012) (lf 69825498701903) (lf 69825498701903)) (node (lf 115457101795695841518534718) (lf 1153042460818767892) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125906229469349) (lf 1035927978779656246) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486430125394151096454) (lf 8855419039062914973748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598382910851810972958756) (lf 1022438072698765348) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211553) (lf 846766900636844064) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548875) (lf 3506477) (lf 8117396142730743578656) (lf 548875)) (node (lf 8486322021408760414342) (lf 1144016568389681159) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107521035) (lf 9298086854736732602422) (lf 6107521035) (lf 6107521035)) (node (lf 62129454243913) (lf 1022438073504071728) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1646761) (lf 3342685) (lf 1153025969352065062) (lf 1646761)) (node (lf 131953274978448) (lf 1144037459110920199) (lf 131953274978448) (lf 131953274978448)) (node (lf 48933972369477) (lf 9298167932724164952142) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584161841) (lf 6493920523659648335884) (lf 7584161841) (lf 7584161841))) (node (node (lf 1220629) (lf 139647037456389) (lf 140750643232836) (lf 1220629)) (node (lf 101717107957911) (lf 125356808634426) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 9372026978707803340900) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 6789077440436839301140) (lf 16577650871) (lf 16577650871))) (node (node (lf 14832328845) (lf 117656670355500) (lf 14832328845) (lf 14832328845)) (node (lf 139650796044470) (lf 1144016568389681196) (lf 139650796044470) (lf 139650796044470)) (node (lf 1144037465621479630) (lf 1022405086678351898) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 1157564759124345056) (lf 7010555464011580047382) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1335443) (lf 3473723) (lf 891800694129475616) (lf 1335443)) (node (lf 12416524453) (lf 1144027564110495822) (lf 12416524453) (lf 12416524453)) (node (lf 15906611341) (lf 9298239977124063477814) (lf 15906611341) (lf 15906611341)) (node (lf 811083) (lf 108864268427334) (lf 811083) (lf 811083))) (node (node (lf 13624369291) (lf 3457383) (lf 103365905023024) (lf 13624369291)) (node (lf 12282388643) (lf 1135039056419192944) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 1035951066443415636) (lf 1761367) (lf 1761367)) (node (lf 974899) (lf 1153018271025725452) (lf 974899) (lf 974899))) (node (node (lf 819738705199775878) (lf 12483354682) (lf 990896378606223422) (lf 819738705199775878)) (node (lf 3825655861) (lf 15033172052) (lf 3825655861) (lf 3825655861)) (node (lf 120410684874907) (lf 103363489062924) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007707) (lf 7231862348601457147924) (lf 1007707) (lf 1007707))) (node (node (lf 990895282450497676) (lf 139646432804871) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 14161633475) (lf 1144034160575987756) (lf 14161633475) (lf 14161633475)) (node (lf 141302345490653) (lf 103364831240224) (lf 141302345490653) (lf 141302345490653)) (node (lf 3178765) (lf 1153025968278323222) (lf 3178765) (lf 3178765)))) (node (node (node (lf 319495) (lf 3162439) (lf 7969786163542802956324) (lf 319495)) (node (lf 11068532859376786292772) (lf 981902375571374166) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 122609439662223) (lf 9298122885732774887482) (lf 122609439662223) (lf 122609439662223)) (node (lf 1663147) (lf 1022424880303865918) (lf 1663147) (lf 1663147))) (node (node (lf 927820697673220230) (lf 3359091) (lf 8191327243009885143088) (lf 927820697673220230)) (node (lf 103915996995733) (lf 15435874348) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415303) (lf 8855446079352376918102) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859795) (lf 7305586271203111387150) (lf 1859795) (lf 1859795))) (node (node (lf 10268893333) (lf 15033475168) (lf 140752253157468) (lf 10268893333)) (node (lf 11585104751532957909034) (lf 131956025983066) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810651) (lf 1130525561790906382) (lf 1810651) (lf 1810651)) (node (lf 139104127525053) (lf 972880883537870868) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12013887651) (lf 1144013270325116980) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 8264979113515059462196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843875) (lf 137999447556128) (lf 843875) (lf 843875)) (node (lf 3326229) (lf 8117360110635189665818) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598041) (lf 3408215) (lf 1153040262869221412) (lf 598041)) (node (lf 16040386703) (lf 1080983766396960858) (lf 16040386703) (lf 16040386703)) (node (lf 1513271052682723344) (lf 9372080998813587701818) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 8523751535) (lf 1022438076188426328) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456909) (lf 3539325) (lf 1153025970560024632) (lf 11879456909)) (node (lf 31339772796967) (lf 102266795671606) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 9371981937213971415130) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 1153018271159943182) (lf 2023543) (lf 2023543))) (node (node (lf 1270064576834265098) (lf 16912449543) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 9224227823600260169882) (lf 139654083887216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418639) (lf 124804502716436) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304358887615) (lf 1153006177068728342) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1026919682161262724) (lf 1080963975187660854) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4899528773) (lf 9298167918430513791028) (lf 4899528773) (lf 4899528773)) (node (lf 1099004218327990436) (lf 103365233893414) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359011) (lf 6494001599448057430048) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473717) (lf 855787294031331360) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 981897974504865797) (lf 3825541159) (lf 3825541159)) (node (lf 1663115) (lf 1144014369366638646) (lf 1663115) (lf 1663115)) (node (lf 108807456308923179341512744) (lf 140749300523056) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1812045835) (lf 3342687) (lf 846777896827027504) (lf 1812045835)) (node (lf 3557187619) (lf 1035953265466703879) (lf 3557187619) (lf 3557187619)) (node (lf 51133264076821) (lf 9298239990318203011150) (lf 51133264076821) (lf 51133264076821)) (node (lf 140753663541484) (lf 6493929530858903093260) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10182981044251920580612) (lf 1105964) (lf 990910677894529112) (lf 10182981044251920580612)) (node (lf 135802102669463) (lf 139650460008506) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357961242) (lf 9372081023002843512934) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17248985305) (lf 6493947549655459119124) (lf 17248985305) (lf 17248985305))) (node (node (lf 14832378005) (lf 123154228576300) (lf 14832378005) (lf 14832378005)) (node (lf 3825606689) (lf 119852807913516) (lf 3825606689) (lf 3825606689)) (node (lf 53332690051161) (lf 103364428587034) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227907) (lf 1153018271696814102) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3350935) (lf 972865487422292000) (lf 1089541)) (node (lf 3020251171) (lf 123154362794068) (lf 3020251171) (lf 3020251171)) (node (lf 129757137682572) (lf 8855364999165921312826) (lf 129757137682572) (lf 129757137682572)) (node (lf 1958125) (lf 120958896332892) (lf 1958125) (lf 1958125))) (node (node (lf 1206973497100812292) (lf 3260777) (lf 8191210149419573297200) (lf 1206973497100812292)) (node (lf 6863008549520194945170) (lf 1144046255808168048) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232641372183) (lf 1080989262411497556) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 8117423153333391573004) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 963870385950048390) (lf 13825531982) (lf 8191327255104513048646) (lf 963870385950048390)) (node (lf 3825639465) (lf 16912449620) (lf 3825639465) (lf 3825639465)) (node (lf 9224362949183415074970) (lf 1130525561656688652) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056411) (lf 6789194534027151147028) (lf 2056411) (lf 2056411))) (node (node (lf 6509830161) (lf 927840488210939956) (lf 6509830161) (lf 6509830161)) (node (lf 55531042054213) (lf 1144037459110920236) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490593) (lf 1130507970812559392) (lf 141302345490593) (lf 141302345490593)) (node (lf 3293453) (lf 1153040261929697302) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1368199) (lf 3293511) (lf 846777896021721124) (lf 1368199)) (node (lf 12819243179) (lf 1035945571099918422) (lf 12819243179) (lf 12819243179)) (node (lf 999912930287337614) (lf 8855419042361449857082) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389533805) (lf 138001460822078) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288473615) (lf 3506547) (lf 999895881279586352) (lf 3288473615)) (node (lf 101716973625493) (lf 100067638165556) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631447) (lf 9298194958719975735382) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566565) (lf 1153006176531857422) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780629) (lf 15301640199) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 126458870415456) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980386013) (lf 1022401787740766228) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513899808129212) (lf 7231979442191768993812) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 29140078370853) (lf 100061195714565) (lf 29140078370853) (lf 29140078370853)) (node (lf 113812943986883) (lf 8043708256622689763380) (lf 113812943986883) (lf 113812943986883)) (node (lf 1892579) (lf 1022413883442593828) (lf 1892579) (lf 1892579)) (node (lf 3277079) (lf 140750106083354) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1253511) (lf 3178841) (lf 6789194543922755797030) (lf 1253511)) (node (lf 1071953479747289230) (lf 1144034160575987719) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 5839167571) (lf 1135020364117213262) (lf 5839167571) (lf 5839167571)) (node (lf 8523735119) (lf 140752723837016) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812111379) (lf 3441023) (lf 990893080071340088) (lf 1812111379)) (node (lf 65425170178103) (lf 119858981978166) (lf 65425170178103) (lf 65425170178103)) (node (lf 53332287332425) (lf 9298185957018279116896) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986798679) (lf 8117423154432903200782) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698111115) (lf 17046683655) (lf 14698111115) (lf 14698111115)) (node (lf 16980091061) (lf 98961684070444) (lf 16980091061) (lf 16980091061)) (node (lf 123710025195727) (lf 1022407285433204758) (lf 123710025195727) (lf 123710025195727)) (node (lf 9445881521099734106334) (lf 7305631311597431685142) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10847144904496058220550) (lf 1144014369970962486) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 598085) (lf 9371972909123995729972) (lf 598085) (lf 598085)) (node (lf 57731273252903) (lf 1022425978204897318) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227941) (lf 846773497706709024) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3178809) (lf 103364831281184) (lf 1597573)) (node (lf 7046766629) (lf 1026933973664432206) (lf 7046766629) (lf 7046766629)) (node (lf 14698504387) (lf 8265123229802647207990) (lf 14698504387) (lf 14698504387)) (node (lf 909421) (lf 1022424879901212728) (lf 909421) (lf 909421))) (node (node (lf 2885902347) (lf 3514795) (lf 828759095439196208) (lf 2885902347)) (node (lf 3691405331) (lf 1135032459349426276) (lf 3691405331) (lf 3691405331)) (node (lf 51132995510293) (lf 1080981565829988436) (lf 51132995510293) (lf 51132995510293)) (node (lf 140753663541424) (lf 6789122472035066576908) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 12147957909) (lf 12080701492) (lf 140752253845596) (lf 12147957909)) (node (lf 135801968320663) (lf 123159127523406) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610379350227) (lf 1022395190134030348) (lf 122610379350227) (lf 122610379350227)) (node (lf 140753999134936) (lf 6789122476433113088020) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 12684796045) (lf 126452763508780) (lf 12684796045) (lf 12684796045)) (node (lf 175925618933792) (lf 131948912214060) (lf 175925618933792) (lf 175925618933792)) (node (lf 53332690018337) (lf 1022439171539320858) (lf 53332690018337) (lf 53332690018337)) (node (lf 3547567) (lf 1153022669743390742) (lf 3547567) (lf 3547567)))) (node (node (node (lf 565253) (lf 3522881) (lf 1153042461624074272) (lf 565253)) (node (lf 3959775243) (lf 131950455947348) (lf 3959775243) (lf 3959775243)) (node (lf 6375989319) (lf 981886979388637242) (lf 6375989319) (lf 6375989319)) (node (lf 1941675) (lf 124809469460574) (lf 1941675) (lf 1941675))) (node (node (lf 1187981) (lf 3391851) (lf 882802290967740464) (lf 1187981)) (node (lf 11363716797751741530148) (lf 12214255660) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103367511405016791359471638) (lf 1144040757645852756) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007251) (lf 1153043559793541132) (lf 2007251) (lf 2007251))) (node (node (lf 3825410071) (lf 1106004) (lf 1153043563685855302) (lf 3825410071)) (node (lf 12416639157) (lf 125358687682646) (lf 12416639157) (lf 12416639157)) (node (lf 68725987057755) (lf 1022405085873045518) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020088513050675347548) (lf 8191147083631627206676) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 123156108083344) (lf 981883680853491717) (lf 123156108083344) (lf 123156108083344)) (node (lf 11953940565910645915652) (lf 1144039658134208556) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 141302345441441) (lf 1130512368859136032) (lf 141302345441441) (lf 141302345441441)) (node (lf 3244303) (lf 1153043560464629782) (lf 3244303) (lf 3244303)))) (node (node (node (lf 335879) (lf 3211601) (lf 828752498369429540) (lf 335879)) (node (lf 12819243151) (lf 1144031962022789206) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092016033906830) (lf 8855446063959214129210) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389500973) (lf 140752723673156) (lf 8389500973) (lf 8389500973))) (node (node (lf 139277) (lf 3187075) (lf 972880885953790008) (lf 139277)) (node (lf 6936804533563976614036) (lf 117659824472116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068439) (lf 8486511200076538052698) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852564533) (lf 1153011674090078222) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563942553) (lf 15435874311) (lf 14563942553) (lf 14563942553)) (node (lf 103916399648939) (lf 126459138850916) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690034767) (lf 1022408384810631188) (lf 53332690034767) (lf 53332690034767)) (node (lf 14093884496544902529118) (lf 8191246162823429537812) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88255274414891845003001860) (lf 981884783385329718) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486173379) (lf 1144013269855010868) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731139018789) (lf 1022421580024102948) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195163) (lf 1153042461221421082) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1253509) (lf 3342681) (lf 792724800862027814) (lf 1253509)) (node (lf 1450033) (lf 1035951066443415559) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 9371909873022863589454) (lf 6107619411) (lf 6107619411)) (node (lf 1974511) (lf 124809468772446) (lf 1974511) (lf 1974511))) (node (node (lf 12013707411) (lf 1105925) (lf 882809993186279486) (lf 12013707411)) (node (lf 30239992635415) (lf 131953610063926) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691792317210304249880) (lf 9371981940512506298464) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2023655) (lf 8191327224318187470862) (lf 2023655) (lf 2023655))) (node (node (lf 10805797013) (lf 100064484048940) (lf 10805797013) (lf 10805797013)) (node (lf 8523341883) (lf 1135006070465789996) (lf 8523341883) (lf 8523341883)) (node (lf 140202833862863) (lf 103364160151574) (lf 140202833862863) (lf 140202833862863)) (node (lf 17249067261) (lf 1153009475603660822) (lf 17249067261) (lf 17249067261))) (node (node (lf 127004935774371) (lf 963872580610506757) (lf 127004935774371) (lf 127004935774371)) (node (lf 860233) (lf 7600896327959819272246) (lf 860233) (lf 860233)) (node (lf 131407143297191) (lf 1022418282294476848) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211559) (lf 7969786161343779700768) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p37980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x74c2f28741258f229446e88e8a5574aac27e52c590ee1f4646f87d0a587142c048529b82ba4a6a468c8e711a21ada3d4c7a900e54b060dc92a9a5521f5295fd2b9022e4af643c87c791c21f1a95dc54119c94ae61fc84fea56f4a7c3d252b381ea049a669c735256631f663e855d0abe158463f4c7d98fa32442b48cd298fb15ac2b68c7ca5671cdc39a92b319ca4ad6640856f19894ace39b873518f6332e6658563190d31ee2b2856718f5474e0aa812e8f63474c3d852b187d2117a40ec8dd10394abe36f88d391ba234c35b487b91b621ea956c7e50f77237c3dd52ab90f64aa646d87e8a54f0e3c13a52a586fe0e0460452a3847247aa8f6c6f7097647b42fc52a190be4a7e47087b0a53b057c94dc0f101214a663268436a52f1ec447087d2a52b0ecc25147a98f52045c46187caa3bb01cc8ee887ca52701cc239928da51a1e9a948c3fd029616a427f8473251f21ec946c8db10c14a2e023804108694a263218696a50f014c13e47f791b61fda8b1d16307314a160b08090a50708e41a95281827e053425e473fa2ce1b64312873ea4ff120c1d683e4a4fb0cac191810302a604c293dc1830322409293cc2b505664842910c7350d12488293bc8331082222a8c8c731070648ca440d191110149d607881be90e323744385273908220ca457c8cd115d47ae398838323d549c61f18602a4df23c441487618e5a1d84357834ea4db226c2d5526ba326238a934c73106fa47aa933c47f0aba1452932c8e7113547be2e791eea4c71bc4339875ea4c303ac067525f8c921b3c29b5209879a17e244ec89d241149762088430a4b71ce48ad836d22ba0acc15a92148fbb237c3ee52598fd6495e8ee8072a2b71ce432782470492456a92ac1b906761fa4410c8db1041209644a8824a4a711fc25e47a18f422022928c6650d2d2306337875e8c6b230431a524f8cf61dda926c7070eed492e39586f30ec5484e39c86d305660ad49098538a48f1ce49238532a4931ce42a581790a6a14cc32792478da60dba3cdc79b11c949163d088e30e81490e1218650a4831ce4121838b0d121df4364836ea47f1ce4121838b0d120d9c364877ca47b23cc44052098e5e146428b862b24111d963968764a4770f8c8ab52398cee1d9291bc39d246b2394473883aa4671bd43b1489d8e5623c447a87a10f36238c44192328f3b1e7444e52338a32145c31286a70e7d48c60818136a45f13c425e52238cbe488c3af44eb8e1e0caa272c4eb0d8e1392916c41d083200d2915c72d0e7e48a68f89224a44f0f8c385860904d6117a912c72d0de219cc3b045fd8b9e17f2911d1f10e8948861c58778a43f0e343bc521d844e17b245ec7a1117a18d2444c79d111147f639c91fca43715b439692190e7e238c3d0888111e245fa90cc56d081619dc39686a30d4e1d7c8c78514a42f239c44152158842484e20f8034a423105c2098034a31f463c441520f815e0ebc0858034a41b0a14348520b915a23da904c6ad0ebd481e2ec85db00694816379856f0ebd480e348920191ca239c46347938f261eec06251ffa2c223128fec3750eb147ee33791f98e5a1d828fbc6690ca147d62ea86e90cce17b28f9c24304f147c68f288f0915b237445648bf917e18d28f7c3cd0bf947b645788cd10e547ae14d834ea3d311dc25d475f8e5a1d7a8f3c88123cb23cc47151e38d0a083a8f0c0fb0241477e34291a4a3bb230c3d451db85621b540838324a3b30e941f351d7808a089c0e381ec85d30c441a442df85be1b0417451d58f8e474e47087e682df120c299416d82de002c0b640ff820203fc36a51d1854e0d9a8e7c12f0e1e04c28e6c2a50649455e3869156a3971b2436984e2a393130c26586d4a38f471c7fa82252009471e110822320254716085852b0919470e0218159012147060e381eb03d21bb417151bf838e07aa8dec6e705c50eae02c83ab08220f928ddc3ff07ee40b28dcc683236f10443284001801e000424f83b8a36b015c1158090a3671a241c751b1830e063479044db882a194226ac4db09aa1b52822c68f208946be37382e6a35b05fc0c182e6a3570b4c1a451a98326066417347f591c21fd28d2c2272349469e0ae81bea34b015c0e3820ea347003c002800100e60f3c3d1884f91be213a8d0d19d0e8e467e47187a11052233c1a786310d6d467631086270d6e0d3c8cdc8d311ba20b28bbc7370aee45da8ccc0850a19465e23b84f109754656345845ea32723cc414519191e622628c7c79b11e945668ac8538a2db173436f865d22d9463615382e6a3171ccc2ac8758a31317542f551878faa236c3df51858e1e1b528c1c27f04a1460639b84150a6d45fe396867708161d7c3568514a2fb156441fc7330cd61b8c3ac479f8f3e20fa8bdc3c3006945e639b84830b0245de20d8530a2eb1cdc2418581083614e28b7c6db0cbe1d02415c72d22de1e84471916b10561e6c47a87630eca1a8c30f8740a2d70d44354916aa2e723d48b8c8e7105545be396882911e20d443578762a2db076c2f4516b86a6189c3a051698e5a220444187a10f36238c47a873f0c3e1d7a45fc8e7117d459e39784790a8214528b2c3a508061b941e351639072458647988f0a2bf197c3a2515d8a6e1b4c1b6515b8a6e4566244848b0069455e2eb8685041a18228aac7090ef9454e042808b051d) (ReplayFast.packedGroup 6 0x4a42479c6f72411239e39c915c91c315b48bf45fb8b9e17ea46fc735243d237639c92d691b7013495945f98b9e17e246cc2312535235e39692f691ab1cc494148cf8e5e499a466c72b22bd0ba60a982e891971cb491948c3830246c245dc4c3238922de11791aa916b03bc14743538e620d4a2f1c5cd0bc5045601d811483bf00f40ef41dd807a07721dfc03f077d0eee01f83ba877300fc1dc43bd807e0ef205cc039017102d601c80b4816f00e405b40bb807202ea094c04d0251049e0268126824b0134092411980760462061c04b0185031602580c483ef013c0fb41f9809e07e20fac04f03e9046e01d811a878300fc1e041fb809e07ea08bc03b022d0f4602883d087a701441e943cf80a20f3a1eac05107a91d8e39687629147239c45147ad91e61eb23d5c8f30f55005e46180169093230c42448039186200a3fcc8c30ff11ed646187b4913f230c45b47c191861f02431c8c310c5215646188548f2f236c3cb485391b622d2423c8db108d200646d88008fab236c3ea47c991b61f22420c8db10a520664208818902321044084875913e21d2436c89f10d918d64668634914b233446541c591ba071240ac8dd102921a646e8868912f23744524837906e225a447c837111d213641b884c917320dc45d487f906e21fa432c83710c9216641b8858912b225445c4805912a20123fdc8950ff51e564708794911b2384446484591c221123efc8e10fbd1e4646f87909123237c44847fd91be1ff235bc8d90d6d1fc646b86b68fdf235435b47ad919e1ada0e2c7f103891eae3f781c480e71eb403947a58f5601ca3d1c7a500e51e663d18072802f1e6400b47978f2e005a3cac795002d220e47a88e71106147291cc72d24710d3e398834e86af1cc41ab43518e620d421aac73106a91d1e39587468e8b1cac3a247678e5a1d9a28cc72f0a311476397851c8a2b1cbc28a45178e5e145a28dc72f0a3517962e685e48bcf17342f345e98b9a17a2998c05326614c7e2ec931ea3a701548e953118e6a4c42968c73525a149860299260a59f175c96753098cca4c2293fc05924fd493e39a924ea49b1cd492651cf80aa473a8f1c05723c548762ea921ca3c3010c8f051d980b24762918c0552461481633b920482df1cdc0b751d18e7247428dfc227237d083e02b820e87d301641f443e780b20f9a1f2c05907c90fae02c83ea8ef71cd43bd47798e6a1de23bbc7350eed1df639a877ca2ab1cd48aa41eb808a07aa29ac7370a6914ce39b853286df1ce41b745398e6e14e2298c7370a6114de39b85368eab1ccc3aa41d18bb607421d8c5d9076118262eb860882630154098413380aa04ca09bc055026d04d602a8134819f014c067412180860482097c055025d17b62ea85ec8bdf17542f746078bae181a302c5d70c09180e2eb860283d301140f441f1808a07c20f6c04503d907be02281ee878f011c1e343678e720d9a1b4c73906d10dae39c836a86db1ce41b6516f8e5645ba2f8c5d50be11d6639987588eaf1ccc3ab47538e661d4a3a8c7330ea14cb6395932ca64b1cac99253478cc217aa92fc73724bd459602391648f231e4400b534381ca4d0a9a2c5b50a194d0e1f88470815702ac328534180e604543e387a4a67f0fa42ec83ad0da94cf636a810d26694cee3258249048e1b5499cc485090e00d299bd0210b52446a99ac64b26694afe0a3803f257d4cd632480b1240d4b9683c909705f23e3282dd02121ca0e5c8585047865e4b940ed905b0bee411a2fdc6730bf54cce35e86c50e3d4cc605580cea65f090c1c38278a5f7175c10692faa65b1cbc3988c58a6572c9c2b78b44a65319740ed824ea64f2d6c2b08b50a64b1cbc3968cf2a6471c0433e92718bae49c2990c05909c94ac62e685cf1a11335e37886f319ad3d7e1a18f5e8e5300b420e92b08e4f1c9c35c8728a63f101420383b0a5871424961531d82aa054c391531b8d921b0438f8721263305841a452e78cfa3fb6208845a9ebf0d040484f259fda3c9415e90109d8b3b142208f5ea4df015402b832a906720cc42092e6a48b1cac9225265a2c22282472d26511c920a6395926e8f431e8441448f191e623c4912531790260afc1968720a62b1b5c32d87418e561d02989c5d725f54c4637e92d0a61f1bf4910530d902e2036466880ca61741947aa82bd21c94c26020804708754c1e2059166a60b010c02293039aca377415e8e1ca6030dc497fc043008a4636373918ca5fb1f740b447438e561d0a97dc6ff259d4be632f92eca5ef11fc2b58516a4df1d048f2d1e524dd4bd697a910690b7233442d52f58bbe43fa979c56b0ebd4bc60218041003600640d881a70a4605f2922d24510514bbe477879f07314bb639592290e814afe24d92bea5d7131436a52e583b64b92974c2b70da94b6e37392daa5cf23f491252e58cba173436f8293065e1794971c2bf114f229c4668816a5c308e493452df914a237440552dd85260cbc181519ba3361ada96dc043008a0a9419f82e4a5b3084c6fe52b7a56e01ca96bc25904be0dba96ac073256e02ea969c67d0d2d4b4633d8778a59f19e430252cda32620e22f5c5d50dca17aa965c8cd114d488e29f856124451e4e0258792818f012c06345f98ce617e23d3c8db0f4e01ca3f6c865037220dc3f6447188e24a369468072a5931b5c32d85cd05ca)) (q (ReplayFast.packedGroup 6 0x21643e154f78d0a09d2a7ac02f02a2081c09754dfa9be1e62a79c15509a204c2a78c49b087703d408c442f887618f42194427885e109c32847ed81c61fb423654ef85520abc1a454ed8566091c1b654eb87de0e8c08b94c9a9920ee2a74c5f703ed539e07194e58fd206e2a71c5f703ee0f54a70c859100d46de1e38669236d537e3e88124a9bb00e406f8798a9b718fc3278436a9b30b5c090445d90b21f6a22bc45708b93ece028804d1f65535e340877c8fe752cc3f954d5877221343dc54d3811e022c2864011802207d2a68d4c9022d533e3d980b6a99b1a1c7f654cb8c6e191421b54c9909a1f3a8a8c68f22a1531e3d787bb01851e4e04e8792a8f3195ca3c54c587ea1e9aa61c65729831b6c3a054bf854a51caa5ec70d0d0a083430254bb8dd61d62194c21d007a013409f925686430ca43648320a973051c07a84b5025152de264850ca96b1a2c22d54b38ffa07daa58c1090da952be07a8116a95b19a4a55c6e50bd952a618b830f0da9529e18d86d48ff71fec3db54a5a84e045aa51c0f7022d52863e08892a93f1f4ca4ec7c7022d526e00580b6a93303d4a4bc1170f8a52563e888daa92707e43fe87f2a9231fec3e65489812a5222a47d29f0f79523608a9439024d522e04a80c4a9130314a4487bc8fc303e40b581270faa1f82a44d29f016d521e0b587dd0f5d521605180e7019d1d868b091930ec120e641d883922e245843b054838da21b1419354818e621aac31a882f11f21d82355c6ab0d6651fe8fc947da2e60d3aa3dc22d03d951e69018746a8ef08bc0f5547585260cbc15f54738e060c8aa38c6d90a861d0aa37c0f1234d32be1fe85a901c611c2653d46f195e14fc653546f8a86150466f546d8906139aa35c48d0da951a688c85a12031519e30f91f8a8cb4b1c2f154638d5e0d3aa30c59d1c81517e07c8124a8bb0274062545b81c6036476c5459807600fc01e8f2ea8af39846fc85f71ce9515624b8116a8a70c4409a54518f4a225430e544f8cbe1b643a0544d8aaa170aa25d33909cd51261348650a43f100c90f41dd83860772a23c3c7086151168c4937f243d510e1e484c0a8470ab4a11544188ee129aa1fc151026950f6341820b0c1150ee08a94398f8e1f4aa1bc6830ca150d640a82c0a8670a4c9ea5431855a0c92a17c24327e150b610f9256a8570e2c12192210d920dbaa14c6d926c90da6156838906d1509e3da87caa84b0a541a85423870e5086121836e97672fb467a81db1765507e99d8366a7ff1c0c9ff541d855a0e1c9ee541b8de61d8aa0cc20d0655505e0818130a82b1ab43158514a7bb090c9ee5413867e501aa08c7650ec6187ca07c6a30e8d503615686d4a7ff1b9c9ff52718d061c2c938540b83b61b7c2f254098526234a1abc7630c5a1abc1ab5407854a46f2a02d239186d500e36c8742a8031b942f848df8e121a2446f53ff867e1c8a9fec2a5067e0b829fdc6ed0da94fe60ed82be888f0f342234bbb8cb6197c5dd53f788f2145a9fac68907161df29f9c371054e4eb29f8c37123a14fbe1b893d2a7db0a9c99d91d0a7d71d1c8f88762a7d31c2c36a53e788224e9634193a4a7cb19a49f1c6ed23114f863178514a7bf1b6c9b253dd86de4f6e0c88366a7b30a4c36d93d4a7af053c09753d58b9e1be446953d3854e0da29e8c4290ca14f3e3e48114a79b1e9c3df537b8b9e1be49bd522f88ee48ba9e5c29b06a14f260aa8134a78f03b421a481990321ada9e2c4110b154f0e314875ea7830a9c17153bf82a204ba9dec433086e0f741ed93bb8cd20f1a9dcc6250e8d4ede0bc925aa76b05e49d853b38d1619429d8c4150a9e14da9d7c2a70da9239636c84f10e8623942d553ad84860db2946d28d08dd4eae32d86d70e8d4ea623c9398a567105495953a78dfe4e529d2c3e308a94e8e32f8740a2d345a428a86250c561d1c8f8875ea7431b8446953998db2150439f91690a2a23d49cc539f8e8e4e7630f875ea737458428a93998c561d7a9cbd1f10e814e563428602a727072c0f4539190da23b29c7c3a507c921d63a0926b06a11fc643a87f08aa7154c9ac538d8d021c142028602819309140648278a717155c3a85031a062110476e5389a42e14529c3c3c908a94e163738348a7070ee44268072a703199c3748750a6ff19a41e29188a6fb234447a537b91121fc29adc66726b54de6081937782a604ba9bac6e325a949b629f84f10e7e49b29b9c37106d94dc68a9936f84620d229b6c27904f60904107536b84321e9a9b4c24306cd4d9e8f38746a6cb197c3a353638aaa172a39fd2170f361cfa9b0c7950f794d7e094935d8fa21e629adc6e923114d663358750a6af02a493053558152033a9a9c41108a94d46344934f8dfa1dda9a6c6892499220644085aaa69719ac9a4c54d0ea14d0e8f38742a62f106c95952f78cd61d4a96bc68724991d5e2ac866b0ead4b5633585590ea14b26343857f0eed4ace2a58530a53708b40f8529188f24a0e2058514a4fb128c4348884a4cf15d42418530a4671bf4913c6870eed488e43884ba88af191422b521f874a0fa2904c6df262d47b63419226a38b01449a151c180724b528d8c72b2591468639591a08e53008439451ab8b9e47b28cec72b244545fe937927c8e7f1cac39f51598e6e45628b5c0452381188e311919ca2bf1cac8b5515d81c6) (q (ReplayFast.packedGroup 6 0xb6e09082cb05b61b52b05c3a5243e0f94b04c6830c09581e0a194a2ac0b1334afd560388860312b00c2272acd57fe22080c48f5300ec3d455fd8076051c1fe87a8abf70554a0b55f9808203b404855f78fc205ac03387e30f6a02daafac6870ef957ce20895f18d161152af7c58727e91d861bf82390ec14b5e2c392d6abdb1bd41c0832f22c647e2228c44908a21942131c25904c61942af5c0f7093e53aa3fdc4b5024d02e605c87fb03b9095607b82bd02290936126862704a957a60aa84cd0261579e02783f50bee1e9440281f8abcb022c04783c700620482af1c13d01f24b0409255e181ee051c24b92bd822e4af427c55df89ae041c09855dd88964cc2aedc10323a5576622783e4a33302248cc55d78426070c0ef55d5845e17b2ae9c44f26a9526609d9498aba352f41f555cf8cca10e28eac1b923aa045aae6c403089e4e3aae5c03f07f2495aae4c09d01853ac675883931d65571e1c98e28ab8b12d46c655c39c060e5c70e55c18152481aab8c33f2ae156fe02a8057290556f612f825d28e556eeadd8b1706fa2c0aaddc37f07022bbaadccad906fe2bb2adbd1610ec556d66ac81471b8102ee06f80baab6704ecad8c0f5024956be3d981b50f4d56b62ef8ddcab470ffc1fb8e5ca5b3568c96c8de8ab57052c0a18d6aab530c5410755a7812e02d2a3dc5d50bb651eaad2c5a91c69568e10f82191ba9378601f803d1bc1568616b9570aafb16a473a4e71880a55f26e4ce711b8216746e44e718b521684738559f8fae049aacec0f7257d566e3478e0e98e310fc2588c70ab33049c96284f8ab2f034c92b559590fa13faac9c7b1037155c62ea85db2ae156468c988129b73177c6dc558f827a049aac6c051009a360aac5c6c50da2175c2ed820f071a0c92ac4d5871b8a168c6e055878b52169c73755858aba560e23f8516ab0317542ec83c6aaff22543d2557d8bae176426483e89ba339dc2d48dd0aaf7182c74255799bd235bc15e8e229c3f17542eb8cb91982182c65f4a859c460e5c7084a7f9bb2177c70f4a7d8baa175c5408a7d0c162a1a53dc5d50bae29ec53f860b150955de3fe8798aaeb15bc58f5571845e07b2ab6c6df0bbe0afa95ac75b18fa4ad2a64cdab1b4a0af46ac4e259ba238941cb8e14a59b0dec3be4ef98dd21d626aac17702e600d251dc37d25c24b341ce4061809a018476945ff8c6e18fc13c411982aa134409940619aaa1b9c0278ee500c20c547788d5500a23bf48f08ec722ca1b9477c91d72ada3c2a030cd5500a23bf403091651df10186ab88ec700a23bf42ff84d11e02137478484af009e3b9424d80610b3a28ec2ee91d71dbe177c785406189360024003805d00c20ae4a648118aae3355437391e0aacb0e941e34a3b8012017403084f9077a212443e45ff9aaa013c7728f0b2aea3c0451d808d011e04cc01780fb0bfe083a51dd5751e023c2c51d9571026528ee6aa80511dfa00c407d83e90bff3b1c0288efd009e3b942ff86b90dce459437295651df23b7c24d85df147555d60288efd009e3b947858d5502aa04cc07d86e722ca1c6c3728ec71df23bc48eb956d9dbe0af42ef89c29aab013c77280511dfa35546a9956d02aa13442029575026600c4a7d860107d155d618f83150e4155ce20d845aaadb55b476e804f1dca014477e95732ad2013c77280511dfa35546a993bf006200bc082820f09c2023c1f45573aada3b740a8804f1dca014477e8d551aa60c7418f831b062a476c2708130aadb014477e8d551aa655cc270956d00a23bf402795691dc9138626c84e10da955ce0278ee52ae6014477e831b039a55a41075573845208ac77783971de155be3f387c7022955b60278ee52ade55b4ab8c1530e4d55be18f83150e4555b6099802f0e4e55ae115820eaad3180438f54a7a39e529c09751e1829e4782ab3c1c703d155968eb8604aac70acc1238366aac303bc21a555f8e26557638c86d4aab703b421b555982f2153c92d5213882a152429a51598da6484a124c64f048e09248ac5557871245529ccc4790ada4e62aaac6f523f1554e20a8530aaa308bc0f8554f805e07b2aa6c6790d2d552e3e087e28d431bcc23f86a0aa934e5c3af554783b62062350c53f22d11a7e35086370d3d23ce2e788f2aa8b054409855438da6147c295915b06dd55063a391e7250548069d19201241954fe14986fb0f5954f62c1877ca6971b8c3bf934aaa77054c09a52138a72108490955398906138aa9bc3e30e16138a979c6f325e55036381940ca373175c8dc540d8e725032a9ad16124c554ce93988fd23f154c62ba816eaa5f0e048fc552d8c1619b4906552b8aea4acaa94c2ab01fe0b9aa93d1f90c5a0d3aa92c285049d548e3858602aa430ab41b3520d8cb2483240cd47505262062a8fc5790eed5206337837f290154761bf823928fd546e29f9283111223b43a25519a59a0e62a8bc7350e12545615286d4aa270a141cc551184720d3a451c8a3118d543e8b091f8aa1b0aac08e82e2aa1719a421855098c16178aa83c6c70e495416381833f2399540e0bc950189064ec29f6c73927d92e862a18b998db21d1a5cbcb992a022e5c29f8ba0aa0314f42a18bac97332e645d48541176950de1f483e5075650daa7fc1530e361c54302831529fb04cca7dc107020a1b52a7cc0130016110406283cf0f87) (ReplayFast.packedGroup 6 0x23498c80e309623fdcb2190aca79b16dc0df5319a15e42a420080e301be3fdc754819b2c7e42aa455c7f121523ce44558e05892e42acb3280df1d5122aeb398f3901e6045c06882f1215e1fc485484012ce6008c00d87cf10fe22ac8528403012205447fb85a909fd22ae3e7887f093a42b43f890a92ce6167495c42f1a15e1fc485484012ce63ce408080f31f1a013417890a509361ea4a4b84b3096a42b4853849d81be03647548ee905f7113ca4242f19f1a42bc3f890a9080259cc79c80f305f60bc47fb949708020bec02684972156100401d81012cca3aa406d85a90923495c43e84fc85f7013401d810101e600c425784b3096a42b4853840307ca4c6421e87a70f522184278846c85e342bc3f890a9080259cc79c80f305e23aa40cd90ab092e13ea178d4b9214e100c7c6804d215e1fc485484012ce63ce401d810105e2425c0ae961301a203a43d18ee9253e4f32178d0a70806100401d810101e600c47028e0109f6127424883c70bba013406f94dd0f4a1f4444a81290c32187417882f905f619b445554b99f1a013485787f121521004b398f39020203ccb2794b90fa61f443e38117092e42ac0cd94dd1d51593e79c90af2ce61fc48548f8d009a100401d8101005e0baca45964f1d5259a4774844101b20f54b35c85900e559a601790af05d6522c3f890a9080259cc79c80f32cd24b94b3583490572521408a843d0f8a213c1ea566985d60f2401791e3041e180c36486c72cd1593e8578f8d0fe242a4b398f3901be0134200803b02025256a4a8798a91717cc2fb964ea79b025405b41ed8bba177c0f6904aa633576406c8ee88fe342bc1ff948b1fee038c98c90a7080a13bcb398f3900760404018967f07ca10f43f88f8d020605547e596132cfa3ba402593cd28b91fc6071803b020203cc7028e01009a1e6492b87a90fa21f2c08a86e12cf6049c09284770df612ec14987f0acf7038cb3d567f81c613442648f8d215a59ee2d0967aacfb039c7fb80e31e7200ec080844f215a1684b3d8f8d0206069ab3dc04d2cf3495cb1cc7eb03714c667018e0726323e34af5d0b129d71c5c38894faa633014485783f51e7200ecb39810129163fdc07187990fa203cc09282eb00a2040485783f52ce63ce401d92570f9603cc08a82b9065e4c6484b548bace642bc79c81010046006c0af83ff2bd63e340269679214e53acafc80911d52034407494dd1dd21eec220948aa9d703cc20390a52c72037ca758ea8ac730ffc01d810101e653143d487b3093e42ac0cd81852c7153ae0cd94eb093e42aab3cd5eb1f1a013485783ff02be59cc080802300361014afc80911d52034407494dd1dd21eec04a93452c0642b29a2c40502be13249a255eb82be008c00d95eb214e10142688091037a1432af5c1031f9642bc0af96731e7200ec0808023003657ac85284072bf2024475480d1012e5314a6755eb80a2040c7e583ff00760404af58ea92cef025cb3ac0df2cc74adcb1e55eb82063f2caf59662ace73ce409d8147028a3e3485490972ce3380c70396558e2a5952b37c43d088259b60678ee8acd705440ae92e4acd306040865667896612d485695cd214d599624d842b2149598e0cd90aaacc31f443fd565f81c63fdab2bc1292ca711741e941018202595c84b549da30e04929e7c15f2bf113ee27d949d10f104069e78101042200bc857821920f24e9c1075651841e478c30153cf842200bc857821f20964f3c37286e703d94f3e1088101005e42bc10c9079041e1bfc10f904b1c06381c07f81e91e720844080802f215e086483c820f0dfe087c825965f1c06381c15c82c9090e042c7e5965b2ca23e34038806d01e64f3c0448403214a126ca7887cf10fe13fc2d496531fed4f3e0368069042203cc018961307ca10f40658ee9279e5172b2fc347042200bc857821f03d2412aab7d56f03710406080904b043e42bab2ec42b2cb358d475441018e06381c70182b102021b54017821105921b940f6410185d60404b2c8f38acb742a438e90b0acb301b4b288f8d01e604943e987c72cb20ae408a5659842200bc0f45651aca2595c84b831520f2086485756518422595c84b81532ca20d22b2bc225215d595638d94faaca706fc2ca92beaca3594485753cfa79e1efab28d651020e380c703821f044a412c84b86ff05915946108802f215e086411290792b52425ab27c20f20f1593604a80c2a7f70a949fd564b81a602dab24c4070a19528606c84430b32144406294a10ae5591e0c08fcaac8b03b475480e91dd202540bf963b1f961ebc07c87dd02d5590e0df96418b6e42c2b1fc5a309f221e494f87c72c763ce4af081171f96002c0c08ea92c7b037c05b563b832605fcb1ccea91f9658de06f9635812e02dab0ec1432c3958ce38385872be9585e430885f10824a7cb0b963187e20f3ab17c5992c5b14445a452c1827a4b04093562b82be58a607481beab6304eca4f95b0ac4f034c2219488ac4b101c0485623812a034c0625621a9f604c2988c7832621587e20283e4ac3b03d48ea561b896e0f3a189c0fb02610c2e189830b0da958664bc89750121585e00780b6a98b0144a6256158dce0a9c8e456138036008c04842d983960ada010c01900420242164c2d905921b52b08c3f1087e11b2b07d4fb2bd122ae46888ab0bf9583638086ff07d1)))) (q (q (ReplayFast.packedGroup 6 0x1fe607984fa8f9b1f34853849d1f1a03ec79c8003011e00c47018e072ce2134484b83e507d2583434194fb0c0a459437286e7044e429482585df057a2f823e6c7cd07ea42ba3e6c49d1f1a03ec79c800310ee41e41159097044e412c15e94b902063f2c0478101006209543e287cb109e1fe43e690ad1dd20f3c00a83a32c12077a774c003010e00a421e84452cd91f3624e8f8d01f63ce4a5c800310ee41e4113904b0456425c0818fcb04aa12747c680fb1e7200ec080805129721f2c92b80e31fee1f34412800310ee41e41159097044e412c15e808b010e00a406c833b1dd20bac06781350af606fa43bc051297212747c680fb1e7200ec001808b010e040401494e31dd2033c21e94f1215e17dc1ea8857109e201444a88770f3207ec175861b026a11ac26684fd2151582685285dd078d53c600194e31dd2021c01480cf0d160f249a954e38006021c014966f29c60f542fb90aea9c712747c68051297203ec79c803b0202213c06c8798a97312747c680fb1e72380c7038147028a42a4b2a90969007033c21e94e2893b380c703849d027604fc0a08f39212e525c854449d893a42a440187112161200e40184af0006023c01890af29e252c4113904b2c12200c257849d215252e485794f1000600c404794b1044e5914035964b1f96412c1f485f3212e04047018e070c3222cc3e3963b01fe095479c563b91664a7ca5c849d2152048c35f86c10e2e0434b1d905aac97380c70392e50e2e42c2b23d57f0c31591685783ff000600c40478803095e53c4a588227209600f41f485f3215e013408087a5112a1864b04c5dd0bbe0f1c85254f1a972200c2578003011e022c24e90a9214e12dc85694f1100612dc85694b9095e000c047808b093a42a438b850d0b6a416aa78c7210b661432a5cc49d2cb552c61f2960907d14b9608594b0893b200c2578003011e00c425a84b3214e42b41f2844d07d21274115960d0c09180604a964a893b425c40184b3215a12d485380310006023c25783fd0202013424e94b91f9603f479c803b24ae1f5c3e5810902160fa409180f31c06381c09292e5044e180482586d5057a53c48b290a4a973200c25990ad096a429c0188003011e12bc1f283fd2bb23ba421e849d009a048c08080f328ba1efc3ea87a7024a00f4825822f044e4b92401c803027604fc0a08f39212e42a47038e03292d210633485ec9007200c79c884129723fdaa4ac3a32c61200e401949501be036475494851dd1589621f9630a92b013446d87d700760404a4a480380760134080962510065256b219256900721047fb80df1d52591c06c8ee901be3aa4035962510aa200ca4a563f8b3214442b8549581e6049c3e987c7087a21047fb8003011e04040188e031c0e066c34581172156127c85291b704d2099c8519079060207d400680150fc20f3c28890a7089e42b2420c04d020204f44208fcb01fa3ce401d80e32c865252b12c7d711b5522e0e181f49083013409e80f32b1e1f5c3e9929f0202038c96085a721561fc4b2e90a48fe300fc1fb925685e310f41f241ed887a5172001c1ed1fee0bc407d8f8d01fa3f2c08080f301c6590c4558ea9291600fc852800301ce1fc485485a9258212bcb3347f18046006c0ad96248007522c00190af05e2590c0f68ff701c603ec7c6813d01fa3f2c079802f1dd258fc85395f908821efc42087d507a21fc4092563fa91600fc852840301e6040417880fd1f9603ec7c681ed1fee00c4b2188ab1d52038c09e842b2156169c3f6963f2581522e01882f12c8607b47fb80e301f63e3409e80fd1f96013408080f30f32495c3dd87d10fd6049c257948b214e593c774945d087a0f9420296452151593e17880fb1f1a07b47fb813d009a590c07181010f32522c85380fd1f9622ac75480230036039cb2790a902b659662028090ac9f040417880fb1f1a07b47fb9643027a013407192570fd659162d481b8a9170bc407d8f8d01e607b47fb813d01fa3f2c3e8812505d61eec42790af0202590c4558ea901c6008c00d802f0ff6522c854815b2bf23ba40738091080e42941d183d1087a5212afcc09d2bfd22ae04b803901c604f4026966283db0bc4011815703da584cafc8ea91156590e1ff90ae915703f47e58097007222aab1fc43d095e0f92455c0fd1f9603ec7c680e91dd203440268101032e58ecb2290ab0f661ebc28887a70f7642b40a095ff21524d1485341ed85e200bc1f688ab2152101420390af214e42941d1811d2c761ecc42381ed0775525e38a871b01fd22ae1f682f101f63e340268101028222ac8538403214a00fcb1f84b3215a1274a4b87a2ac7f03ec7c68141297303cc09387d3292f4a7cb1d48ab85e203ec7c6814101e659843d7963a8fe30baca4542f185e2525c0a887f121523ce4a5c849b214a22ac028804b214e3ba420180e92c2522ae79c82f102063f2ca4b87f1215252e424b90ab2ce642bc2008101115600ec3d1929f03365962a5cc2f1292e054445590af0fe242a420096731e720404079802300361ea408b8051009600243e590a71dd22124074809108060ee4852549791560bc43f890a92ce63ce47fb85a901e6475424b90ab0b52040c7e596651d52025c98cd593016d22ae3f890a91e72381406882f10046006c455809102a2597a455c8ab214e03443f890a92ce6) (ReplayFast.packedGroup 6 0x482160c11305815c16205851aae07546493457018afe57d2b7fc28514755bf6142839cadf710bc2018432adf302bc9728651048a05f2b66d6cd02f95bde344838d22a952e62088436a2f700c40be44db8cca136a8acc38b29710926124915906d91bb6376917a9eb3127c7ac4425884a10b432856f5a16e14447e6542187165082b79c6370c8a10c2b78c407078d5bbe37f8604a2f719a48c4917b0bd941e61c39078addb2dbcb75c28515a95ba6039886508d9591e1ff9646ad8b1e2cb6256e782b604821f0c05907c200d2b72c6450a715b8e8df827504fa5b8611696c8adbf182c68b56dd8caa182ca9688a328155b6e13a82730d164d52a7bc1550261506610694f6a1331c34a0c4fffa1320e441c98ffead575aac29856d9851e09e284cd099072a4032b6bc4790a35491e923864f0a695b5636983610a6d5b4e13a926104f9472e8e591d309d94a1e02b9286ada354843239154ad9f196412856cd805a1232b65c72f08f22342b64c0eb051d5b1e124915906dd45ee0f2917a82f70ab4a11848302f612248bf820700695b163c28b70ad870e04aaa56c1a5e611fc2b5938911e95afe90688bd11895af60a98130ad7715f49a656b98dea45848c991f90c5a49a2b5bc241040e074243ad31511c6464c8b086d70cb621d41a986af0c5a47e22f2c65b0dae1792b5ac4150a69485636982ab242a14e2b59c54b2d635ab46aa85330a6a122cb57c42100695ab6244841f0a615aae3678650ad531954b5087a12d355a9e33782852bd95a963c296a38dfa1de2b50c1db04725492b4fc74111c6464c1bf86f524d218b49cb568391c618b4b41569d8a964edaa95c4832a55204640888eea72f4e5c8fc569b852a5442b4cc0170fc605aaa0fc739283d47b62eb91ec815f193405756858cae5a12b22c1432c890eae06f83aa8203100c08040b9842602e2af3c2192bcd0b6e0ac82daa3ab050c8ea551b8abe546aa7fc5d729fd32be0a58cae91cb150c472533b8e724cea99fc059267d54ce37a9532acbb1004b2e56158e725852960c0f92581528604e94a0ad2f04f40dc54f981b253e2a22c66928891aae31486aaa4db1574936516b844e45aaaaac66f2aa959be1f9966eacab0114b2a564f8802593a08dc145023509560a28254abf30364afc55ff81b257fab01c0d92c054fee2ea93faac17100cb0547fb82821feab4ac143022d5a4e0699488a9d30864a74473f8a821cfa0e2c5d303891eae2e987aaad2303bcb3e481b82aa206aaf5c3772bd55a3e0a78312abdf1c1caf741dd84260772a6cc15929b152fe19f94be91e719d4479543d8e1a50f2b46c22d03d5516e072945aa8a7054ca294bbb8cae2eea2fdc6f10bf5236e09d88da8bf31bc42fc48bb875222eab45c2311169154e3c5855280c3012c030556588065592b44c4072b01535e38294d6a71f100c9c752898c764a228ecc40323b146fe02291beaa670e0ca9991ea815f4b94057817cac830aacb205687a42249e40b8836cad0b4e5caaa52bd828e4af2927c6fd249d5a0e8c9834ead0310542a78534acff15649c0547f8c3e189ca3f528584624a12b3ec22d051d59ee11681e89037134c099430391a2206c181567390820f1ab38c68b290959be258843f079d59b63858606acd301340a087a6a7c707a49f181eaaccf1bfc3015665879e003c06240ab848a09bc055420b80ae00d4105812eacc3140c272565f8d161162a2ac0f7028e5152b2ec2252cb705343d35655a37e5804376937eac9f053427f564b807e211c3d380090771046e15e811aac8b127c8ea56438e0213b2b20c2a9006958ee264858aac2f00cc0f556118cfa10443328650a49f1e0c92753af8e724ebab04c2a9055648b2af5c559297556c60ba8171240d5426332841104c64b9a2a9c6e30aa553c635f86c70e4552765a38b290ad22d4a13dd45d01f25272139c27b0c8e09caa71c5cf0cda22f2a5cc24306d552be2be857f16353be63338ef8a35714d429b84830b2144de9dd8436886710cc21b86692ac9429e9039165074a1b541598034a14b4b2c2f45079855a4da27c6c6552a113bfe07493549dd3120c2c185309c0f3bfc22091369c0b0f3430591aa97c303d4ad8487787ee0e8c21f961a8ff304eca5744fba39e577c36a449d89ba04c21d5d611087e585a178c153062204ba102c457243e0eac341845a82034e3c1d291b68007380c703849d1f1a000caf590a8800713ec25794b9093a3e3407d8f390076040c7e58003011e04040189643040a125c27890ab2cca3aa406f96350f661ee43d3886500a211b417890a6840b52e424e8f8d01f63ce4001808b010e04040798205214e01443d480e31fee06fc24e8f8d09f6081485384b1215a52e402880fb1e7203cc08087a901c659047fb42058006023c01884fb095e0fa42f994b9093a3e3407d8f3901160404079813505d6081408b90790f8a1ff40fd44fb89f642ba3e6d29f2c6913eeb2194b9093a3e3407d8f390076040c7e58003020203cc3e690a910ee42943fc822720f2013c27d8e05092e1e8c855929f2cb91fe643b90a50f9a42a4b2194b9093a3e3407d8f390076040c7e580030202412c3fc8e05092e42ac2158ea92c6a1ecc3e487a704aa013c84b822b20f11fe63e690a92c8652e424e8f8d01f61fe479c4877893a3e343e690a901f63ce424d96432972)) (q (ReplayFast.packedGroup 6 0xcf6152811f067a0b8abb7c6810c055db61c696328be3011c02285f0aed7058c08781b3034d5da62af9290866f1e3419b57678a925d9620a8436aec705640904c6998d2302abb0c17927e55d7e0bc837103595d76096848702195d6e36686cf2c215d66387933aaeaf1f2443052598372013c92c5755844659e28cfc27f0d35188e395837d05361bec311919f0e815b1632486d4a3430a6c36c91a0aabb0dc483c43378f0a0cdc5b752558e021b9c153933b1459485615492149c77590436a43379c765b1436c8657066e1d04475880d11d21e1492a837b06fa25e44ba8b032aba2d1c56a82392a4a074c1898aed052a5d24bab43138dce0a9419f950505ca047c189555d8a9615d4a9892672d661924aae57498db21cac23b970a8d6718c4359834eaddb106c29a47b786761edc05b51a188ee468271dd6c50e761e14ba487030db2195c19b874111c6464c475880d069649541bd8b530a825d5457682950aaa2b54b76837904725a848558e3b1c7209441aa8b6522a602cc0b186e5035e03fc0905757a97a2daabaad6c50db2195c19b874111d622944068785297e083456a96ed16d608e4a96824f16ca5d3e0e994aca4ab5b1419b86d90cae1d0447191930f0a4954576969b15a95d363c887aea4ab5d2415c82eb2d8a1b6432b83370e8223bc3cf88eb101a1e142ca8ad52dda08e491a839d04a249541275749ad8a1e1419b86d90cae1d04471919316064b8456a57438a061c04a36555d8e061cdc157820722fe51cc241955c866f0cdc3c28b16974f15a4983436b87fe2e9a19bc36b066d5d068df82e4adaf1c0c373833f0e49541eb8f909a94ef177c1dd436b86f629dc92481790a9616dc2bb927b04860dbc1b582b3056a5b543228421083e5b4c02b8034a4f7010402181a894ef5b143c28a770b5e16dc2d9927aa8130ff43f653738a824fda93dc55b0e720dec32b86d916a6090c2a084790e8e23ac471880d247a145c8b381630c660dbcb768ad50d921b4436982b504a202ccba882db03512f0e1ff967894ef1e14b628a7728465b143c28a7706f60ab40b89079283a060c5e185c29d6f1504b6b4bc38e061c74285850302620c9253bc37b0cae1b645a982430a824fc43a388e9102a29da5d3c0df254202da53bcb0315aa2bb4a3a81d303b62096a568b64866f1e1458b83370b665b143c288250cae1b643a088ef0f3e05e4b768399065a4ec435f9506904b0cdc2db85af0ab65b1432b87850db21cac2ca8a770a8211e439f87471076231c5e188eb11d2238c4068869247a5ccc94893f722ce058c319862b0c5e103c12188250af628b475b8ba7050a094490680db016e0ffc9504ba7970e2e9c5c086fb28113ade1cd839d20360a14baa832f170d28b61539372904b195c5ca8a2d050a48d4412839c94ef2ebc14293a3246a23bc3cf839d2e9a05249d188eb114a2034196828514ee29d432b8c231d6e0ccc37382a706e20b840e99525049a18b411d80db2e813bde1ff87a6866f1e1419b97489d6f308c1978bea866f1e1419b8b16904b052414288a5101a18cc12888252a490cde19b974f17875b143c285952e7e0ab438186d90cae1d1c23c88e3247a23ac452851b2e0a18ac207941d284641e41c381830312063493d926f1eb63adc0a180db016e1ebc3dc87bb10ca031477b8bc30d2230761ff846c97870a14143973b135a26bc5ca91c121d2032c1f68f5e904b036c10e97428f6f20943db49d1865e48d219bc785162e5d5cb6286d90cae5d3c3a388ef0f3e1e141cc839d0292274419b832f170e15544fa81b30db2195c3a388e910d211e4b9988e3247a23ac452880d0b2a038c2e1974309de140c8b384a3183a0fdc2b487ec93a31b6432b874711de1e7c1cc839d02922b545e1837113a22f2c2aa833303661b6432b874711d221a423c973311c648f447588a5101a165407185c32e8613bc28d956f094d2f0e0d9850f0aaa42ac88e910504be09847f6949d0a06170a5dfcbbf0c162f0ababc2850f0a2b529dec18127795d561b88b808f270364236879310b95d4e0719678aea31b043648724ae9f5b143c285412e915d3632b8c5b04860ab41c393f10e822ebc4759235114a0cb4a39820d2c0233bca9694ad19d15d2e1cc839d07fe089407181492cf15d265a98b1702f2484aba3d26b2745468637d91a08c13015c02c8608ae8b1f4c3ef8168ae0b11e4b825743850a18cc315840f2d9e5d0690680b707fe4adab9fc16328455c7eb8f90b4a5434a84236569d838e0c9aabbc3712d39544e344877ca46b4e8c91a9512860f152cb9f4305860a0c1c14e804f2aee07dab9fc1792a615cf695681b8a633025c06d9318ae770e441cb9024ae7319a48c45737a8760492b9ac0f7022955be07b81432add5cce01d803f09555cc62ad96f6ae5f0a9ca1056d187125b42b96c5cf0dee1eb292ac21d0292036c92a572b87fe1fb2b85c5cf2e155ca60b19726ad6f0abcb5b5727883615dc29a5725806200cc9745723848a090401a57218e620a6c97086fb23354ff637393fcae3f0e4c800571d876602cc217571b89061b52b8cc67511795c5e1e19188ae2b0ac401a56ab8d16106c2bb96b104825aaab89c3c7085d5c46386820d064d57ae33595eaae1f0e5c80f4c69a97a31a2b86c0e325815466a8c969aae171bdc46957098d021c14302570781fa) (q (ReplayFast.packedGroup 6 0x28b260dd4bd183562ae1c088cab1530dfca3158a7a3e21d92c10c65b174151062789440a87b0e049128b10a74b60841f193a5287a04b491654638eca1d8c3169462b14b05e429c58a188ee62823dbc0db036a1eda97ad2f520c150ee07a813b2875628e2b69238b14313c425151eb8e5a0a6c8cd91ea90eb0dfc43a51918dea4642bd1c6f32f45627e3378764aa8311e42a09540af9b5f345d0589d88f214f42af9540b1371614c4b57a58dea5e92c4cc67f09b5625e20d8538b12b195c5d057c3af86513a9dcc5412771624e028804f0bf94bf697e87c4b123199492153178aee4c5ac47c37f23f247c4a38588d8cee15b43af5877881661dac45c67b30fd55feabf861aa0e7435494d9072b113153c8bc58878d0e1152c42c40507d1620e20d85850a6162063808724b0ff198434b587d81e20a3ac3dd4270ff161e6054817cb0ef19dcb6058758cde5b029a4c6630f121b8c9a458738aca61c637988c0b0df1bf4a89586d8ac24ea2c35c2930dc22342c34c5610eca1cfc47a586783a647d2a97c6f52a5d619620a97bc9803163422a4bff97fe49c460058638dfa1df2c30c135025e1c04a7d585f8dc61d42954c1b9255256cac2ec407008e014c0759284b0b71c6c26386d4a55b0354b4b92ad2b9161668688f4109364302877c39521dd615e13f824cb0ab005c3f18168b00b4f7c0ed980511d1614e2e481970b81614633e9250a767090c9d95719ae32238ac27c5e5258e4eaac26c0f50f515d1eba392e0b09711fc3115849a3ea580430247f384261fcab8cc72f2e31490e39c9242aeff0fec53b54afa95e5dfab8bc6692e2d136e39b84da8d43158435054f987e253e2c1bc661305d6076379981ca7d31cdc9f445fd8de217f2ba1c5752e855df6332977ca8171974a0548e78aa20dd40bc836d0d8260dc4735847809e537a853c059214d200e10c8802a5c71974a0581db25c561160a187a8a49b15f4926576f96765d245a6462188f215049f087470c421894469888522cd1c16382976eb08719fc92858418afa1c1c3bd57df8af25f7a3bdc77723661dea375c3770aae1baac1fd217119d60f6028804d097d60ee33385f09dd35e1c32285511dd160e63d0834eb06f18f43ac5835813a1f82c19c57b0b85523609d80f5291960863859820995332a42b08cb0a1f343e42d39014b06319f422c582f8cf21a6aaccc1412b310c26027804d061160b63fa88b2b057106c2bb85388eab191421c46eb8dd61d52c14c7310472196431a519185361cc429e856108f24642c13c65d17e560962b39238af3b607c2b6979cb047193c13b47f383861fcc0ef582187c613b2c0fc6770ada1d9ac0ec6770ade1d9abd2c29b07065e92c0dc70b0d0a1812c0cc66f0cee2c929f3c57b27cd605e582927116210a762e9829d0f59605605e8417086d60463349211302200d2c09c14f026560461e18430b01f0a54935580d89065f7ac05d47f272d543e23c950ea7d3175c9f458098cf2548abfec0232ff9601e0828136a4d70d3c9358746aa1f1504a33d4670c4218a4a878746ad0b19bcb425805902a0afac01c665251560065c6916f179d5ffe32b8746affb01dc090518b8cd6462abfdc3dd076150d6a1a88e8a7d3120c9f457f9847254cabfbc47908ee33129f0c8e911c6234c91e93e0afeb53ec09b57f382a604ca8c8d1912f5223dc31488d2abb708e4a27926b069d54de38583e32a6e576c27654678e56234446988f511d2519a46bc8d7231e4bcabf8c66f25e55ea6397875f11ee5ea447a57efa37e0c9a96fd2df26515fb645382c2af5719acbd55591852a08e40ed83552b220b0aa5dc37729755fae46988850a295fa63278278afcf464c45057838cfe1cdc3329782afcb5f0ca1457e38e125f863bc877b0d0e162a911d22311ed5f7e2a79552afbb081c19157db8da65c5420f8538a8cf519c3a357d987860ec2b57d6ad2d5e14c2bebc62d06a55f560bb84210a715f4e10396d28bfb19cc2fe57d18ad62cf29dcd2170f364ee475b57cf882a3ba2be6d1e726e55f2e07480ceae2b0abcb8a482b86fe20aabc5d78b2f0e0d7432297bcaf1311dcbc457c98e0e1b52be3d78b23665e1abe2c76110111e0633187810ea15f0e93588d4a1cf19dcbc848bf9ffe439a166c2cd0da91ace8b886b3117d5f0629881910a715efe2c196f6af7b120c2c18538af77193c29b57b982f245d2bdbc7b32c795ed6022804305cd5ece2a89178af631614afa57afa3265a6aa9ec7072a795eb62b69290af5715343ac57a991a6485c9f057a78cfa1a6a35bc72d0d6d5e96a3f969eaf4715ac9d457a182f2508aabad57516795e7e3378657272d543ea8788e2af2f5e5c586579da31e4a0aa93c82d2a4d1ade35586b711a649cca93c8f72a4d1aae31886aaaf370644bccc18d086d5e5e1bf8b5caf2b2d745a4856d163d490e33f9242af27446c887849b1ea95e4632f9396af1f40fc87c839721a95c662e7840b2e315e360ce8e4caf171c1c2c1877aa44f161491357898b9a5c82bc3c58324995e1623b8622af0710542a79723a762497c244848b2e461942bc0c66529715dfe58f858716795dce15383712ee55df62088434910314f42af88812ed15cde07a813b2e6d4d769ae8126aef7536c13c5779836606a2bbbc37520f15dd60af81beaee70e2c9b457698a7a5da2bb8c4632d25) (ReplayFast.packedGroup 6 0x36e653f95a305d649d46dc4de18bae176426883e89bbf1b14c9486bd0e4a190431c80d70d364e2c0aa8e230e421e3434682eb0112023c1f68407080a393c6ef825b037e649c53f8db9844a37846dc81491baa013c6fa8de301c617dcabf4df58bbe070c72c80e32bcd37566ea85df1be9377e2ea85db03d6377c53f4e4f8c9218e429d84309bbf377c2ef8e5b1c9e64c47164ddf9bba377c6f39931833a0e4c6dc59298c72035c32099290d354bbe9779314b2530cfcab880d716e2520c3c6871d04fe0cb471193150da223bc3cf993117e20e641cf837b325164c6477879f0dae196c3688399073e0decacd8bb732535694ac396dfa7ba0de2acdc8e9102a23ac96581db1bca17a415f82c50b520a6495f5589ab620db2a41c6410c721a5a9c5c6c50da20c9412d9482a4bf64a499a4db99b723692735d5a51b61354eb6f8d1099ab34440ed8bc89927176c2ec925e954718e435e938a81af035c19f8d530d8a1af45518c930e3e0cdc2ea85d73209324e38e99311d092a8e1a086c50c82192436886cb0baa175c35e8aa3154a342c65c83372666142428192c3267e335473583cd1926032c22c4e558296124270ac295057d354e06b833f16de17542eb8e1501ae354c38e878f16de3954ac4807500fa022446c959b326556263c785592b1139565b780d706820a3cb758e551c2138266b0849b1c1164ce73a99331c1964d631c86bd0332066c3ac5933850a2efaacdc5a30ab255eeacd8e7a9c2b33e467f8bf12dba2eda6a9cb6f0baa175c6a98cf92af633fa6a9c0d716de3a141a08bbf050a3854b45828f01d634ecbb88d52b26355c46f585df2d12397ac91c66d240131e6044828e81af1b1435e872116de31e436286bd0e4a1e2c72a80d6a4bf355492f4e558baa175c5b2860b16d5388e2ea8b64977f17542eb8bbe950b177c5b240d7b246388c6f49931150a37340af92751aa2384406b804b043a1904325827904ee0c740df8d8d011203b409f95811a72568c12591c0950b388cc918de9043a0bac36286d102922a141c98e5504b60c9c6fe81c303ea1ff440f833b05724784abc5931b25258ac5428dccb25f0dd4588592d8d1e385263cc6c50c82192436786d10d96175c35e87210e4a64b43c785090b7216cc99f853108aa31e4c898e7e98f30cdc6518c790ad232aac91c5d50bb6648c0f7592d8d8a1af439087250a061e3ac91c5d50bb65a34c9159298d8a1b4412f825d0645648e2ea85db03d61b4435e992305c6543419e80450d8a023c03c8087044e0c9cc94992bab8636c2c94d2070bae17640bf8193266a06fc09880cd07ce392436286cf0b6e16fc271592396de17542eb9923324e3a1470a8285177d649e2ea85db2d19648e1bb9922b24b37343478da8b2471b1435e87250c9218e43c785b90a125604218592183b62f1ac1cc239052a0e5c1c998392651647e36286bd0e41647619b8cc0b237462c3c75919852a1b7c11c81db26524c3415f59179bce177c72d59158c9218e421b55c182065702c89c3371c3d644619b878ea7db1b9cbda93eca437195c90d590fa4c6482c2fe590d8de25e72c85c6f1231d642681f85a12299641e81f85a9228d64165ef8cbf17463304b6e8cb8b2071c6c8e45435a86a1d1aa8fc2d506914616b8a9184a2731bf43c2951e9e073c0c2209138a27f44fc2208f08aaa7120caa9564380b201542419642b2031c1c24198f888bf106c22f58ffa4c62c42c7ec07b00ee1432c7dc67d00b2014cbdec41108b11e0637185590f014d663719358af73101422a4ccf880a0464268803107c9331e66385650ad63382663cccf0ac2331a96ec6f507024b72924cb1324925ef418397b8b1f3015402c84ecaf732dbc5ac85672f722c92bded24916de5ef4c7bcb430aca2d62bded249162605e45b797bd168615bc59251cb8d92472ac7ac549085d4d869b080c4b1e71c3c15786d4a4932c4c1c59248b14b05e4bdec54b2e4d4926589924902f25ef2924d8a531e6156c9248b58b1e7158c5a158a5964a156cafa841b0d8e6292c78c39522114f5e07d93d6acb30164b2c57bdaf7a1914a9e5537890654da886c153282d3d468868f510936445ac77c8f522e263b61bf969a86070a4c370832f0605117e343845eb1d71044a5a58e9a44a482c2fd58e7852a1b6c93558e58d521d0233ac6f70ce938ee37387370c92108471d58e3832e0b9ab62c7372d8a14e2c70c4770de61adac6fc6f10ecd4e8623c93a0ad7f1964b5f5245a48a0d52b4fc6d72d3d51f611c837f105320a4c6f86a928f9637e8fc86a31051637632b8740b1b71aa41aa58d9911223ec44592733151635e159824706dd635620998908a3348f48b085190a2e18ac3568766a3df092c69146758cea47bac69c7490bd95c6e39b971ab1a31ad435686a730170dfcb41d47f30165a0c3a058cf8dce011402182e4999731f466551ed882247b2c66cb0b0aba2c22885cf4f093e442ac65caf72ed22bc2c64c67b24a1631e81f8771207563161d998bcb16f196ca3298b6b17b62f421858c38cb65502c60c665317f10542a48430b17b069421a58bb8c9e10c2c5cd0c10bbe4152933c54b24cd62de2a093aab16b0dfc9cb50e78702439ac59c25301ba093ac46c0e501be09429cdd23d2735463ebb4918f311962c628e98af82c64fcac56c3dd08a95eee2a581792f76))))) (q (q (q (ReplayFast.packedGroup 6 0x35c320864b0bae123c8d289f2891f123c36886bd05ca1264171837b01ae190432589f700ae39ec13c8dd906de26b24fbc48f0da21af4172849905c60dec320864b04ea09f40298dd911ba26b61be8b168bc72bb42ed85d503de178c4fb864b0da20b8c1bd836f0932123c7118c7f135927de24c848f0baa319c63f8b8e93e7649c13a45e385c60df424cc0d716050b8e6f880d70bae0b8c61685d51852178c3058c310f1a1e246138c331cbe382406b82e313e627dc92f80d705c630cc2ea8c290cb61b5c3a388ef0f3e1b1424786bd0bae30b4392860b186218346fe96892b8639ecc938b8719aa1262704c0d713e627dc73f4dfd8c8218e48cf839c8bc7035c17185d51852178c6198b871c8a37f46f481db06ee2f2a6fec5d50bb6649c0f783731bf9178e06b82e30baa30a432d86d71c8a4c5447592cb0bca178c0e98e0901ae1754614848f0da21af4abc91b1179538261d98e089cff14ec29f8c93184539ee2eb85db0452083a171c2e31cbf123c36286bd0e4a3976b4485e09c531b5cba34e098c9218e40d1819f087137f632586410bae46949534df1891e647a6ecc0430bb6176405480fd00692a1614d89cf847249aa34cc7890d310b8e714848f1c3a2a146ec82e3260a497a171c0d7091e0b8c70e8a85139e497a171c6d11c3a175c35e82e29bb3035c1c74d838baa176c35e968d05c12a1602a8057150936062aa878e9a1735e46c685f71b050b8e17082e3234a4f5c5424c7f865e076c6ec4a859b020be46f8448f891e2a1455cc6c50d7a5a2438f4a85950a035c30e8bbf25b2123c36286cf0baa5a24ac0956507da1e34c898dfd1bd239d4734804f007a2ae468584e31cfe12c421f8c7e9a1716542db8dcd0296038c92b83372b292ae62ca86410c9211542db8dcd02965d4a546c08d011e0d22542ca8501ae3974046808f2bd60d22542c0d70c3a175c6858d17091e39742018a852d12515c1f680890d1a2ae45df92d9151a469c7048dbc9cbb56042474a859a321e3c5428e849a17123cb449333091e1754ab28d0a9a230ffc1fe8e749a171e3c6888e4f04fe08c4247832d01ae342c55983489a17175c2ea8d0b01ae30b432592ef06f60df49f88b109a231e3c06b861d28ae344472e83f300a21a3406b861d177e4b6424786410c921b4431c86bd0d3608c4ac0808d069210dc54691a91c112a360a585a901c62a349494e5d8c8218e43c7848f0d3608c406b861d0d1a560404683490a9e14ec1f98051177e4b641d986d10baa1af472e8e09033a638a72ec5a922ba038c5468e5c9c13369c2fb8dcc9a231e3c3468d11091e011c704854f091e56042ea80471a2238242158d3301be14ec5df8de3007a035c30e8df7009e39a420092d90766397c72e8cb49cbf02242d491a71b79397636c8cf919ca11cc9d5847910c223a43d38869028e12aa704ce630b46324c68ed2bb196934462478cbf80f65602559c08d2b0129162ed85d503d522ce0ac951e8c3b175c2ed956a891f123c2f0c6490c7262f2247c6c50d7a2acc38f8a451c1256842478cbe893338b46ee8df107f6177caeb982d0c39123e2f087891566291434680d70baa175c71683fb1a3a377471a821f0bbe123c24c84951a1630a4688861d0e861be445988e911c61fd49ea829d0526077a70fc6490c7206842184e09956629145df9589197f175465c95ad1c592efe2ea85db28ed2ace38e94830bc12916742871d1cba035c73a8ab3148a0234722951f1ade126c59c4ab38bc208c47274a4581ae29140ac951f1c8929162ed85d503d637a473a8e5d0bc235bc24d8cb9149229145d181db17be0d1c048828d1c9d17862ed85d528ee1782542c5d50bae354a2f0c6bd150a1784559991332352ace72285e1950a17843a5819103461e3c38e85953226397473a8da32b3a35ba2f0ca8515662efc3c7871d322617542eb8de91cba39d473d8495197232fc66185e10cda48045d14bbf950a17542eb8377320a1c745df8e5d1cea125473d4bbf950a0ddc38e85d50bae641455986490c722efc14284392d16067c7044ab3950a175472f878f156637a48f7928a9567397c68185d51a1e2adc5598e1f2b46645c29e8c9319e1568e5428e5f0f1e1af43a5918a9cbf6474542c5d51d0a397c5428deaab1338d4716849b1ac938267048e0ca517343cc908bfca4bf192c36895889b73502cbf3969a81af035c6dc8789290547be1bb8e449cb3192431c84349beb097c1954db99b7237d472c833f06f2391272cc6c50da20e1c937928a9bff348c6d4824b1b4926b64d889ad2b6137d66fa8e5924be64ac36886bd2b460b946ff818d28460de26ffcdf50da21af472c925f2b460b9456a8dff23de375c6b082bd15d9568ec9586490c72068cabfc19f086d47be1cb91ef1b49497e6dc8e451bea56fc36886bd2afe0de4c6782e5031204740cf925eaaff56fc945c0d70c92508cc0195b09cb337d472c8db91c89396632586d10d7a39640ca818305ca396e1b783789cb31b4435e819505ca0e1c1bc4dff9bfe37641258d2c99ab175472c8cd51bb939662ea916f11c637748c981db2d36319a727c6410c721a6a6fac0d70c8218e4c93869a9bbf08041194db99c46035c36286bd32521c843c687250c8218e434d938b02aa377c6f099272d12190431c80d70d3656fc34686491b7208a4146928b0121) (ReplayFast.packedGroup 6 0x561c2eb82e715261e346898c790baa175c6848aa917820a147088e0d1c1618540a580e3298a539a549c11b170e4ccc029958105ce1e34044804719262ae45228d112b0e17542eb828f17362a4c54b8ce71772341c1428e0f1c2238346eb8541029613fc10f80e323b92e6e36b8b8700a656040448ab902363a1472f93330366170c173878d051e17545dd855b008e324c1968a450bae2e6c54e8bab19d64e8c91a837b06fe566c588942f17c92e6e36b85d51776175c5ce8cbb274648d41bd837f2b362c44a178bda953b1b5c08d958731861504c5b8e6f1cc6379c707957b029600f410f91c485cf046c0d985c30ab63a14999926311f223d4406879b05ce4c545c38ab900a61e3402386490d9e192c36886390bb6176421b9815016600d454e925f2b620dbc0cf837105d2043254ec5d517761d0436c8b9b188632dc11c82852d9d0b9e08d81b30b86156c7428b872666498c47c88a525962ae40299581011a1e2c0238a451a22192436786d10c72176c2ec86bd153a10dcc0a8035177a0474173818d021a52142bd96d702692ef63c68bbd17f654b45bf4bbd8dbe45b47c68bc4953b046c0d985c30ab6498c47c88af312622943398b87157256043c580891cbe561c3c685d51a1a2a745de828f241a0a143088e0d1c16052c07185f7092237b425a861d062a35ea5c9c7712e02521255cc08f2b012ace0288e5f1a8d269e01e80391a4d200e08d87f7ae7a57223c3c03b007a35722decda31b1a5c3473a95c51cd1070e3c3859282372e1c55c81c3023616f407486410c9217545599565322a52149e684548b7b070c55c85bd170e046cac0808d2c51046e0e18ab902362e1c3fb85bd256d1fde6a591b11a7a1b1436787f70b7e16dc72f8d4908ae35342718c711a8d1fde5598c73037d077607c959883872ae408d8b871a7e37345df8da5043e00f402980470bae176c1ff89a72d1237040e18da9324a38b407288030fee59a46b980fb240e028c6ff81dd045656a20eecda703ba0ae48f0480381ca31fc6c787b310c22e4c4018dc4972710ac6138d2290075a246e085a308e5070eb4486c50d7a1c944d380530bb2176c0238b9301be348c051803501f635ccb448dc1177e369412e8da7038603ac6e683ff0462470c2018dbd096a200a5c9cbbf1b4a09746d389a72d12370463f8dcd07fe087c01e8053008e176c2ec8b931a46028c01a80f301f635cc0a08db49727369c0278d8f1b9a0ffc6d2821f007a025cb3196891b8205340a08dab1ae6478416a8db0934f37341ff8d591726348c06f89a7235205140a38dab30ba37028d4cbbf1b4a09746d3804f1b9a087c01e80470f464a7c8d496351b1d46a612e8da700a6176c2ec80a92b8200d46b980f31b6b611c180825f1b69269e5c98d2301be35646e683ff177e369410f803d00a6011c3208639324a1a6c6ff89a7235257046b9813b238146a64d38d231ab2363cad387b323521e9a5c9cd59172646a60a391a89727014c2ec85db008e028c01a80f31ab237345df8da50da2175495d80e51b5209746d381c31726570446e9305022a1f143fe94e923dd4c1615c94c91b625a2c3c4837897271b3c3688b9302194aee6e68bbf1b4a087c01e83ff2576495c43e842b2d1237146ac83ff1b82168c24b84fea577175402891eea3535a246e04e2d8d8a1af42778724977f2efc8d44c738c9218e4aad4ab995722e1a08dcb870bae046c21e91d918e65a242218e2d257616dc99952bb970e4adeac080892d121b1435e91a70e494ad62208e68a54f16d4bba5293887a159cbca4c738bae10f48ec84411b79046e5c385d5023631cc8f7d5651b7931ce5c38e5f18e606647184c739cbe39a41ff80d918e546c60c98197322946a6b448e858d8a1af43924e39827661323f0c511096e1f826c3c151037d32161f9965a97af0c5430e411b970e046c5eb8dc501b210aca448d2297af046c5eb8b86990739bc25a8d8698ef11dc2554bd787e203645eb8c73b22a06140ce81972d1256040478c732d263482639c03b009617542ed81eb1b3234c471a8e451bba027405b8147043e4ada5ebc19b033238e208dc3f101b2012c5c386390a76046c5eb99150302064c6ab98152b02011c2ea85db0bb201ec0478407006a07ac6d18d9d01e6364c0a38497043e1ea25ebcd8f172614ecc8a4b93831a36c208dc53b0c920f2432080c108b21b3c0b185371d0a046c29f854318e5046e74285a30a761b3c32481630a6e0f2432080c108b217542ed811b19063214af58b9317ae07bc0ed96891bc9046e74285a30a7619241e486410182116431c853d086e31dc04e85d50c72176c35e95eb0ea21d64c9a81ef033e37046d28d592bfe1efc3e4811b0e3a36aa8cfc7710b1d3a161f880d908da21743dd95f89cff196c36b92ec9ccb64b47424e5f8baa5592638c49718e131ee63d92b49c5b11047324e2382a2505a6f0c4051bc1382609387db1bfb21fc27e4cedab26180265ec6c50d9e015402c84e8994f329c67e8cbd0a7a33b26f8c6491bb318e42184cd58b365a5a63fc0531bb130ce94f95a6985b0694c954c298f8a1eec06a95c8984f092c04b80dd01692e1e2f08e2c891f03dc24749f7895e236a4f9c0d32c9926b607181b8903f013c10c87a28bc71ff440f833a893303d49a0448f82860452171d5c71c39035e2f182e306f6)) (q (ReplayFast.packedGroup 6 0x1542ad9195083609bc4a585612cc2254a137c9450ad6252a055d619129215ac4a0405b8b4e1fb2003c00700b63a62003c0071f52012c768804f1f1209ac7d6825d1f2a092c7c0960105a60e447cd405b9f52012c768804f1f1209ac7d6825d1f2a06644f64007809e3e24003820d2dee01444d7990f1341001e0278f8904de46947c0804b1da209747ca80ab000e016c55c824b1d323ea421681a50332067c7d88fb91ef63c4c2d39644957309bc0258ed1009e3e2413580ab0c6e268455c9863135d2ae60278051321d09be0558665009e3e247de804b1da209aca6b8fad04ba3e54347826e93db0e547bd426f93da0e0455a40ab80963b440278f89015603ac1378fbd0d362ae44b34b87872e3e6a55ccab90d1e3e52055c04b1da2013c7c48fb31b16362413380ab08a2033a55cc04f1f12012c12e8ed0956700e402595969553524412a4a9da4c647c4c104a97857a3d4a549c56d31852a0e32480c70766376253dc15f14f529fe06383b30bbe375453f82f91aed2a0606383b31cb129f63e8812694f703440df4a45aca6236a4d3c4b3024d18760358069112a18621e7c06700d6049c3eb8855079d18362888b2c8b7b509cb1a42e981ee47520e1c3f124ad046e1fa9256818f2e1cb448b87018e10ac0e185bd05d2070c08d821f1d0a0844111861d00d22f5c306461d8baa176c0f58dd68c1b1874175825d2ae235746938d771a8259348c395b28b7b08442ea85db03d64b6208dc2e903860844742811b0baa176cabe8d6f03d601b4034811b25b21874175831525523632174c1c31d0a2e1c063811b0baa5684ab292d90316187418a860d05d255f42de42e9ab424b6430e831500d2084410f82e91aee364c2d492c08c1b39d410f8de483872e1c0638d110236291473a80e30386183421595811a6a062c044808f1b3a58d43dc886508e61a34347828f1c191836522860d1cc2070c08d80e31cea56ac6b5803b298a2a020e1cb870baa5594742832d134e070c5228d350236038c6888a7b14fa3674ad7963494fb031c08d81912b49291608d85a914891f363e687a2948b046c07180c7170e34447428a450c1a29f453d811b02960cb45498a9703862a0c3d18073253e2194b1a8a9d1ad2062c6cd4a9d953a56040c58089011e11cc346868f051e365254ec43d1aae11cc220868f1a7a4d5c6b04a8394f6046c0a5832d038601cc4328a82952f10ac5c34a939a223a143068a7b0236052c01d87a715031fa45404a839a6611cc220868d0d1e347c69580eb04620a3a540c1b9023529f653d811b02960cb45c3842b01c65ba40e1c03b007a00e40e18d2094f70b9c5eb958c948b2e1c2ea95650236038cabe814b1a2239a402889a71a7200e4b3c49a7970e10ac063480381ee1ea23c3c68d051d183672f8b86801b00340fa42e98bae176cad092d91bc6083c25a83151aed070e69395a11a59035e1fe846d251e13e2063c11b170e561c6888ab9148a035c07180c7038635246a08ab3029600f410f807310ca2ae4ac08089080611cc236868d051e2a020e1c11b170e011c31c85db0bb2070c0a595ab027a361407d8055302a00d20e1c0c7023606cc17485cb0b862e1c55c8a4501ae038c7428d112b0e011c36286410c921b3c401860d25b2087c11180570c3a375c6499581062a0224201828f08b213a40e1460d970e2ae4522860d0096046cac396788d2f4fcc1c7460d807a1e1c4d381871b25031e08d80d701c62e1cac38d511cea052c0dc87e50f765604063840325690ba608d80d701c62e1c55c8a451a22561c174860d1aa239d46f48e110096052c01e821b2cf11836320863905d21a6c5c38ab9148a035c08d80e31a22561c02386490baa175c53d8a7d1926560420184590d2e2a0467d8cf5150618345498d471bc6110c5d994bb15392a4e22083cd1caa3522540c68f1a86110470546978baa175c6448c8b0c163232174cb87197e0ba45c38ab92b0202241478a930c72190434b864901ae2e1cac0840308b2011c649811b2b0e56acc8a818d0f06046c07197950b1e35344018d9e85d32e1c55c80d70236561c02386410c922a0464995810112100c147845905d2520a540c5d700aa015c02c8a81197a515c6858a53096a38c2174c7832f2a163c71f40d7970e011c02980d7240e028cc8a42e780a2013c6fb40d7970e011c72f80531926560404480d705ce2a5c08d8e8526662ae468882e91c9e2aa407d99152b56561ca42843d0fd92aa612e86c50d9e1b44086811d1bea2a3254bc0530d8a190432486cf2b824d542748c0085d3022436786d10c721af43c787592bd60a3c54682e9152664540c6810c9527192431c957e85d3190432582e9062a09d2173c0d71d0a2e1c72f933300a65604044804719262ae452286410d9e192c36885db0bb21dfc3c19915014600d4173855b0ee22a4c1478275153a187418a810d031a380c3478e449527046c5c38e5f266664541738771290a58cc2ad80530bb2176c02380a3006a561c06b87830efe56040448c93157229142ea8c7f023a03ec54985bd051e2a5c54e860b195a33742a08cf6953b046cac385d5196233d46708a9d1a012a5e2ea8de72af62eca549c5d7194e33346418e6285cf190432484552909035e08d933303661b1432486390b860b9c06b8b93086d0b9e5c38ab92b02046c72f93330f16) (q (ReplayFast.packedGroup 6 0x238c8b089cb003a01fc03e808101060a3c4d296c312fe02ac931989f133e0dfc4e6898493970074346897d136625fc1c092dd1cfe07cc4b249b3803a01fc03e8081010602ac97d9263133d25763378690929f26a4022c6631455010e4aa807f00fa020404189b303b6253c4ae82eb01561c0c97d804326120074040807f00fa020c055865d12761b7429d804524c62aaca0e8b1104720dfcc0740459276007447a98ef0f36513ca0e8a0a808724ec00e807f0086011402380830e661b8c3c48663145641a47998deb20ea0edc1da849b0226044483785ad0a1a12bc26484cd239241ac7c182912cae54d4904495d92aa26cc4a781db12761b742e6801d00fe010402380810692272c332977d13a628244ae89dd31862f144f84a098082011cbbe895d13a615b44ee49cb927600743968043008a011c504494f936625540ed89cb12761b742e6801d0e5a01fc03e8043008a011c0408083129e02ac1a489eb14131bd419788191e5a124c82c494f83b624ec36e801d129e27ac1c0947511964584409494f9276253ca278aaf003a52f4553926331de5ddc50449cd84860e1ca0c494f83b624ec36e801d00fe01f4040808311d2238c40a916128ea253a4e5c93b003a1d6c03e8043008a011c040868d050a0a3c82a904d20963cac24f849b20a2413c3a585b90f1d26ce4d989cd138f15644dbc041008e10ba4d9c9550cba24ec36e801d0082011c9d188e322c22a244e589c713661bd41c093970cee5df44db49c7803a01fc03e8081010602ac97d9263138d2a2649d86dd2746238c8b088eb114a0074a9696c3138e52f44d949558be22552542c66f2419299e1c18a8494c74f7c963916c94a3011c54f9347155d2936023899d268e2692502c04d1c712786337920d23fe5b0a4bac6ff0e3d25b62ad98aa92cb2694989899e92bb010402384150a9e573a4a7c9eb015652f49318aa6929319bc32b9548928319ac0208047082a153421c493384f2478c139492b809a4d7a489c1db309d2406a1182ad24760834386917e918f173495746eb8cae1d1200ec9751276007437588c7261e24aa463c6fd0f06231c9fa892a918f1a245d98771125601f404082432db11bae344801d118e1e0c4808933122625042a1986306f6603437549418efe25b2499d6f712271614499846312c924063449139129d231e1a5807f00fa1a2400e9139037e1bf404188df26a25e1c3bc92f10a1a0dec46389011512278452886d92f0924064b689231282150c8d048c780fe0204371837706921c8a00ec01b0032231c987817d00fe01f400e8595037e49ec29d93510ab6237c48086d90e86238c91e9193129211e428a8633122624aa480c8c7261e01fc03e801d0b2a06fc00d801902fa49ec2ac896c803b231c00e895d261e237c02386d91202298c53689dd14065aec9a38a4d13265e245334901929e1bf4344877906f64c3c46f96bb12561504375c9232342250200ec8c7261e237c37e87350036007c3758a6313ba280cb5d848d149a007423b8a710db2188a375c8c726a2156c98788df0dfa24044ae401d803600743718aa30dd64ba24aed30f11be1bf439a801b003a007c4a7896d2d761b8c55186eb091a4ba2480c4790db2150432b97ff2a82238c91e91930a2a18cc4808913a4d2248a480ca05259227e2463c785129e1e0c4b287830efe2f94499807f00fa1e1437e86890102020c463855b0156618c9fa932d129211e42ae896d124624ac4a086d9312a0a6c8f688e927aa2572463c94912da14f423c807f00fa06fcc4a86570e7e23ac47197cd118e203491e85150c6618ac050840d1202195c03e8037008e0204489828f050a5494906988d2d9e087c1ff80b70f66211c3d3977f036a3fea5f2c045008e309c5f28bfb184f157c4a44bfb92da1b6432b954112912f965368aaf0db2630cc4e8a9b0ca650025edc663178b156451548e78486239a1b9c37325fd2f060a48f46977f5cdc25e4bbd8e0e51b25ddc3cd23d1281e5038b9b14152ee64f28b9b13e12ece03e8019175716140674b9d8db2273e32f89ce94bf0f9c2764a2b8f12617a50dc041008e5df42b2856f1432630450d4a13a5be502a137ca5f0082011cbbe826f142629342b398c114a117c633485f092370a3c139426f84de15ac2b48a2a84df09bc52f45f18dca17c2137c56d142502ae13780910ab65bdc0559619173a2eac4a085651236253a5d5c41b2f6625b4933894f2476257433986f122ea45e449d8bab311e24aa5d5d079070e0d849ee4835a4ae20d25cec9330ace253c2b7952b12812ae638786e7054a5c6a48dc041008e63d2055c91b0ab65bdc1378091157225240558041008e58642b68933173a24ac12194232a4206442174b9d927648ec4ae86730de227b44b64b938cae48aa4f6c37f1725246e2ad96f704de02444a480ab2c3215b4499826f01225ddc4a4855b24765bdcb0c893b12ba24ac23c89ed12352e6e374983a92370dfc48d483390665a6a55cc26f012225241c3837b04de02442ad96f7157215b449580ab126648ec4ae893b08f227b448dc6f10d6e0a5448d4b938a8247e48f894029573156cb7b897493db1b8448dd2db123509be2ad96f704de58624d7c05700a6193c322827c84df09bc4d78945928a15bc49b49af80b201542ad870f09da120c4d0c9370ada252a137c05900a6) (ReplayFast.packedGroup 6 0x14007892297670c549bb41c381c6070a5cdc13b01ea12dc55bc8552b3d253e2ce894e955f40841c990e495571e6c8b882952982189c1a74aa78de6602a551c32b0646041cb5e4a9f803205e4aa196c6953719ac8dc4a978dc647f23acc6e30eb12a5602c8053134129c61ba8ef8946b28d429f853d148128d651a854314e5247e0298059123e2686208965e92f34d1c55b491f92f224dc4a98a95123e268420a802700f61994a234a678d721afc274491f926e254c2b38a67152e016448f86db127e150c538859108c625a4c04896124c623d43cd9365122d299e49b8a9b152e17544a989a10ace24bc49f85430db229c448b85910cbe299c55c89269537268420a817923552a5e4a9893712e24e043c48a9588c625a2544c18d2ec926862c78a891342254a549c07700ea06fa4d0c94b134224dc538853d127d2a262c78a9114f228bc2af8a710a7a2922538c05900a63c0a536d35308ae59c4a654a69b12a47c4c394a5b8472636c3a04a5586321b52229c45308961942172c6e705c9294626693c8949b1c6438994fa948f03a48d344df82a6577ca54812f026a137ca7d4a2b8cca5532512c43d25265e542af8b52943f10441314a1b87ea26723e6c0390f991fde06a87f690ab1f0442a9664943300e406f87a4941708bc16b954f29b1281e1fb803f01c605243d143b98746127c1dc4a038072034c3cc49f982b6048437394d9080e1c54b3983a905b527c60af85b50a1a1c54a4b84c305b527ae1a0947293cf5f8c2c649e58e061c924eec56f1675276e06d963493a70fdc1ff9134939700ec01c8e8a938f0cfc37382ad2a0a52fcb4797408e5302a4394469999720a544db82391972076c32e89c71396205c406824f2d4209fc66086630cfe1a624e5c29519721b7c15c82bf28ea0cb460b86e30e0652f439087893209271e65c865d1986291ca608239052a076c36f865d11d623a447192cb101a20548c9916d049e62cc70a82c306aa0fec1108145100526de36f823914264b8c1c88db8936726cc8158391202926ce1cb90ee93530fe41dc49a596ba2be41c18b0c933f054c9c29860933b00f4a164997830a060c0a88103025e388c05480e920f2033c8bc817c9327050409344ad848a033405844a5895a1a9c252498f8c4a1d124c3c35d02060caa4c2c24304e925fe3c6869e92fb0064942872092cb1a14b7796012959255633094aa929f051c25984fd258a236a08cc4d1023200c41f4494185ea56ca49dc6d90a824d9c75b4923807e0fdc9c147538c6e1de233cc64f086917c615e8fe489231bf43c292c886e71b7c9fc4305952e438a181c30b0daa0b1c98d426fa55606e2041c37500ff198c371807e81030af47a0407f8f121d4a021c6f3008501f637985652a91011e33c9666808715943af40418db215b4aa0401f8526231a00ec8c123e25ffa00dc4d10a190066021801925b624ec00e801b0dba1b645dc801f140e0dcc1538a51319e0cb401b401f8032007496d8bb92ff219bc33b8a510be219ac50f8a9b0f124b4a00dc0430032007c14882a7138e006c00c92db127600744f88a0b254a5fe4c70866f0cee19cc52d8aaf144a4c8c555401f8086006c00c86e712760074bda801f0dea0e049808377141608e435597f9053647ac33998e108f22aac52d93e914e100de1c0828522c65b0a00fc01925b60ddc4f8401b8036006496d89228037006c9d188e322c2197c00c801d0dea0e04ba396850ec65e44976855b249219dc00f8037054e2c4499189f8806f120c38086e72f6a5c6c32497c0803f007437a83812e8e5a1400d93a311c645843b19249006e1d6c50d826e803700dc32f801925b61b9c00e801b003e277437a83812e8e5a14bc892ed140629b433b8a690e720a9c50c85d70dfe1b54991848c806f4e8c2f888e3247a197c00c92db12760074bd185412f5a00dc4f28a55143e0e04b4292ed15364c8c54a4037927615049d188e3247a0074bd697a311d6229400c92db006e276c4e9804113d654b493889e68083006496d893b0a8248f400e97ad13a60104023977c806f24ec2a0801d2f4611e49d188ef0f3e238c91e88e9103a21a432f8019057200dc37a8381272e543cc3692ed0c560a4428d98cf065a0e641cd8283050255bc25584a7076e052c182804d0921010e00c92db127600744bf8381008626a436c9685149a269403e8e7f0cfe264c4cf8a932f46599c4c383e3131d01f600c801d25b625fc02189a912761b64bd297611309010e00e801925b625fc37a893b0e762e6c1b9899d130a173436e829b0086253c4d296c311ea5b2c4a08992808700641b9898525b625fc515893b1736267436e801d2322155c4cb40199276007439689550b9a1b7402189b7139625f44d4801912fe1bd41c082930aa2264c23c96cb060623d40f996c3244a259200cc04312fa24ec4aa86dd003a01fc03e80190102020c05589b3051e269454f898506fe0a54c4f98e111ea263c8b8834f046a2a244cf8685041a48ec06782769513020403f807d010602ac02189b3134a007454f898506fe627c47a8955139626a44db893b0dba17343788a88953f010c4e59777135126ce02189cb135226dc49d89550dba173400e89b325f623d44cf86f1151250744c24a8992fa0a54b658a2b8aa2264a504d1630ec9272e4aa8043136e14ec9d588e9103a)))) (q (q (ReplayFast.packedGroup 6 0x19945009611082228c6c6280c6940326fc2b0898b06ea11e429d8c95283a5e7437a8c2a937f1584c4f923911960dd44df49ff91f6262c588989f24721d8c46586f313fa275e97d8bfe937b262c588989f1196275a4d1c35711f626f44d149d798d64bec60449bd8ac2627c91c87630eca232c379861f137a275c4ff8c4f187248ec60449ff80fe27f661b8c07247631324ebc9bf20f201fc57f49bf8bae1ce4a0e8243181e584461749a38ac223ec4c5835716221ce44d1861f0cde19dc5b3807f137a2ab464a82431c1e58424dec5612f9926eea0e8c2a934715843b2498b8ce6637a1abc56111f620c41ab856111f61d924c1c2390cde0a14be296ce92ff5cc42b68b6a921f156cb7b890e92b7461cb11494784524b3a48cc70d0d0618246fa490f8ac215745b5890f24762d1a487c55f0ac22ca2486c6df03b660e4c8c8e15072a5ebc409490b8cc21a6a484c0bd1bd5240e20983b091531c4472f4723807200ec7b2842b1d25144e01c803d007e00ec7988e8d08563cba254c23904a5000e73784a90006144c6a48a990cb61b5c71688a910da260c51e45e78ce64bca289c6e50a261c8c2f3937f0f1a4d8c4bf88d90e4d1c8e4848e751205144e28185e70f1a255428998c91212243cbd1890a8bcf28f473a89a28a27142428585550f1a25fc928822d299602fc04840038006256a162c6fd0e45000e486866d007a00ec00186db298638c447488e3147220548b086e5058a51d419689d70e06279439085030f0a28c49798a42823b00e401e82850499000e48689090cae00e401e89bb0dce24642f38285147209343348809101a23ac3a2853b26fe6054376811d0a2627f41b88171195a000c46c81aa8a27464c32b872b0472296c28994e29233262c486c6d90a8238fc9c897fe8c5b08bc1a444a9927239bc25489470db200fc01d862d280623a4434973318ee11d448c98d1066e297452596bb14e918b636c803f0076243463b88690c59243636c940311d221a4b998475137a243452589bf0e020dc46a049bd860e5eec4de49478db218b401e803b1c712466500952b13fd18b647494028953251c4ad862d125214ec48c86f10ce60dfc91288f711ea23f443491710f361e7c8af84a90d521b641a78239131512a60b196810ab64ec4c68837f2f2234cc2548e990f1a268a254c03f007613bc254898a9d3353c4196839b0366172a48cc93912e60cdc47fc57926a118b647f8ded02f23a6448c89110db200e401e803f0076197ca2788eb11d220344348815049a094c16182c50c5a1ad4357832d072212a4bc884ef066e53c49da4e99807a262c4dd86db22de23a440a942328ea275a52ed52b2fbe297273ac6d90a8238fc9c894289cdf154c4b54e6987025e72451c4111a0d179e2f388a32a59179e32a85e69cc70e049124e61b046597a72fc0ff2dcd266e43884772e920bfc26049838a8238fa4bdc03d007625ec4cd89830dbe0a54bf68e548bcf00f401f860b0bcd395601e803f0dbe17a271fc4792e6538ee161930d04a538e643488152e661ad41614e318cb64c549638e2d807a00fc36b85e89c230be4b9b4019803256c2707c01924bd324e00c8c929c1b006471d4e0b80325962701c019230937fe00c96c69bef00649db4df580324e926f6c0192aed37ae00c9810849300641244de980325c526f3c0192d5d379600c97da9bc70064b914dd980325d626ebc0192f05375600c92549b9b0064b5943e180320f82376c0190dd905ee00c817a9b8b0064b554dbd80325ac26dac019242936a600c96869b4f0064b04420b8032082a6d2c0192c81368e00c92849b3f00648534d9d803255626aac0191aa9366e00c95429b2b0064a254d938032507a6c7c0192671363600c933a9b13006499e4d8580324cd26bdc019241d35de00c8f5e9adf00649614d6b80324a7246cc01911b135a600c92789ac300648ad4d5d8032496a6abc0192459354600c92109a9b00649034d4b803246d201ac0190069024600c809086cb05fc0c18d4b01e203a4a09867f1a9a0e3c1b2918d04ee46fcc1b91a49a9b352c078869f8f061a7a6a5c6e71a961e0c92786fd0e421c7c2da91a69a97060ca09838f1972469c6a4c78d3085350e75a824b20c9350600c925f196d34fe39a97c89a7b19d4905981c91a3173436f829311a134e636786c70d9a1afcbfa4d358c4e18b4c5387469a67629cc6e4d2d8e02616a310c72b0c41070e02881c2929f0ff44a74d2b8e5e4e8252dc65f14b5335606d8cd4990b01446424d27854e4fb2690c6d32395332e2ca8cca9a3f1b74c614d138db66012688c6d92a81343636c989c9a171974b504a1b80a2286a683c7392765284e11c8a129a03196cb4f4cfb8db6385267bc75b252533d62ed98f299d71604a9b4ce78db24ee266ec6e723592ee609d8bb8895b10742564119880a0462480c38712013336109948a977b160c5de4cbf8bb2635265ec4852ff5117e2c2845e99770ac4bae433d8dce0cf265cc6e7278132de37393ae99631b9caf24cad8dce5432646c6e72a2d0b8637382e0800f01340034c898b06640235dc6bb0d7a1afc35c82da9907199434d4c7f8db2543a63cc72f27c131ceac091b698e31b7cac84c278cb2549260bd73b2e3d2fee1c096b8815f19240574be58dce54a25e2d6030b425cf25dcc0f50229248eb2587b3016e) (q (ReplayFast.packedGroup 6 0x1cd450b85611451186e2718e7d1ba61cd439985951b96399c2d380e31cf23ec438e8e2102923a0411286c30c361e96346878e8d8700ec01c8d6d034234da30dc3f100a21e9494688950882186c6a785f704ba37ea271c64d0c86115473e86cd0d8616542718cd31b9616a47394e7d9cfa1cdc39a85951a8239f42ca8fb31f2239cc2d18e79033a51827d9cfb30c9a18ec2184fb38c9a18ec0cd84349f23057cb244e7d9cfa3e442ca92750e66165439a878f0c8618ec34d4fb18e6a190c31d87330d361e3a7d6c63b25313e6e0938f898fa64a7cb1b4e7daf1a3e2473e4f918d9a1b0c0a8815f09cd3e262cc8e829847316c1be8c229ba7374c2d08e829f070fdcb3b4a5594aa04ba6e1cdcb0b3a370a7c0cf811f06088c10a90849f073e0483b8219213d3e0610b8225044241fa7bdd087042a428277bc3112fe534e626b8d3888bb089477b43d5896a1fec22e83d49bb30ab46ec4f65a13a1a3c87d4ecb856a348252ac4c714a9275e76584411f21004e95f849b0016004c4eb4b9b87e210fc5cd40b5b0f602d27afc1450f513d4e1d88da49e933bbc22090ca9e8f44fc221843f1df93cd62ac877f26b13cce76384411ec13cc61fb89229a87350c8584dff9e923b1c78d8f151e6a04fc6ff4f2f8d0e161cc5647a184724b843d08c2693ff27fcbd44f2d8472197cc72834e9e571584c5586f511a223d2789c78331151c3637385d70e1a5452414c23910510b3637382cc9da315943b1400187ee037c236886110be211c94f8001016d3a661f8961a9d2707240f44a3981f20ff451c4e8b844a00ec0a294c49ceb051c0a5814d1e3d39be324864108b11f0e22095f90f860f4271fc0a9015a09e271cd4fb2a8927f60af850c930f41e4a1182ad04860e34384868906460cac13a827d130e054c07589fd26a92a9e14a86db154d38c634296ee9c5b4a041cd813d029612f2600c68b180138560e6820e9c1f4cfc64b83e897970a5414d8bca98331bd437886f31831383607580909c130bd413d4dff85f209ea6a0cce71a822d726fac0df01c63a2a6dcc05500ae0c8244cc8990b55332e3418cca8397072c0f74c958b2a32526c9c6dd0dc22fda6a0d7d11691229e1b988a722d933b612e908c99d73f4c3478fe28d332f7c5d186991891339e6738b530aba2d1a673c5650ac22cea66cc63f0c6e4a1a66bc60b1b71332e37f9848993f31f45948b5d0ac62d1a63ed5750ace159458d4c7b98fa31ea64bc03100660ada64accf70ac22c7263dcc7b1996339263bc5df07f65142635cc0b05262f5239ec6250d4e1cf428a4c4f8db65e92626c20d297d30de15481ea985f1b9c19f872098570a541a74c1b883e3832609c3892621303e017848c981b02141a44c09854a0cfc17249b7852a26da5ffc60b28152e860c58cb895330e0437a829b17f651fc471874494eb1b8414a98e094bb1a141218387041a508c48096d3015209f252dc295118d292e1d483c6948703a4ae94a3d82820fcc25a84fc947305047044919890645d42c0891919d528063bf92d693ff18ac31497ea93fb58cc09849d7a9aa58f24dfc0f902d526f60bc8dfe8ebb015c0e38dbc8ddf175437286d48a33508c37886ef02f22d3428c8b690d5b0dd48be45198de22ccc0b186f316821a8c3568ce70a8223d43a189bb11c62d5c91e85190a061554470851b0ab62c8c2049833277a29b2377c6f30de20ab4377837b24de1d743718b4106ea364a3aec75d0de2508c56786f116d21a8c9d188e3247a058c0bc8b4d26e62cca4ddc56100fe1d8c3b288892829269e15282e09347056cb24498b899a5a3a47dc0f9134d1d9e0698cec8e9f1bd403f88890ac21cb429e84790a2a18ac317876730d623d203fc56111f61d8c2b088fb00fe1d921abc6e50e4101fe2b088fb313e0d5c03f86f515fe158447d898b313e0d5c03f8b670cee1bcc4eb435791f623b42b0853f282101fe47d85610eca0d5c03f88fb0ac219dc3b188cb0de627fa30fc6e70e410d5e1ab807f0ac223ec4c588cb18550d5e2b088fb24720d5c03f856111f6262c97d8c9486af0d5c175807f11f6158430f941b1835187e1ab807f0ac223ec66b876286af01fc2b088fb13164c8c5b4407f808a0d5c30f807f0e9e1d2c2b088fb131620c4a31954d325d0d5e1ab856111f6268a03fc61f06ae158447d807f1347262cc4f8b6724721d8c4658c750de6304c91d8c9e8c3f14ec2b088fb313e23b44d189bb137a48e43b187650d46187c3a389ff137e325a4dec56111f6506a4ddc56111f6232a4d1c56111f61d9429d88fb11da158430f89a3281e1d8a4d1c56111f6262c5b443578a76158447d898b11da11e44d189fd24721d8c3b288cb0de618ac28a835713fe26ecc6c89bc93ff306c99192fb181d0d5e4fe835700fd27f647d8561313e262c5b392390ec6232c3798aff13af2d0c91d8b24937f30bc91d8cd8934761a430f8ba086af275c21e88ed28e20d5c0b1856111f6262c41894630ec6232c37989fd134615844c589bf284630ac3a5985093fb10f42b0989f13162d9c4df89fc93af23b4a38856111f6627c41889d713fe518ca0249ff8ac2262cc4f89bf16cd275e476947106ae058c2b088fb131620c4a3192390ec6232c37989a3137e508c60649a393ae2c421abc56111f623b41ab89a328e227fc39c8561313e262c12189bf16ce) (ReplayFast.packedGroup 6 0x3a942318f3b164e150c58c45f19ba63df47c385f11b423fe2853c4170161427e6a68278a12f2be4843c46315e140be8d28e1505c9407e897839321ed0b7e16f91bc9d9f3b3c80f4e719d4a40bc7384c3781d209e42ff864f278d0b7e61b82de821b1b44367810ca10b03ecc094fe59b963f948025077807641da841ce1505c141f68cc97749c233e4c6d6909b1c2241f279ecf3d20ed41fe8dd90779ba63df424cc04d093140b6bba81b09ff71a04382970929ae587c135845a9a4b013469244e39ba63f9c271849f205a1a3c7fd4f7780a201347bb50759f023d4c3d34ead807e00e47565071880e0ea4b39506f87e20ffc864506bad5a404a4fbc15513ed4126a838c17072a43a279dcf3b1fcd3ece92b87eb072e06e42d08f649e4f3c9c7d99049043e427a834c46108d22c7a7fbc60f0c262d7a7c5c1551fed3d0e7a186d10c825b141ae98629e871cd436a8fbd06c25b94c3145d98bb219247c54f399e720e5c7a14e71a03a166480d4e6f9ce239ba831cafd0c162bea82fc2291c293de67bc90e29fef1cd409893c90e1253ea767c68f1fed36fe6df8ece87d710141f54d6d82aa35b282ed05d07220e5c813505da16e0e4c8015059846609d40e481eea00340043824021ac2600840be50538d1209da827cd5708b1412e8259097057a3ce2182c30520c541361c49430a0031324a6b4f9d83960b643774f999f32437418090829e773ceca834f458722400279dc68f1f393c8679d8f209b873d146e145f19e3a17c47fa502f8b42169c88e48038286200a815d47b045a4e4c36a4ff180563fc2814c66723113a4601d803f00723a42692c0511a493b3e7678f0d027e3c7a6e5cdcb1f3b0e541cb90ec9f170fa4c434f279f663c9a75dc13d02923e2c3478f9c9d5b3aec7564e7381ca39ca746c03b007a00e47465013805a45ea805c5a10b4e452a800c68f2051274e1f889d29d3f3a7c10e822520e1284e56b8afd15de2afc57d860b14253fc6017817c9a9b18fcc5d410d821a3532707c5d92e49230e0c688c28ed71cd413a97090ed6383a3f8c0e3009a04f43f896389fd70a145654f7d9ee21a3c7be4fe7a0021a3c81e4329827e1fc41948fea89c7138c6e94ec9809a3b227f2c68f2e1e3e1a271d1bb238e138a7a9c04d1ea5230e79d88c29fc7371c1cb839521b93d161cb83951e8936fe0a18dbe9f7b1cd43b583590da93ece111821b04423e6c82f4ebb8d1e3aea793cf9b1e4d072e0e581ef0bb61b527cdc2112ace3e027c7c3f707fe42fa793c21d044a414a6e9cf1d0d1e3c9a271c4e30d1e374a7c3cff50d1e404a7bcd70f215d3dd61fa86429ee71e9c04a94ce9ea701440278f869d93013c0258ec89d3f417410f90f69c0b19b47024e9b80ae08a40484e959d2a3a7c7438e9a9e7b46ec1ff83f12c1640ba79dd009057a3f9a6c3c0e91b0d3cde36395f49e67505c7e94f178b4216a4867461b8c3605f2491d63d12461ecc30a884707812f0673a8bc09e23037c0718ea29e1f3dd48058e111fe13b3e0a2814302763dca706c0531c193b0e7e989db1d5d1d9ebb887669d4b2b2c5ad8b0d16aa38a457c4e978dae612a747d1b328913a1e17c833a9d030ffc1f891409cfb3a3c7578e971d4a1c747088ea69cf33bbcb498eae9ce7038c06f8e9c9ccf3b64b498e9c9c83038c06f80d91d0d370e6e18f369c4314442a24dff9e6637fa6fdcf6f1da657e47da4c2f8e0630ba6e9d0051ee20ffc5024dcf88ba1efa6e5d09f072642e26e3cf8b07263e3a6e1c3931e7536fe0a4813d1e1d36ee2d385a121a536ce02980e7012136b678b8f3d1d86528479f4da185ea5cda0ddc1bb037a02424d5c6570cb226aa6c8d3150dae51926c5c0532bba113c7a943e185520aac6d283b107be0f842c546098d0a1822514c143145135d602c8403012135b639a81310ed653ea6adc5a70b52451253ec05714f9353e46f93c89a6f092c5664d2580963b3a094c0f50251334e1fd8642816b025405a4a7d9b4a00d40e391ae9453051c09d8f78942f04f40a58f10940f0094048411b80a2046a4fbc10302651b0ea7581308c9b1f1c503461b815a09da271cf27140a3df200dc01b0b42186c00d84e31cfa374c2ca8d6d01c616a42d38e731cf210140ad818b0d8606846d0850d1a6e1c742688e811c42276c003814908ba1eca30dc01b1cfa374c30d85a10b521c74739461b8036186c2d08e208c371cdc39a85950c36350430d801b028600ec271859501c616a42d38e731cf2101472081a5032234dc6d096370f6614340aa8e81000e117230dc01b09c612bc2d085a90b4e39cc73c84d11b16390407a8143034a064469b8f9b1b41006e2718e7d1ba616546e58dc30b32371c00d8a290c35006e20281390c9a006c6ba464d827e1c746d6461b880a372c30d8d7509a20554286461b9b76101430d864d07fe373a326c04d0c86356c0d0818b0a1a34946c884af29ba03e453e4643809a00ec3cc87d113ee143230dc04d1b761cd4399815b1ab600ec2838dcf19a60ffc21e87a52519138e73e861b09c616842cc8dc689c7138c326864308aa1cdc2ca87350c3631ec2578e7d1ba616846df843f142e28a46dd8d4f0e3a36b40a28d5b034636ca6ddc71d1b9e08946d64d4f887e0fc402885a123461e8c3cc929f109e02dca4a8d25085636ea514c0df1a4a06946d94a178e6e))) (q (ReplayFast.packedGroup 6 0x73c2bf8717145a1a34a69828f0e3a63f418295fb0ed21dc42c286870e6a083c0c78499089e02a4382801902fa4b94b448e588933073c2bf83050e2e28b434694d3051e1da43b885850d0e1cd473792e523e638fc0be420f839e15fc38b8a2d0d1a534c147871d31fa0c14afd87690ee2161434387350932113c0548705003205f475892e480331cd400c8171209a090c13a820f1c2a42fa24cc4110d1a0a3c3b487710b0a1a1c39a8e6f08b24b942028433014a47cc0be4305839e15fc38b8a2d0d1a534c14797750e3a1da439a8411060a583c31c9689317a64aa182c1cf0afe1dc43bf868d0e3a28b4bba94d3051e1c5c2f8853b139610ac0d28f3d2e7245640f885131e4e0c147678499036e2b8a4e5c1cf0afe28b4bba868d29a60a3c73987350d0e1dc438e87170be235b422787051b7e10444e58dc31b961a3c1ff8dc71b42184430a8f8116be5ce41338fca9b43013401d87a30f321f1c3e88bb92b660cbc75388ab1f91272e7398dbf13963ddc7c38f45200a3f0c74e845d0f6658d26b6c53b29a610f47378d6d034e10ac2138f3d1d26144c7938da128b612666df8fe51b863f8c34783ff209612626d0d45b1d2135b60d28d6d1b961a3c1ff8dc71b420e4c1128fcd11563aaa6d0cea72d263b9a6b6ce6719273d147c345f1839e15fc38b8a2d0d1a534c14797750efe1c743b487710b0a10f439a8c93089e17c4758960e8be336fc3828f3b172e30b465382851ba617c48028ff91fea3dc47fe85f705ea3fbcb9b82b92c01324e0e7857f145a5dd438b868d29a60a3c3bf871d0ee2161421e8e6f1f1636fc79d945b172e0a146168ff91fea3dc476c8e091f8530b66e585a72e5528b63c291988b7316e428684112f71001e73e8f8f0fda168400387cd1fa11c8e7c08dbf1b41186e21794db0822101c63983a508a90ca63358436839f1e140e742e18cd217b4b9c8e9308490b7e373837885a30a1456241cf8c365a3c30d89a305be534c30d89a30e2e1dfc38881cf0e6a0b840c9819f034237c46a697392d02397c51682d127fa39c2170cc9329a663f48cc861b02b602441f68e0b13461c5c38e87110d1a0a3c0e7873505c206fc067826b0052024c09082b9216e5ce4b40842f05a2068c7a98f811ce63ab41948ebb1f6641d4bdb8ea886533d4c7c090091efa04fc194907510461ecc05b8e9485c3324c3b794d331fa466430d815b01224e344d187170e3a1c44346828f039e1cd485b97392d0219e42178e5f05a2068c9fe82e11c2a09da30dc7170e3a1c44346919929a60a3cc7e81cf0e6a1c8c649876f2eea57ec6169485031e06340528ecf1ada41acb0f861b2b164b940be8a7d0eba3c9c6928dac8c37186c13b82411b7936b6a2d8dbf1ef23ce434783ff007636ecb3c4c2da3321c8c64997750ede1c5c3bf871d0e221a34a69828f31fa073c39a9355185a06c42a78d6d015e404c7fd96f70c363854ac586d525ca123230dc2770c36192c9724d6d8716324a616c19106ba0de4217906b2d12101c1e392e5213e1bb2391d1990d1a534c14787170e3a324c83e8dad0e4635b4b448c2d1cb11c8e6d6853b039e1c4438b877f19260dec391842b1d913a46a2c8dbf1e4241fa391c71d039e1c443bf8c930ede41f46d691990e6a1c8c99880cf04d24fd4135802d01263f2cb0f94d30d1a466414781a706f20ae47484723839e1c7438887170efe324c3b7907d1b5a14ec1bd87231d935ce4b7b93f5212e3a942318ec88cf318fc33c4ec9964e2c6458d91a116091c8e0d3853b23321a34a69828f0e6a108c7e5835b06f20ae41328ec91f0239cc6df90691b423b5434787231f653b567648e7d0f9a1d9c76a4e919d223d4c7c08e731b7e36844e98fb320ea5edc73e4fcbad124f426d6cc930e2e36b46b68eb1ad1237c26d6c1cf0e3a1c4438b877f19261dbc83e8eb1290a36b4b9c8fca89c7516c2714fcba3321a34a69828f28b6138cb7b93f51d4a38467088dba9b5b466434694d3051e1cd43ad9689084a06ac1ad8379057209947c08dbf28b641a483b8dad1fd63846347900a9b5b3b246d68fcb1c2141de83b8dd2a13f10bc0168417226d40b679d8dc31f97169c01d96789d634664bba81a8992761bc0e7c5b31926073c4d182df8316061c21741cf8b6642bc2d981cf0e3a4664a6998fd1d620b7c65691bd205a0aa44844eb18b66466434694d3051e324c9aa87710eda0634bbd4bc38b4e2f0a0e7c5b3215e16cc3bf8c930e3a1c5c758837923325dd49aa868d29a60a3c816876d0ee2427c1bc96050eda1da43b887352d1222ec21292e50daa3a4c0e782b705d60c147678f392e6e3f8a182c37920961a3c1824eb182f2162a649c5b30e2e1c743b687690ee21cd4649815b134614349c690b7115203fc7588133297e59549fe819f034610ba758d5050d1a46644d190b702b614349bf83ed29a6382c14790b90342065c0d1854f1ce60b441708e151f023d4c7f2868f1d9e3aec75887cd1f950b4607f82d103d642fe36a8033091942e6a8289a323321a34a69828f085e35340cf908384ea5b8c84150b79be2068472c4c938b66324c857c54f0b153cf621581a527ca0b7a6d0ce7313963cf22f8cf871e8a17c2649c5b30ee21da438e87170efe41f48cc868d29a60a3cc7e8735035206ac05e858b2762324c3698d9b0916583c19283790dda) (q (ReplayFast.packedGroup 6 0x840c380270042062c07e815b0242008c05cc9a3085d008e37e85790a1210bc84f8eb1117632dc0be4021804e581400387350dfa02e42ca85790afe16d4284850b0d7a0294a428775202605f40c6961f005e03cc08581090dde5bc40118cad017e00840f78211060602940be802f031a32b40f7945900420844a428e66860751646df8d25031a46ec79488c3022a1f2c92b80d91db5008e011871b06051af605c85090b5a15e437e80270e6a1dcc38d87751d621af23bac007261d1dce34480b90b6a16b40d88027017215e4b52835d202616b43b986e52de210ba3b9c0b90b5a16d40d88007323e02e401385792d4a0d7428485ad0dfa1cd435ed2e5213e05f224cc1610a19035606a80db1d11107617c8fb487d70d84509436d8a565b3205cc0270172063ca69848f004e02e4052907d0dfa001c39a868d1d620fac295841d29a663f439092e506da058401a931f0a190fae8cc94d3017241f437e8027000e1a342c597e107d6107638d88b5031a416a1f5c6870dfa1cd43b94303a5ca35b4732420f8dfa0faa05cd07d0dfa009cb0280070e6a123c05c877529a6466418181b10a46162c987901309321af437386e50e3636fc107825f2ba609ac20e8e73139610a40f88f811ea6274c6a191c0841f1b943738459080a4594a58825b23ae350c5668dbb041d0c0e0c8835d086e10bc758866b11760de4373830294270b1c1bc4773a61e1262181c3030e41126639080af02c2382c22c825f30f2399497243eb8d121de21b6c7210daa0584a7740b9afc21de429194ca804f02e42bc857f0b6a16b424c8e9d0ee6001c39a8509004e52147588eab1d59009e00380271d6214240ad87350e0a0f9401883ad02421b9c6d0402787d635bc13f968f00061cd4758850902b61654003868d1d563ab4077819f1d36009c147872104221b043738cb1064e35341b68a131d76399e6928e811cce5d4a75dd0151efe0be47f94ead885e06b41e3871100625b9a6b7d68f07d63494a2d8d6e9d530ea42464d6f80061cd475885092d1e165400380191d52067c05f8eab004e3ab47fb8f78804f1c6ca4b82db1cbe12341a280271add3ab60ad87211d761b9cb3c96e70422584a755c6e50cd252ac07f94d90e413aa600c8ceb035a272c38893191cbe1c6c75d4e9d8e4602e266bcac915c22c2c5a58cd71699187e7ce96728933001c05c85b50b5a12642a986fd0d1a06ac74e8a2d2d16187a74ec0b90b5a16d42bf84990aa61654a42945b000e4c3c73782b91d393a9e5648d1115853a7667580192ade1da273ed689084939e6217866b270210dc20983c6893302e42d685b50351123e20a93c481731bf48cc94d3000e1cd43469775261e237c344877926ea02e41478e65091e058438d80190a1a382c9bf8ea50932153c2d385d88933162c24c89a1060a09a421385d8891f001ca6991990d1a0a3c37e930f2eea4dd482d861f06f102e600386fd0d121de446f91992eea534c73e854f0b1639e40b0871b0a1a382c1a4937f13420ae412f826b003233ac4e589db012e1ecc3e4848f0ed222cc5059065211a350c05c4e79a3325dd473e854f0b1614ec00393750dfa1a243bc837b11be4f2498794d30d1a0a3c7398e79089e09ac7a9801919d6272c7c08ebb1d021f3273cc43d1cf20a145628ad3158e2afc8d08ac09d2f0cbc3e4848e9d2b460421797650912101c9dd4e3f9c7e436a748d0d5200e3f4c2d3956e9d1f1be4310c6d90c4139f621789a3035139c62d3911e9b131af436886cf1b1139be1bc81aa9ccf04f40a48f9e9cb33f043478f969c7f42042fb90ca9c13067c21747558c6e1d526ddc68f224536d6770844120f536b610b908a9b431c8407f82da9adb03bc4be4a2da8560de24e5ceaf0d1e3b023b5c5a72cf11da63b48f408897112c13147698d1e3db2391c6892d491c4637382d50e4117c637183771cbd176686a868f229d16e686a85139e82127c860441d8e6a112c46f8e8e841f62e486d41cf81d625f200cd045200d001e003968f02b6073c346820f01fa048400c878502b61a1c28697b90836107200cc6e7145a1a1c2c2857f0ee21da428698fd29a61c749c68405051e0064c3c80af08b1006637386870031083e003815b039e1a1c10785b92dda10760ad86870e6a1e1438887170a1a63f4bdc86490832107407f8e5f1b4a51aa107ca2d000e5a3c0ad81cf0d0e1cd4346857f0ee21da44d1850d29a61c749c6828f0e2e144c0d081a32e7242dc33c820e8a271a34a69828f13465a3c208842f2a1642dc6a6819f041f397ca829082800f001c10781cf0d0e1cd42f885b9011a1c4438b986327ea144c054826b2e121764972854f02f917c6003820f039e1a1c388871730c64fd4835851304d65c24c428455083602ba289d573015e116a182c5430a7a2d42003c20f000e5bdc9e440078f0a28b43bf820f039e1a1c21e87350d1a1c74c7e94d32eea36fc388871730c60a3c18285b9011a490420894cd08aa5bdc066826b04d20434b84876b2c16109ca22933f057239cc6da87231d4a001c1cb82851eca2b1c2ae8ac8800f3e040034305839e1a1c107868d0efe618c51694d3051e1c5c38897750e3a0c14b768411299a57ccbdc96f704d609a4b84876b2c16511415c8ea5093238446e98fe7093e3c3a24ccb3716562cb45838af31d2e2cc2182d241041f) (ReplayFast.packedGroup 6 0x67c454842e80b7016c0c680810e02016c0cc826702de078420895f309a20d5c51b96f308b64d642ec8dbb003107869ac948528b65e3c5cb82851fa6436485090071dde052404e8bc48397176400c89d319d6166cb16408180b6063434680810f1e3ec4283826700b6066438085051d62072cb1994cd0d0e10446d984552bde09ac2628e6f059a08ca0e5c68d01021e3c283805b0332099c0b78505039611d405e80bf03c607849208e6e83c31b4c0f082e483c724dc4d589711296546c4a941e19b1e078404841cb9d621a34040878f1f621c5c283826700b6066469f81cb1d9e0b7c73741cb8e0263e4a42868d0f1e13b405e81cb06b20ad46cf96f330c5072e7378c8d055636943768ea5074a384427140818102131424286cf0efe247c283805b0332099c0b78fb10e2e02cc282837706ea02f405f8d8f0122072c8fa823303fe07f20e5c16f03c6071cb3681fc8103099c04084d12be6016c38b8081290a3ec428387011d621b54a7d98610632529c139408180b606646df870104ce13b43bf850702de3ec438b85051d62020421e83dd123e05bc1ba80bd1c060e3c0e587751fce58bc3b941cb985a1af2040c91f06ee0dd405f809101021dd40578fe681030adc0e5808104e232ec79d42b7a6b625948ec426780b6130c133827b831a4602133c05b031a016c26484cd04ce4d640cc82b725ae5214bc78b97050a09ea15bd3590332163c2ec8019172e144c4d0426780b60664133818d0d1a1e3c2c3948528b613242668d250a0e1dc42c18dbf0a0a3cec05f9069146a2e5c0488285042240b431d426780b6099c0c684c32301099e28384cd0992130c02d87010a0a12bc3bf81990e923ec438b8eb10daa0dd42c78411086210f448f8377017e024410889a12ce2114c134826720b20adc2ee80f31ea636fc1ae84611fcd0d76071902d08d23fac658430388ae3a7422d80591b4d02066ef838e80b71c0434684af1d623eb4217805b1d2a5d94aa997cf0cd613343c7950303060de455c8303071e26ca02dd4cb0a0a016cb158081082210cc22c408180b6060cb1594cb0e020d7404084cd09a21ddc7a38ceb0bb2274c2889795192a321a16fd40d30c102061ae842f0e0202047558720815f1664bca408186ba016c0c187011d92488405782df0e020d7402d84c90986156c0578507037e01d42178fad0a0a427c75884af23920de41818da5074e5f640408285159a2b4c5648ac31a3e2b121aec0af1f5a532c75885070d1a1c5c3c7836106ba1334aab986086bb016c1b080af0d1a1e3c0c19241015e1a343c783610e02413402d87170a0e06fc043962b0a0a0d721b0c0af0d1a1e3c38b850700b606fc03a842f1f5a141484f8eb10e020de47678361146e19a437694ab090e0b321b0c68d0e2e02bc3c78eb106f2141c02d81bf010e58ac2828701098613243b88c8d0ea90d7626487710ea902be02d962b0dc619ac1bb8eac80b710bca6d8fad2996141434680af087a104430d94b918e610cc79784cd0cd61e3c6df80190bb23a0402d40af885e3eb4282909f29963ac4380868d015e06a40be83610dca5bc400c85d920260d743bc858f13a632ee2cd979486c31a3475894cb0a0a427c7d680af035205f4380872082fb1c0438b878f25ca05f41ae83612392618a057c7010dc619ac21b8375015e06a24d9c9b3010341547508081214107f638085070a0a3b6403c8cd71976380c6f48035098e07f41934cd7871e56ec1388cd71db63fac142856115a93b6eb7a95069db35864048892f1306245a76ac6571a193b3e39a850730c2131c6464ec9898646042c74ec1861a09ca6e9c71d26b136ee5cb8513850a38648508dbb0a260e4c13490ba912b01440258efa8c3f383c30f47d99ba6190c7be44619ea636fc2308f871efa049c3ec88951e8a40147fe8fef0bee230a230cdc3170e038c23048a9880e560438b88a905ba0b3c6b790711a7d3af694b89da9d775594b3981e706f128deb789565090a13b251aca35146e2a2c2a08a649d5b141421794db299610dc1d396732c0209da4adcebd1ece3c147dd895b11b53aae38086bf22ca13b2750cf97291a3d02748c60507cd324e6498e909d3b115c97586490c82116a230c03b08c13a667cd8f269d2336fc8e390051ee23c747ba8ffc9b9714f4679424b9d42092c7f4475584e64e549b691e323be1d54019967299a742747ca90d71e7e42f41128cd284f73d2413d4b878d1e372a4dfc09d137d11862d38cb108c259e231dc7731db23c747fa8ffd009600ec0a28441170d186ea5c94cb0c76186a733d37506f109ee6df945b1fa63bbc8508f411f2e3a44197827a9b9f3b74b498ea29b773f4c8038f410b4e03dc07191d4935b169c4d64d6f86ee1e3a658d06f0fd92e1ea2d8ed9200a373ca2e4a07887e432a2dec0df0b79274e8a890d892bb5fa46f148c387fe18623b3c1430ecd10965c38f9484e3417484e90eb072a4042134c3b3018e09c41348424917747ec8ff895c8eeb410434790028ee73f0c3478fc48e233cfc3478f688d7b1af4347901e8d7b42d41c9909a86c70d8c1c7457f8caa196456642b786420b6415b8233140d0f1e3888eab2dce00c41e3450b9a86569a20ec0d901ca3bba181c2cd0752008a0f7c41d2125009e21f8e9880470d5cb784021828604f478a40078042001c9a84021804e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41a40718257165e2c7c57188b702263b1212bc5a7225a0e4c87a42338c02523c4f941efa6ea00820e7c053039d008601082570992132c26682332c661a343c78019064212bc2718259019a097430d8189032206347a98053087a1a34b7096c91d1a084411887211d0236fc36086e71e2201cc92b81d106f221643eb8171006a5ba41d090f92c6207bc7b081291f69186e00c84e304661a3401096330f1e095c26580eb04b2014c00c8505185a25f2271c02104ae115626489a084af008412b818d0322186a12bc257004208ccb19868d0f1e0064190917509c6072c12e845514aa40fc84a8fdf22623eec07183012bc51156010868d046658cc3c782570d1600640758053082211542678bca89c7008426895f284af63ac01042338032008411984c904be2682119c0210032097cc7541e3882262f20bec4d30eed0206075926126ae3a6c016981b07ce0de427188dc80b7181452f402180320c8434684af0042016c24197cf082a540caa985370f1e13342648379031a4d5c0c48ab92eca19a4752895b0b4e280a02dc02100320c8434682330e2e1e3c38e87350e0e1a24040817d00b606a42ad84c3099a13243b891c9290a180c12b405b804208cc346878f0d1205f439a808100b505f634685050f1e1cd40c6909f02f9016e00c82330d1a1e3c344986304be0decb7b870727ea1c7438b81e3017a016a119c02100320c8425782330ab6133426584c90b1e1a243bc825f03963c14c638fbb227641a406c813d088253e455b4233a69a08ca190c15f24e908ce0e58a16804300643468191034606942a780210e2e1e3c38e87350e0e1a240f1825f01d6097499890010efa098c2ad84cd2392194c19082910466118c5038b5a8ecf34445a44233963a08cc59341e38d1a1e3c34487070e6a1c7438b801903c640043be855b098613348e4825784ae1a241f5824320be09f212bc291265a0de415282cd20be09f411a863f29563a944af8463163a08ce58c8af11d1e2c8a0f1c68d0f1e0dec12b877107160e34853805b8e0e0de402d8d3f05ca11d424381d303c61bb4752846315862c143d08af080b70a4436982ab31f21bb4752846315862c9c58c95db160900860d281a3032200640ce84af04661cd4383934d28561a2426184cd09921de412f825b1c82016c4e58021145a1f1415c86e7170e1b545098dfe846706440d181a50a9e00640ce876704be163c25787751d06410c8998fe11d7e3dac1c987d921fa08cc7df47678a9e068c0d2819d0b1e1dd48218f091d7e1d9c7b54c2d8d821b9c72d4bcb8a0a25f45e2c6c10dce5b7a5e0c4132e252e1ea4697351edd2a8e24197c092b73c1489d844112b52956c8485990b4e410a50bc775229918de32286372f35281e5a48d11165d280e8188dce93f3195c90186ea93bb120c20a97c084c3095c13086508033397400c49d387e229123e1c3f10f85272e01087bb0fa237ec09388db01f23c6a420c3a307de0f4a3b4c7bb13e51c462d081b8884b1044998405b9e523a8c7e387111efd006602d819d084a00642128841099a134402d81a3095e274c0d287690286272c4ee868f140e168465849dda28216841d5484180b60644212884093b71f943f387d1253e526c093484180b621040d289ca908300642578ceb1cb204f407c8ebd024d1f6675e88da8f4b4a7c4ed442580b60674212471191b64a5cb1a470581f2563a212c7a50e6a1c5c2838425099a5bdcc3044258f4a016c0d28e7303461c742838505095e109426487710b0e41a46498dc3170e1c146e382b929191c166df8dc3170e371c74c8642884b1e9402d81a51ce6068c38e85070a0a2774420870513f241a421282111f023a641c6902e884b36fc3ec88b70b4210943218710916f253445b49f98822621a420c7a500b61d2c38e8717034606944ee8dbf0e6a39cc28387010a0a13147de837905720b346468e8d108228dc75289f9238e41fa4fcc5a11eca0e5c66949dd8e02544a4d9d7d51bc926ae585855f1609257e9588b2716a22d8c5698b690ce2102c30596be91f725dcc49895e8f4b016c3a587a4916f2544b3c48a9831a404cb8947cd9bd20c923bbc15529f629523baca252f2a3254594477381be3cc23aac0e317891b3e3378d328d7b1b4c551463bad1227e2138c54b04e117669a68d4e8a27050c5e044ed8cb63642271c2ad1d9512165e58c6a88c3198caa64453829623ea21dc04b140510c62b689dc87730fbc1dc4419827610ea094c13b02510fae384904c878f050c50b43a78cfa4d4a1b0c15124e90d7620c8cbc86331ba4c69417b870e05ea182c0db0f990ade36d943484f71cdc6f142718e6e3712133c64f1b51073624187370a6236f4b56864519ea07347488d2083fb25c44a5893f12c202be37893a880b7016c38e81fd0bb202bc8bc81cb83fe2d6c5a48541165d02be02d871d1cca07f438d8701015e120cb8d827b07d63a52057c05b0e3a176473281fd0e02099c0cc818d015e072c39a99032442284a133c05b0e3a399438d87010a0e1414a65842f1f5a099c3bb87790986640c18588b7058e0d64707967284cf016c38e80af0bb108ce38d85071a5a0c3cc3041ff860a2cb429f8b3683fb374c02d40af8b1e02bc4e941e18906460202dc05b033e016c0f081951c4a1c0402d81e10a0a38247d683c683c31a3402d8fb10103) (ReplayFast.packedGroup 6 0xdc428387010a0a0d7c2c780810eea16040fe81a503220dc438098d72cf6255451b98bd0cf20dbc36998f91ad107f60d281910d2a1a4c38b83710e721c041ac835b0daa194485384c50846011c9a381fd2536363c12d81d086bf1ce4b0898fb06be36322f8c7390a0e131c16f458196720a363ba8b5316e22b540e68b2885171154c2880ab0a0a141c22a86652a9a0a2c14680910eea07f4b0c445580fe0dd403f950300fe006422a95ef13422cd222ac07f0032186a03fc07f08aa1e0403f870108aa1e0c96880ab0a0e493c33d837b2f0e1cd428283790dce4724148828b051a02444978a35127e25c45ce891688ab01fc79a807f0e0211542c18c890cc5115603f801911e22cd2209c67d2f7901fe2098bdb00fd05ce146897c80ff104c501870106f201fc39b848315720b344aa85f10e02104c50183790dce01fcb8d8291157205cc2a1947111c656ec8b084552bb62a6455f4455925e2bbc4b6866282e725c4331858102e501fe45484ef00fe150c43688b708a921b6a3888e910d21b642a18b0b08f2132c251866510da2c1203fcb37162a2d44332807e9407104c05585070a0a0a2c146961894030a2c4eec28d012121b61d981e28827006459a841310da15443358a892a0121b6209801909de2dbc3358b1300fe2d3a209c019166a00645b684130db221b458997a515fe2ae41bc486d80322dba34fc53f116d198e241886d06f102ae055869f0cc6272e00c8b588cc7198c1ba86630156272c4e6c783261d272e33180ab003227344e58b34939b1c0424185832f161c5c7a149cb8cc602ac00c95ef1343263c5b68b4f164a4c1c8f38880931f2d3c2af8b248cc702ac4c786631342006459a49a18156263c3bf8ee90156263c4d086638efe19ec33149a18156263c3808a010efe00645898b4f0d121de41bd8b252ed20ddc4458ae915a249ccb4d498f815600644d0898f0d3e2cd24d0c0ab0b0627724c7c0ab0d3e02ac00c88f092b70e34a8248f1a65a2db4a3888e3247a2c4c4788aff2dee161c5929769169d23c6a3888e311d22d3c14d923d0db211e4bb493d5164a49c45b3486d98362a8a3bbc6d92e8d17c65838b3715e63404598424b84963fe20b9cb15164e0dfc2b3923911ea45c4a80816311aa2b4a055c0ab02e6199420a854f2f325402055c17310da1ddc0558375165a2cbc59b895f0fb22c62055c86d06ea05cc43687770be202ac5a44881a806513c5cb40ab8a0e14145a8947111c645844408b1d0cfa4c8c5a69263244a0dec1c08af7048647cc13a80cb040202aa440ccf724c662ac5a689cd15ed17c60b9886d0eee17c444087d9163d17c647887d90a7a163c59385f130da1bd4a0e8af091e314f423c843d12be256c2c78b01283a17c23bbcb3906ea1dda436c173131e21b45ed8b2f11532cb40e58b07116e2cda436c98f02e62f6c4368b49115222060e584cb16b521b6436845588aa2d4458e8b0b28e24c8c1bf88e311e22d3222ac67719ee072c5a88455161521b644084ef0fb221b2440c6651101263e59c817317b605cc3bbc7770fb22ca23bbcb5d0eee2d4cbb4888911da500c5b8473d8e8a1cf43a1495f8a7e132a4adc6f51cd117c6277856121a6453438e85f091c3150426548dd8e5a1bc49be92628cc7198c34e48b7b1a20dfc2b089bb31b223d428a879b131d22a633287d9191e320461a854128060dfc4719161244a60bc645486d8cca158403f8c3927521bc4c178b1080ff14f42b0847906fe636403f89bb0a2a21b447a8633081245c41a798bd0d524a5222ac6d928e20dfc22a4881b05e159cbb4918f31b21bc458847d98cca5e9a3bbc5431b951d3e1a280908c6f11e493e97688c3f0f741d344cba4321d0c471923d22c223821a8c37f31da45cc4dd41738e02141400c84cb0e2e1e3c6b7871d0e961ccc1ba866b0c6e120ca8084152e36058c0c68173052210e430f8b6f16260dfc1a8927311fa48943a4d4bd16cd18de00c84ef0c6e2d645a78b6f0ac21d249388b670b9e1bc493188f716262ba414a8d2a8e9314f42c790d321ea0e5c4408b248c6f33046548c45173e2f741bf98ed24e623f4912923916ce49c463a45f1a1ea0e5c1c885f0899700649ba84cb2a06186e5b68b3516de2d64a3888e3247a2d3c2b0986d26e61bd40b1942315fd17c62d5879d00fd138e1c0874e89974dd400c84cb13ba54042ad816316da2dbc4158b1289974dd400c8b3508272db42658b6d169e2dbc5898b5906fe158420944cb8a82150c67044559a6a4792209c73f11ea26ea1abd5d506ad0e8632d8acc84af15845a741ef988230d45c6865f0081073632f8d1082fb150cbf24019803203ae324863914610086208826331d5006601080190e6607bc3a480eb143e03ac22a98eb01d7008400c817d01d607bc3a487332662098a0bec68d003200840f787490e9614140be80f1033259f48fa8bc1086d05f601081ef0efe1d243a5817d0b1e2a24764417d804207bc3a487330e021b8c1ba817d13ba18dcb7c417d82fa00840f7874b0d1a00643bf891f22a61d2439987010be214141ba81a901de5a4474d91f5146e3534c5e96f3302a104c13e805b071e5adc6c7417d804207bc3a580190efe247c38e87330e0217c4371850506ee0dd426384d129d605f481586d523ea0734454868d035222d4108877504ae409c79295b884af)) (q (ReplayFast.packedGroup 6 0x10da5e5c2032ddd2f060a994fc976b0e046014bb190f613f25d6c1f3297d048e8ab812321312ea6889911109663e8a5cec6d90dae310a5c3c6832ddd048e0919442970b446c7d584b322412dfe98a87410cbe2b3255bd27311de1baa544c5cd0dba466a364c6e7237a1b243904a5f8d7e1b1c3904a039406428a3e6cdb90f99296e1e38a291e4528de10b82212101035606a80d31db928c63759403166928b68a9837928464dba50fd153117d14de6cd853686db042c1b64a1795820df455f4a138442088c8714a07845e07a24d0c9a12031280e97a90611a6e3aca4ffc097013a3a224f2cd4b296122fe45f8fff20460e5c859401b8036109a34dc63f0c8e1a6a4eec7130e32054cb1049cbb1e242c24d2c9bf2a9651724d0d1030726437a225c695089525fe25883f309f925f607a9598928f251c7a8496d9de65a4c7594947a216125424b8f4c91e31b6c14a9244916f3d6489248a98cd65d9241fc7030ddd115641f85a308a918d604d80990c69228e37395149103356c81e85a3206d21b633f827a8743197c1d0483f88aa169c8114455a25616a481240ab950602aa1d3c3a708a916063988a5a815720fc0554423884616023c0c2a5067e4ff438197ee8e9f0dfc58946798db2637230fc6570cde51f22f0c5e1320d0d7e1af861e815702ac6fb86788e2f19cc35bc65f28f919e61818b0d0cf20c0c0558acb16ba2d6c32f837f28fa19dc58f96ed02c65f0c597467986062c342ad830316b62b2c5ae8b3d06fe198e92588f50c4745c43cd8f2c8b3f0d1c3a74581a22e406c2cf911c86071604181445588aa16843114455a066167481d43a78b320e9a211c42308a916062d385808c87087c63b46238b52450a30fd03f228e167c8a6461b8446495a2f8d4a913c917862d385a320710e9e2d385a320690d7e1af83a6851716346a0914c815702ac6a0828b222e406c88e814b0b1210f4a04428b815635042c6828a851b4864350428ba28616a481d40ab81561e3c6a085e081573504055828b051a199430d8cc519ca2ea437985f10cbe1b64aa486771146320230dc28d0a8217c62c6868d203a457488c428d851602ac6828ce319a211fc2b5828d191e102c90288f5242e14740b194ed04ce62422f0c58d2241166e2058883303d0a2e055828b0f1e0a3463d858908a9165e2788e06874f410c2d29148851b199445140ab81560c0c14680ab074e316429e8c46874f02ac1d384238b2e166c80c43a781560a34145878f074e108c679837f0de61d8c47a91710bc22fa4c768bac8bc32eb497096d71841108e22a8589264a14f423f842319860dfc379876311f223dc47a880d22e219f4bc080b30bc225540e987d930ae2e5a2f0c5e1047263b45fa865d2306320a2f0cacd14b62dfa2c0c5a32031115680e85a52231108e29e8cc30a7a0dfc379876311ea45c45cb92e12dae30521d3ccc90a7a32821afc5970b3640e2146c0ab051a0c0e88b85a920350a3629f8543187e150c29f8cab0a8614fc64d856506050a2e88d85a5204102ae055828b16b634741af828d18950d7e1af8cc531a2329436c86232dae307a181c37f06050d7e2a08c9d06fe15ac181d24b11ea45c43cd8f2d172d02ae055828b9a82163488e40ab815631846298541188102ae0558cd117de338c68286f308fe0a541bf86b70dc232ca055c28b0a820c0c055856b193902ae64e837f0de602aa145c28b17c50c0e2a08cb4859b1fdc77a428d98a65e8c620428b998a2a9c67241fd982e412480741ef8ac214f423c89fe81571d8c47a91710f3602ac0f78aab1e5a2dea0f7cbef2d362ed2055d80118c10206203842e80ff01fc28295810bc101fe055807f2692020203fc0ab010202bca81807e815f160c927407f80fe2cbc03f80ab06f22ae40fe86d9015e24bc4f197a5152102be380807f01020de437380ab15725c6c14881fd09061cdc16689550cc61324023828b161a02bc0f7428b98c62edc057c9a52bb502ae057837500fe2cbc055850700fe02bc040870105161e0c968924f18263c4c264961526de011c94d825b15962d5c57c8b55208e2b8a145c07f169201fc0408b5d015602bc39c81fd0a82220426588e322c22c7c9918b5724c6156ca8441fd80fe2d6a0f7cacd170a2ec41c08e7e82e71bd41c0829318fd02be03f80ab010202bc371878912a61c042828172815f020403f80ab0e02141405789530f060a2a057c07f165e01fc0f7855b010213240238b5d161a0dfc0578ce31752337c36c92f8815f2d6c0578b5683df01fc3808081015614140f786e30f12254c0b941ef80fe254c59781cb0102141428380ab06f21b9c0f783030d2a078c1d381fd25cd07be2828507015601fc0408701249e07bc4a389dc83fb187c75d8e0c83df07f40f7837f051a1b64bd2940311c645848c9922528c6337c645897f18490c0e33e92890e0214141bc86e7039e0c0a146cce308f233f4c868c8e85170de4373817283df314c0f78c6083fb318c6728d0519fe32445db82390cbe5c64a144081939601fe040837500fd020603f950308aa01fc4e680ab00fe0dc422a87390e020a2c38b871d1cbe17c404081fd051a1c041af428d8642141c282858f192a36fc0e5903b1ec6452c87a8fb901c60ffc112864283fb1154145807f0e2e1c0459c835f0519020603f828b0e2e17c422a80ab0d2a) (q (ReplayFast.packedGroup 6 0x356628180069aaf15542e24d4fa63a33126a5c0ff29b217b26a3c0f5093e045a640cc8111b5204632f93a31022093a69fc055264117c6ba885f126ed34de93185f90ab64e1a696c4c3000d31feb40854f18fd14763808ca4869b0d3428e4305860a483214cc80d1a5908ce85896c9116a3bd41198eb4852f0a6414b9854860b08e44c1828511aa309c1cc839d043a0ffc0a4830499ef34dc354834e826f04dc0828cf6913311e42b088988c9b1b9c2f787032dae19349fd4d3b8a7e4d0c28a4d378aba11fc91784f10a7a5cdc2534d3587022afa699c6f325e615ac23f92229a6319c445e4d2d984e074c18c4d29a7460a1491b485581b2110442a4d238a7646040e54d21828203d446d8497293d3476b0f91149a0f5a3c0d34d018ad62b7a67ec37d2341334e38186e7198a5412218d49d19a65274218856b16351a76130869c99ef4f5ca9d91bc99eb0a4c3104cf39aae62b401a4bb586fe2ed2675c38115ed338e0a1967899bf0dc465c4cd78ad23442606c6db15b92ea63808d8f192112c65d484b11819334e2188b1c89af15b459340138026135a625c013189531ee0098c7a9783004c5e0401b8026006a225c0130895277600989dc99a3004cc4c48a38026228a664c0132abd0086009802084c3004c13042df80260b7a662c0132c410b8600982e0997b004c6d046c380261b0a65dc0131c7132de0098e5e933f004c4cf44df8026137a526c013149932d60098d069967004cc484cb1802652a2654c0131a7d27c600989f09573004c55c4ca580265c6a651c01330c1327600996f89937004c92144db8026136a649c0132c2132460098cb684c7004c1314c8f80264b92080c0130201114600984508593004c164430b80260c2a16dc01305b53236009949689f7004c27d44e180261382644c01329f52f960098be4988f004ca1b4c3f8026323261bc0132819109e009842681ff004c07f4c358026476a26ac01309a9308600991c88ca3004c32846d580261b5260cc67313d92f5e578829315b52f2e0968c34975b1b9c1538c46950748942fd837b17592a068f8989e94ff0e8c1e949b5883657c24d9ca992879266e5a2856b16a119165a68a5d15ed18161bf8b0a84171914210820b0c09257620d94b48be3004c2f84923866e328a484d6c315e122a6563856f158520a619b8b388da330648fc46cb87fe308229bc537248d0a3629f828c8c6f14f431b46c58da626ca0bdc6c702f5035605980d4818f04fc06346bd8d8e1af22a6c54d1151193635f90708c971a145e54649809659d21f0c6d307c1190e2ff895c8c830fdc49146399b16033a2eac72f1e5510d637d899a84df052c13743d580763e0a173c03d0c850b8e215890882f7122c0bd425581e230da086c3f307a903ae32f8828818f085c7434013818e0ecc6f8801303362a02009c6d101d619043258d8301d6190432580132ffa56fc02b80550da21754c9382e5260626d44e28a7f1c89004e54180130c9603ac0c581a1021a32b46c2864101d6192c12f82e2821b004c8f086410c964e2c73d8c8f28f64b6464480eb034236c40c580c71c8a34c46cc83fb0609004e06383b31be2192c32080eb0026031c1d986490c7210d4c93810d031e37846cc8db11aca38746ee8e45187e0b9c12a42e385c636c2086c0bd031e0432325c01301d61c74724464180261904075871d325519060758e4880ff140c03f42558c9a09522edc07f09310b9e5eb825d05cd004e74280c70766192431c84350026031c1d98e1e8027031c1d98df10026031c1d986490c72063c21a4013802603ac73545d789ba04d2009cca900261b2c65280c7007e649c0d28c9d19361b1464992d924b1004e6488cb11cd6372472780130c82192c36885d70bb61d2c3c7877106de0de419f956b04e932c60758ca8992337446548dd1192132ae16a97fc8027004c06383b3216d004e075859519561b2c0638e351a62004c6b24cab9956031c1d9818f1be132ae07585951953031c71a8d652b3a366264dc6cb018e370464d8d5897af01440258d468d970fdc06346c58d8a1b2c02b825d17ae3622652d5ab2b69327606380e31bea370464dc0131a45324e0638d291bf2004c6af4c91834a031c73b83f9018e39dc6b880131a75323e027804d1af1322e3458e60991332246d5813f1ae5322609e81491af9135e38788a309ae4732643c7d713252fd62208bf4990350e420c4a37946e3dea63fc58f03c2164263dc73904861a543284c77891e116263ad11f0b46446a635c6652ec9318600c800698b319ec33e858e98a71c3c1934c4b9d2647dc0f84c479b1a0dba621c21902350bce1798f991f420be48444c41844a36b261fc225043e415a179cf9905ea0bcc7c24c398b52405a609c03b0f4d1c2e0a681451e9d139ea34859d18250f9e27284e70e160f9a514c3c7145130d627280591b2930b6b45872494b710fc2218efa945328a452d81411e19308634784728a27144c73a8c2120193096221843f1dd530860a281491e45141e28385050121307e026804b1d99306e11591e2981b446425a8fa8810f021c6064c17a6e217fa60ac1db0cba094a5ddc6f7177522669cd889888c31e242304c138b524072601c47f0aba31e25fac3f125192fbe372937e896312c425b8fa4803f1bec00f48dd8b9e23725f4c37f14e92f8ea4080b30812) (ReplayFast.packedGroup 6 0x514c35d45b986fa42ec2b8cd8921b5151e17490d1095e1334a4c8f968a8b0ba486880012bf20314865843d2c750ba685880e30ae215142a38fd3034a067c86a8f410b4a0ba22b8c545033e3d0424b81a521a9151675785471fa616a42a24547800206440c490d51b163d022a2c30f263101ae3ed87d110fe1f9403584fc859f0b3c36a4501827a517a27dc4b30b3a28e2239c0970fc111264d690d483bb01a47cb80f901ea11247e9413180fe27f2034c0011b0e3bbc0a88001037e03440768eaf012a531c300400180d2000486881471e82052c08dcd91200d000603480011f2e386408d90070292050c8508f4101f611cc034811b200e052485080011f2e050c7a080fb1dee478416a89ca8237155486a81311fa616d486c851100023e5c08d953109a2432c21f81dc826313ec098900689f70c3c034447389a6053e26382da826301a40008f9702fe265c0c08f411dde3abc0a390d12c0a589c86c406980023e5c03490d102623f4cb028555029e171a098c555029e401c03490d100023e5c2ca85c7263213347578473087a055409894850062587c7a444738aaa053c80390d5135a1f943dd859501c6171ca2e8eef083b36143f6414f80d243442da90d900023e5c0a784d1219610fc1f880510a02155486a80550b2a11cc2888fd302fe151c7a08eff00763bbc20e846d2dd2217c108929f279e1512239c06921a200047cb814f09a212bc23984fb1fa5151e4cb845689f716d486c90cb087e0fc42ca85711126215477780e92be64d52239c06921a216d486c80011f2e053c26890cb087e15540b1953103bb29b458e414f80d243442da811ba1b200047cb855521aa388c7e9851102363d0407b854682370004b478f9680d315540008f9700d23d04277814e80d313bc2aa85cb0aaa13bc2e080011f2e07740a9855521aa00ec2ca83fd08e63f4ca2a95e10f8a1f1c08d84af0ffa3abc09a82eb062a4204034881f21b501a68408069083a0bec71f81fa88e700047cb81dd0aaa435424b910d09f615ec32041dd8aaa43540ee94551fa616e423946419dfe10722dcc183216113ee0008f971c4612bc0a881030b2a12742bd8eff1e92035a239c55509de172a0eed0a10aaa435424b85950f9e21fcb2790da82371f3c43f87cb0f6a13bc2aa90d500023e5c2ca85cb07fa05446b89637095e3cca04cc22502350006000855501310006000808d833a42c2000c08d1e82000406f888c80031654000888f21a202347a08fd303ba432c0c98eaf012e02dc3d9887b147907762ca800121aa223c86885c1011a3d0423981dd2182100c1d290d107fa3f4c2ca84fb2bb20f94777843d0f2507761fe81dd1fa511ce1fe81411fa612bc25a90cb03263abc06f8097016e1ebc3dc87bb10ca16e423990c1092a190486d488f811a3d0486a80011fa603e42da90d90a221714446c1931d5d023686a80011fa603e4046849721a216d486c85110a8f17147578199216102360008fd321aa04ec07c8595022e1f2c3da854721a217041fe92bd096a432cb1b8eaf01da0bec20e808d1ae916e6ae6938f03db3bbc20e81ec8a8f04ec0008fd301f2045c3e7888f0b2a16d471090d880030004224c17f1e8100060008eef0a8e04ec07a888c8003151c2ca81811dfe3abc21e817f01be3d0409d80f50002432c1f8846d2eae045a000c1811dfe112400090c1080606142194547800243040bf8f41030a435424b90d10b6a101c2a381811dfe10442198a6c8a8f05fc7a0818521aa125c86885b521b23bbc20e8b9b21960004860817f1e82061486a849721a2101c2da83a50a8e12bc102961e8a8f05fc7a08eef11b61f4c94f86010a8d00061d9817f000261642dd85b8800305fc7a080f50276165445e81811d5e037c00090d50b6216ec86c8d8321a122f621e8eff1dde22362a38593a94a18022a3c1811d5d026604c85ca8a8b18047574099a00e04f486a85c7135a1f9c94f897d1fa6026477786011d5e02ee0c690b0813304f486a89ad0fd6218c3f3888d253e038c2ca8e171c2636146ca94851d5e02ec4ed80b70fda11cc257809b0132001c3388659117a164c471850f0a8a513c2a34d959b0a04f486a89ad0fd6218c0718595087a11b24bed007027a165498c8eaf200e04f486a89ad0fd6218c3f287bb01c6171c2ca897d087a11b4a2e8d851ddd25f68038595255a521477745c581be025ca4380b689f717040a78f9721a212bc2bd85cb07fa25f40bf90cb1fa603e44c987d30fae4a7c42a8eef2f965214049963d1d5d053e70c80fb029e478437385c527ae0a9427d45c58b8a36460ca90b092fb0ff426e8f97095e165486a897d1e8205fc6c88fd32182077624a81dc92fb125c4be4d9188060ff426e8f970282013402c84af02fe3f4c07c89930fa2064c0dd8eaf0422537266ac0db13b633526c5c5a5146d362610c826b210136161fe83f107ee434486590c1089e13249c74a37892e2cba35dc26b146d0c3e70c814b029204f40a190d121423e5c7a093d701f65a3c18b830f0d76131c36a408d80ee022c04681ba9aeb04ec07a8a05022e08443e78d7510fe4ae48604d838966035a6bec25b20b535e603f98809ae755ac3924d71892e13e2035c06b037100363dd87fd001a030a6b7d1a5038e478cb334d698d161a148ec4d658a862b126afcee505f23b4a6adcc8923a5)))) (q (q (ReplayFast.packedGroup 6 0x2b2cbd28af90cbe03ac976866f16ae4bec5ac413196b62cbc36c8083161a04c446f819482632d6c59786d901062c340988b57029e065657c97471595053e1c68c4c82632d6c597878316b219e447588a502622d54a968aca8263020c5868b5b165e1e0c5ac867911c6464c39a86d915963fac11c92e110222be40e9864c8107020c79a8195026227345ac408396ba020c5ac86ad029d020e3328083032a2d6c0cc94ed12a6099c64d419982f22d245ae8b2f0e7615045ad8b2f02f22d24bd18b3d02ea05c439c89532806132c4718b1f247a324c33e8199048e156c679419596b62cbc36c895306e22b2c0ca8b5d029e2d64a2788e911c6205491e819f03ba06440bc8199031a5e04bca41dd95962b8c0f6895516aa076c0ee41ed95c6074c0eed47528462be20cfc7390a76072c0bc8d61192631fa0cac1950a76072c0bc84152daa50820cacacb06e22b8c5ad8b2f0db250a44748815032a2be4149832f28ea344c0e994ad16a906565ad8acb165e50a4471923d0dfa0e24a11816302f206645a4855b2e0a57d458f4131829e2d745ad8b2f0db2254c09897ff11c648f40ca96d106d2156c0cc419596b60e2c36c97ff11c648f40ca8b5729ae156c8ac819982c605e49fb8b48832b2be437c923f22b25dcc2ad817915c633d45a4414f8eb6053c57c866f16b6195c3468b2f0db225444a6878f032a0dec5659079285e2974a11941d240206345718b570a32060c0c4817907fe1844aa48f11039628947b381132dd106563ad814f15f22d6c59786d9032a2e4c52e8b56832b072c0bc96810ab61b3a0a7cb5d16b62cbc36c83812d0904c629d8df7039504a608193be81bb138427540db880a16b4a5b40d581f604cc40d814e817b01e402a8ed3017a3bc477a80d501ba3b7406d8ec71166067c0c482eb1dae14044ff80f92e89036e06e8edd01c6036a06ec0bd1de201d48d380591dfa3bd40cc8e8903063b5c02a8ed3032a3b1c09d819d1e0a11cc78485950b6a3c041f884b52bc1035677a812903323a2402a8ed3032a3b1c09d81b302620bac06a80dd1476245a098c0591dfa3bd40cc8e8903063b5c02a8ed3032a3b1c09d819d1e0a11cc784807b17c2125c78085b5026104a677a80bd1de23b7407180db19563b1a06dc0551da603d401d813d01aa0bac09280db0fad035601d80bd1de2016477e80571dca0154769807700f20d2415c8bb901aa1f2a08dc3f10ed5036e02a8ed30276016477e80571dca03566218f0a817b015c02a8ed31abe036c08d80d5017a3b1a06ac1291d1200e402c8efd03ba03540f683f51e1507b606d805700aa3b94769813f012603e476b81891de907760ca8ef48253067c77a40db81b6046e15c802500f25ff476382bd03d23b7a06dc0db00aa3b4c02b8ee50236208c063411b80b23bf41f8805700aa357c4838ed3096e3c2425a8f011dca085c09f80610386495c76e85b513c6119423589d5082627ba06dc0591dfa015402b832d1da612dc78484b51e023b9410b813f0e06031c1938823054a24140e18edd0b6a2a4a05ed43b0251024e10b82f91255023616b960081030e8c01f805100d3087c039884d2efd0016027936a8003001480380691f2e0204868814103ba036c7a0811b21b2023425a90cb017a435424b80011fa606045218eaf0b263bba000c005200e01a47cb808121a205040ee80db1e8202f486a8497022e1f143ee87bb011a12d486584af0236436400081ed0b16143c0b589bf01265f2c77741ed889e07b2046c0db1e820014803808121a201a47cb8d21011a435208dc0db1e8202048688005200e01a47cb84b31a4243540c284fb1fa5036e002811a8103020486a80bd800a023480340bb81da5dd2040d0b10a760014803800103ba060c0cc8fd31d5e171428780811cf2072a002d0b1000a3f4c05e80bb05d2434400081910102176a05ec0bb1d5e036c01c82e921a20c3c00090a1017a435422485a70fd2254422e8081085e39e41d98b5b09da2d543349765039502f60d9905b000a06447e940bb800a02ec7e94005a16202f40d28004817b02f42a38004817b3abc04b816305d243441878f4101ee10747cb83cb017a0fb420290cb1d8622ac3d987af0faa1eec3ee81252bfe05a42dc8eee817b0ba48688001017a12621e5d0a11e823abc071841d1f2e58d43d983cb0faa140220ecf4102c60ba486881b3000238640aa857121421074071816305d2434420290db21963b0c74587b28ae3055438a871b1a9e328c2638cb0883b143403f81a687973a5c3d940bd85d2434403f90b0800b038c002816305d2434418781b31c32435405e8eaf035215147cb80f9012e02dc3d793190fba14f40b540bda6b21074777809d00c24354071800502c60ba4868830f0002072c691850f03c202f4245848929ee63f401a8f97038203e4c1a89a5137e10f43f187df2c3e1f9c86581b90796150c4b58016883b43540b1830f0002521421e841126b2072c29a85a708390016071800521aa00042d38b2e800b00142a3c1a3216115160ad968f27ae03ec8f091cf098e228a002cf4101ee475400285a121b100167a080f723aa581c3e287bb0fa21f742d390d50f9600ec2a38545000a025c04e8eaf1dde36140d288030ae2272a2a2c2e921a20c3c000816902d6143c2a28eef0b16113c86581c30b7214047cb8a5113ce) (q (ReplayFast.packedGroup 6 0x1dcc31838b15de0dec03c807b84722afa03cc6570e8a238c8c9834f31ce1abc27d8af280ef161457b858715ea11fc2ad8b010922020c02c86571242249455f8285119a23ac47188ed101a48f43ce8517119e18cc31580a1049e5b3cc4689f9043e11a4b31807589ea06d42d540598a862bca010c6870e6a1244041986307162bbc55f828506f62bf4336847313f21aa48318d2909d619a401040578cf6194202ac75b071d014e3358368809304fc0494025851a00944b4807500f20a3c0008285122d00961778077004a4c4402c805309ca28bc4d78cd919360dfc4fd402580ee0bbc346828d00b2014c05e912907e2009403d8f5c804b009415c82ef051a016489483f100a602f406c80551f5e01dc3468bb90f96218c237402585de0a3402c912900a602f406c8057211e01547d7868d0092009403c97fd1eba00ec09d8bf5042607a4833407b81b211bc42e885f0f764a7ca2e86011fb2061c75c407785de0a3402980bd00b20f34988807700ea01e403d9619135e336464d837f125d0f36220912885df0a34177937512e10bbe177807700ea01e403d9619051a19ecc3f83cd12b21b5c46f89272e8e245a1e6c38b125d0bbe146805900a60bbc7a3864c85df1d6c14693751a920f343ad8d490ea619f41bd8059008e156cc7d82ef086a23d49319239144110d63cd8435119a263221ac79b0db21cfc9b2899485df29e45178a49039a26c2146c28d05de10d422f873b0f1e156c48f853b00b2011c03b807500f201ecb0c896124c623d43cd88cd122d117e177805900a6157c22f878312d2020c23189368abf0a343b6843505de1e0c2af805900a624dc2c38c768abf25a432b80831296343449f44e5935e60c221ac97105de1dfc2ac891e879b290455d8059008e2ab43788a8b31f6289c8c7875314e50bbe14684e50abe16cc3c5878d12d225c432b855b24c623d43cd88f9114a22bc33982ef0d222a141e688f30ab626344c885750b250f364c4827f00b2015c0298c8a85df156c93188f50f360bbc54a843485df182c2ad926311ea1e6ca61805900aa0bbc1e68a670aea620419685692dae195c2c989d9006e26322c9c6d91a224e8c4ca44359422513c4c443cd9466513c4c842ef8c16498c47a879b298615a4b6b926311f222bc33a83cd11ea1e6c47b843505de27644c682f9006d10d636c8435274626022b4c02500f22714372866903d217b22afc7850c811396304896088af1d844628a8485df01d402c805300aa01e44c6828f050a275a146c28d0f0a014c02c8457126e0a3404184630f0625a2146c4e50c9a0bbc4b886bb0abe15a414697a3165d15a62b48a91095e01dc02c805300f614342cb8a488abf1aec27282ef12e219342c98a9114c2157c69f84ef14921b6468f863708c62a941d989788b271aec27282ef12e219342c9805914a614fc90d8a591466011c9cc86f114ad164e17784e50c9a25c42b6805900ae015469f85930a764864380871d2cda63e423a86d322d20c9c37a86f113d1164e029805909ca193417786bb0a1e28d42c946bb89ca0bbc4b8864d00b2015435d966100b2014c2aa85930a8228ca35dc4e505de25c432097a3127d19f629d891e85df13944b8893f0c9a01dc02c805300f61b643a885950a86164c2a78a790ace0bbc527850d0b2d0bbe02c805700aa34fc380871d31f259b433e84750da629ac62988dd0d76277c84882ef21e11d463a88a650ea7153c48f47519296190402c805308ae1d44a9589448ea35a040b18179105624ba326c05300b2115c49b44e589ca193235dc05700a617dc2208ee28cfb0164029913d08823c1a326c77f00ee01d403c807b2c31182637f860889cb1e2c029805908ae193450e878914461394371875131f91396029805908ae01542728a1530e623d48b885590cd657ac54b89b9131263b44fd464d8f121b8c33e864d0d7634fc3a8c07f23151aee029805900ee01ec2868e071332118c3a8464d8cfa01d402c805500f20a3c32686bb09de13943a98285150d1d4e142875194b213c451f46bb80ea01e4147867d0c9a016402b80531c0e63f4142966d2c862a1c51f8b67321629ba33ec5670ade15b4529964314c9193602c80530ae315c48634641866e29222edc6770d6d14c620d8531030a625a2dcc55f2505164e52d8f028ae31104776454786fa546227dc6d90a8651c44748869288221c4276d737245d13ae78b85a118c242b2270c6e71b4a1b52239c239156e0d3a232c4f30f31112637e9271000e1c9220ec53f1805104e33d84da8797104465a43698cb208e45f18982869306ac0d7832981da06fa187c37d16250c163a9875085d309ac05841ed9ab6134c9e441dd8c664e220cad173033d04c6344838b30c5020e098808317b62d62041c13101063cd45ae4083832a020c586895106fe19bc8fc88f911ea23f440688a522e21e7c565819f8cde0dfc1824195832a2d7409886f116ae11845ac8083161a2b2c0ccc23913061964a4080b30812156419441959e6a04c65ad8b2f0db2020c586813115c60a540ca8acb0472197cba38af9071a06649888b5927463fac47488112e92076c5ab896516a90666b7b855b167a52bcbdf8766832b020c586813115c60a545ad8b2f0db22d74bcb97a52d062be437894bd16ad053e0b196808263020c5868b5b165e1b640988b5d2f2e) (ReplayFast.packedGroup 6 0x5fc6cb410383be376a067c2eb00c6017403685d30ba2173c0678d4503ee03cc08180fb1b2e358c04e81450f2a386c3ff831503f237ba0fbc2eb00de01b409c8d1b0ba617442e7954529e6473c25784c71c5e228c1e98857100a07e40fb40cf80de01b409c8d1b0ba2173c07480cf2a8a53cc8e784af098e38bc45183d310ae201430181f79bde0c5470d91e1028a358a067c06f00da04e42e985d10b9e00c4014812d01f6033c6b1843d028a386c18a83171bde07dc403885907a238bc20289e48c07174c2e781f68bbf03a4115831529ea382ca1f956b1836548a009c33f00251216241953909be13a21f1c7b113590ede3458650850718cc14c424f8cd20f2a119c503289907ee0718bc283e3144407b85c48227122c01a409f803e352400f809f02261e24c284113803e027c0e28b390bba364c576897312ee2dc458b8ad5022208e40898810838b19942088c9a813f2ca40f88b39003e07142878775013e4a420f8cbdb003d071629d85410a7a0114682411195da076c56a409f911223b49d58b70803f007c356801f0e662bb40e285dd1672364c6368b8f022208d4b6e8b111536027c61d411183b6309c4058897102a2ffca3a8c68813f154c2318c62803f2bb40e28b3903f631b404f8c6f0a82195423c872f171e4f7c489893b11d2182c2058b11187652f49388c0b003e314204fcc6f0a8231b432a8a0f141a11e42ee8d930b9a1cbc5c781db27be244c53188e911c6182c1da881516221bfc34294bd0c06302c242801f0586314408883e3187607c404f823730a907ee5b881fb15da2ce4127816305062f1c1198b948507058c2a0865b27be24ec47586330816203499482851931093e5768b3916e22b542ee8d930a82076c32d874711d22054a119475160508ce2a09705111223b4a6141fb96e207ec5768b3908f217746c9872f0a822b549ef88eb11d24b2c1198bff286630c2119cb0316d6007c9388b4683f70f2c3298aed0bba2ce46c9942302c607ec2a08747127623ac319880d15aa2dbc0ed8c2683f7240457685dd1a322f246a9940b112e232468c89011a2e19b46a9920d179107c6397840b1a61071659c81fb2dd62bb456a8295167207ec32a834b08f217746c981db1a1624344db99190f42202c40786130c16185419c889710d220543ce8e5522da0b0c24f849b046607c406881c5151e27d448785aa8467155419b907283e317740f8823322fa1e3a0f8c3790ab207c4127801929a5093e866929b20d907c60f8828f20a107ee2ef85dd1b26143c5fe8bc72516346455a8ab1052a197411c890d0cd61564089824f3232202c407832d112e20543ce85530dc61d648b682c31a0635e424d888d093e16aa089c9b704720a5423c85cd0e5e0a041418699114e0dcc1db83b5102e204c0e2880d23261eb40898c1525c20d54495883102ca1ecc40081fb0f2d1a661418281136e19741c883392d36071441783b72149177e2ee8d930cb615043a388eb101a177c5fe8bc725160a5411c8d13139e17d61c8824e8bbf15041a5873b06f2177c2aa8337223d177e2a0834b0bba364c32d874711d221a439d837908f21e3cb7582338bba0004119929b0462419489185df094613bc3934417996632fc12194230cfe0e1c20b81712fa600d22c0c40d081e1e4217bc699198507ee0fd87aa838b08e414a81db0cba11e436f87a70f321ecc3fe892b022224bc129880b1012225c40a858123260afc1aa969b02ce0bdc0fd85e9038a0ed43c841fb8bea07ea497c831016d24ae11c829503b6197436f8c711c76059c05b4831812e103c418492798661e8a15bc33902260ada492c53d119d24860fa880514311a663568698906311e411c829518e20d544178831259622248b6849f0a35247e5998a5d15e5245e6808ae0920f24145a54257920a095c67049058ac2020a479c6d9160d236689c80828e7b14fc39e48bd8aaa62fcbb283c5017e01e2459d23b1a81224e15286e72d1e331418b91bc911f21c45dd488d8b2a331c678855d19b521ee1b8864c90db0e34988485f808e1bfc37389750e421324a699199068e382a22bc66f08ad217611c881090471a241c696a490371aa4351951c9007074c6134793a9ee57ec245982a8f1701fc361c1550d851dae14d834e89c303fcbb14025804a13823b3c02517511d4e0128bac8ea300948274507804a141a29bc0250a6d1bb6012886c8b3f00942cf40ab804a02aa362c02514011aee01286c48c8700943214691804a35b20ddc02503750f8601283e085c70094171467d804a26f233dc025153d19d601293ce8c9b00946fb4641804a37b2304c0251bd5092601282488b2f00946f44593804a379a13dc02504f515a60128dd88abf00946eb44fb804a375227ac0251b9913ae01286ec82f700940bd4271804a09c2272c0251b79099e012826688df00946d14469804a367222fc0251aa910d60128d9a879b009469342ef804a363a146c0251b19084e0128d7a829f00946bb40bd804a35aa050c02511b1024e0128d60812300946ae407b804a354201ac025006901e601280908037006c1d340779f6e16a47bf40598c6634ea010c0211e6a2c02010c73b0922020c03b8059004249c457a84910106016432b86870e7601dcc31838b15de1d14471919306f601e42ae8af700f6053c1a940798922020c02c86870e76))) (q (ReplayFast.packedGroup 6 0x4e407786011a5d07e62e885cf0435050601f884d011a38cc42187d1109e012c6bf804d00ba174c2e885cf01ea1e440fc8073028203c46a28e01012a34bc07782171c3611bc2028e2f043711041e84217809635fc10b89411bde096c71341f980de038c6d74141809635fc026805d00e603c4700814104be389a0a0c04b1afe56cc180810384ba37ba078c2231c8502360378daf109a1f3c0258d7f011a358c07a849b2d29033e0c38d2e811b00fc421806f1b5e033c6cb806f1b5e211443c805d011a062c71b85a52571033e3e8804b1afe01342e985d10e0a03e422984b50f2238f4717809d012e351417d8d2e811b210c01f804b1afe01342e985d1092a38dc0c58d9701f21e4404b81a11a5d01be421803f019e0234719849b00de358a046c3f7109a210c01f804b1afe013402e85d30ba2050406880f101d203b40398e011a8a34bc0818221043602546f78e1b1bb61e4404680f51ac505060af83f71086213c01f804b1afe04e47178877254e38f209cc84d1096012c6bf804d00ba173c2e68e0b042201cc30e8e42819f21343e7804b1afe033c3fc8d62819f210c01f806f809635fc02685d30ba2064c0bf8d2f1b2e025c07c8790809701bc09c806f028204a46cb80f7009638ac02e85cf287e12bc0678851108238bc2688e330936534418d40cf80de05040948d9701ee012c715803f0ba61744422831b1c6613440678e2f093e014471b8795012e066c69741419b5e012c715806f00ba173c0a08e332792294426884af1c7a38bc1f78a7f109e1f94033414183f201bc9eb8d63009638ac02e83f909360504422884d10f21f3c27c9607095e48c46cb41f980de08a2025c06f03f2012c6d782298b5216847198a511c79012e721806f287e12bc0a881f927ae358c01d804b1c0203942e885cf0b9a088c1ff868f077e185c71988b10b3a213c71e83d30bae38ba0fcc04b1c02173c2e681f9113e390c11183ff0d1e185a0fcce4310fa01bc0fc943f095e4f5c6b1803b00963804072805d04460ffc1df84fd1c6507e60258e011a3636bc1ca83971c4e386c7238a4d05e104e69eb8d6280db017427e404b827208a402584af1b5e38cc2d483fd01c638cc1378dae809701b46a2804b00de42146b1803b027236bc1148e330b52038c0fc8e1b00ba5394b2e8e4280db04e46d781f91c36097c0364229827236bc0fc8e1b080e390c0aa80e300de01742e985d1044a0ffc1148ddb045a01e470680ef1a8a34bc025803929ba02541df879101e604ca114c22500de00f41df89f7210a365c6b18aa9056104e60fc8e1b00de173c2e682291c66101c05e85df1c8631041168def1bb604e48428d63057a1fca09cc03d0b9e173409c83bf0c3a215a114c0f102a207e470d85d30b9e08a474d80791bde08447218269296622c2114c3fd02a201bc2e885cf0806390c71782691162213c1e984af026907e60378d1b0462267a037c2291bde040c0378e3307fa0bac2e985cf045237bc0fc85cd100e22e430c8e4286370fe40a042b18ba6173415e81de84d3173c2e6822508021862114c3151c360c6c0378e3305d601742e785cd1c86089420086191172209c19d82b923c2358c15e916b1bb505062e885cd09360ef2037c06f028208a46f783151c36501c10e96011bb508a6081814184d2050417585d30b9e08a46f781f90ffa1ffc027806f1ac600ec2e895fb1b2e03dc3ca80971a5e57ec6d78d63007601740d5842b1c56038c1fb879884d30bac2e985cf045237bc0fc880710b21744134414185d6174c2e782291bde07e440388590ba20504134c4af099a134471e96251c5d050617585d30b9e08a46f781f90ffe1f1c027806f1ac600ec0aa8d1b0ba2388c6cb80f70f2a027404b8d451a5e066ca7b8e3702820ac424f8e2b080e36cc13489ea84530c5418e8e1b1c4e0c7c6d785e31c46365c0aa85d10b9e0e447008e4701e208a42df8e0b1b0e38bc3e18d448bc70c7c6d7831d1c4e0c5470d806f1ac600ec02e85d10b9e12bc2688e2f00a2178c71583ef07a6214442788450f32033c068849f1c6e16ecbba45e3880e177c1c88e008bbf08a405e43bf89a238bc028805d02720fd4b35431f863a389c18a83118726386a0a0c05d294504e62e885cf095e134471783f507a5040e10c8e42819f17442e683be80df478403780631c360bac02e85d30b9e0ae40678def0bc607e2067cd1b063e228c263968e80df018c70d82251c8501b61c98e2680cf038c388406386220c54a5f91e080bb174c2e7806d00ba36bc0a18149027a358c70d8d7f00c60bac18a91e11bde524c081406380ba36bc09e8d7f0286358c0a48e1b029638cc09c8d1b01a90176067805d025235fc09d817f1ac50176067805d1c36051409f8d6327ae35fa02ecd9700ce358c09d8d7f028e38cc07b806300ba01b409c85d30ba201bc45887fd0f2202746a285df0c0637ba037ce4300de01b42e785cd0c31019e067806700c601742e985d1032634bc04b93d71afe03e433641038ba6173408140cf80ce01b42e985cf05d6033c7198147028205346b18d7f1c3605fc18a8d971bde07e43ff929f0d31040e15c82d702051a660c996351a5d033e0678d7f0276358c033806300ba174c2e8817f0326365c69780f9012e19b63c887af016d197604b974d2c79196e04b8613832634ba18bc09d03ef) (q (ReplayFast.packedGroup 6 0x7de20295d9006257a20f0c1e12c0a3f5c0fb8f552042050c01d80e303721f943f587bb224657e40e18c4304463bd40fcd08d04ba42c20fbc1412d1d07860a0968f22360fcc810814b00a205040718f5502d644347eb80f703721f9c3e391d528aa5e4c88f842b034d05ae067911b1eaa00ec8108169829659e20a0c4cd2236137488a83f3204212bc071933704dd04e607c804d01c6537a08dc22d2d223a4c33f842682072ee4078cfab204243940a4832f0249033e87280c7844a448a05ec05100c2573488a4049827e013410e803d03a605fc0c98fd71d6a03e406f80490f46423494f85df0a1501be257912102fe3f5c0cb819301f2447c75a8511012e57da004c0092245019e24a8197223d002675a800920ca019c7aa817f1fae025c3da963c80133ad4050806f00120b5c503802f29b101be42487b51d6a037c05083ed222a01bc203910f07460eec2ee8a0b1eaa0ee4b1a80bd223d01be88a806f1d6902f60c28fd680df1ed443180df2c6a3f5c0368c1d030a31d2036c43d08823bfc77a40099092037c7aa83ed080a100c88d910f2f26051c1e089a90bba0024ae591bf04324232033c84901be02841f6821f00ce446c0a38ab3133a3bd40278cec80cf0fb42028407222a443c1d18a7680cb0ffc891405d81c60fc4b3c405b8b7a528a025c22d0179009e11180e11409005e02e85cf0b9a016c6d78017007600e40328d631a5e068471b89ad0fd2214c4618e42802f016c6d780e300de38ac0258d7f00ba17440338e3d0b42005c6b180f503721f943f5884f0fa2218c013958f1c5e12bc08d401780b636bc0338e3d0b42005c071806f1c5601b4719804b1afe013402e8d1b01fa06e43f4863b1c361174721406781e2019c00b805b1b5e01bc715806d1c66012c6bf805d1a36033c2ca85ad1c6e26b43f481b1104203f4b73863b057204e470d80c702063802067c067002e016c6d7806d1c66020c2d38e371c8e062c2918d63019e389c38e8310819f012c6bf8771233e163422784af019e38ba09cc05b1b5e038c3f588630d96390a078c05b1b5e005c0378e2b00ce063c71b85a7030e358c0258d7f01ea038c02e89ad0fca1fac3e888632b1e56cc25780f11c5e046e9c7843d183a390a033c017009635fc6a280671ac603d410b80951a5e063c71b804b1afe03d402d8daf1a8a01bc715806d1c66101c02e8d1b135a1f943f3884f0fa21f1cac78bb9095e0ae409c811b1c5d04e61f881f882374e3c90f956522ca08142268b87085a4874170406780b636bc02e8187031634bc71b83e30c01005e0258d7f1b2e03e400b8d45013a085a00bc05b1b5e012c6bf8d9701c601bc715805d0c5218c400b80971a5e019c3ef81390b4e4b044d695e3095e1f9444880f11c5e57349c78e3d087a14442b9953302d903c602d8daf00ba038c0378e2b00da38cc203804b1afe013408d821101e236cc700816104be0974179413980de08a4715406780b636bc0258d7f01f2038c0368e3300de38ac026805d0fce1f4cac78501095e019c71e95cd1c8e38bc38e83f11c360ccc3d1401780b636bc0258d7f01f201342e985d10f2a005c3f387d30fc6140402d8daf009635fc07c805d0c5e1ac43188067135a05a40b5926924ee145202dc04b1afe01342e985d10272365c07c805b1a5e00e432e405b80b6064c6b1405b80de38ac0368e33033638dc20386750272365c2e7842d0282016c2da89fd03c21d643258ca680b701bc715806d1c66101c0258d7f1c7a236c06787db1c5e20dc1d2963f087a587c8ec84c5099e35a4101805a828301bc7158407009635fc25789fd0b7e16d471e84b71c5e0e94ab291652c1a0d5a09cc06f1c5601b47198407009635fc09c84af13fa16ec2da8e3d096e38bcab2938f0cd20604a5c4139809635fc0378e2b02fe358c07a803b009a174c2e888db0fa61e540c280cf1c5e559433481811a5e52e404a8eff1a89033e2e885cf13a501b60678daf00da358c0258d7f027203e40fb4139819e36bc0368d630282351409c821b02fe196c6cb4139809635fc25981391c79086e0258d7f009a174c2e889930fa6086c3ca4141819e36bc0368d630282085c10dc0390c25085e06c806f1c56012c6bf804d00ba174c2e88795042e1f4c21e8441024e38bc257938e828301b418b8d6280db01bc715804b1afe013401d80f5028238f403684af096a04e47178d45271e036421e8217012a027469781811b2d085e2e985d126c101b60a08e3d009635fc07a803b07fa01342e985d10b9e236c52287d30fb638bc3ca887f00da168c71b819b1a5e025404b8d451486365a0a0c04b129e35fa067c3fd009635fc07185a9019e358c10b8e3d0966050210bc06f1c56085c697821b092e08a62158e368437012cb0e8d7e8283012c6bf88db02821f6a10bc04b1afe03d401d804d00ba174c2e881b90fca1f443c888db012a04e46a2414180ba37f209cc06f1c56012c6bf84af096a573471740cf8b52038c1fe806f1c56012c6bf805d03721f9442781391c5e1fb421e938f095e4b044ed80cf1b2d04e62e885cf096a0f4a037c06f0ba2173472183fb07750236380850c80df0fdc0378daf01c600fc426804b1afe013402e8073011a03c4700408d80ba00fc422808d1a8a390c40f8102811b023471981411ac6056c42387b31086213c01f81f91c5e) (ReplayFast.packedGroup 6 0x38c8ea80f72bf63f5a006c0112042003489081cf0d223bd475a80950ea901ce0089021001a168489040058022408400691210b42030c88d80112042038c002809d185e47847aa814303721f9c3e394f3002240847aa8143185e1c0c202805b1c9a00c40798105020e52c408a86ef017601ca04ec15500b600448108e4d210a27dc0998ccf02323d547eb80310052041408386830dfe2e1cab786ef29fe0094039d1d72615001600890210186446c039911507e2001404e87ec800b44541f880112042038c0089021185e47847aa814303721fa48918c2f23c23d5401d8e8b000a439418a908c81870044810814b09de016c039800d22420314bc980c7222a0fcc4bf887d10c6030a063d38f243e4594ab48b86818b42149ff91e08187038c236405b8022408400691210b42016a05dc71b196207b202dc0830022408402d8f55028600342e484d1222a16541f8807300221fb4810405b801a004402d85c8813b055400890211c9a05240a190e501aa3d52030c01100c200346ab407380e60184008800d2242172421f84d1222901ce030843d002200348908d5729ee00c4b0f843f222901860089021001a017e89085a10105005607183fd04dd004600691210022446c00a859d00be05fc030843d087e110c88a8ef509b203a4998853927ae237cc29979480c3017c0bf8fd70022446c1fe800d224216740c98eb501be4a84b1a405f8022446c7aa814707fa0034890859d002a12bc27e8879253e017c7eb8181132e3ad43008ef480bf446c7aa8147095e0ff4890859d09fa21e494f816300be066cb1b8eb480bf3d547eb911b2242447c0b1816f092e183200ac05f0022446cb478f55028e00eca1f82eb2a8a041c7118fd7001a448472685c107fa00540308ef5013a036422180c50f7e1e9c0cd80cf1d6a32c418a81292119005600680732212017ca1f907911be00442e08e4d02a2224c2ab819b1d6a005448e8977128624b4553896e802b037c02f943f1c46551401497cb087a004488d83fd0b2a5a3c7aa814700763f5c00a8001072202ec8728471062a08548464015aa8a00a4be5943f0d165a3c7aa82eb1c463f5c008911b001a448412e8259211a05ac1fe81471c9a0f54a6e8921221e213c00a81012cde445205dc287050a249a039ce232a8a017c01497cb087a50fc006801122360ff42e085952d1e3d540a3803b1fae514c18e825f019e4234000804f01ca066c23887a31d6a0a14619405f8022446c00691210b3a020a008c0110b76447c006912100be388c7eb851127925514b478031020a041c7aa85331c9a2cb424f910f107e5bc202fc50300230034890801109a2445421f83f100be014426384d3095e39348e981ed27ae00c40828f5506c2000407280bb221e525442c803b0e36284c872814500e502ee37796f080db066c75a405f8176004426384d1222a3ad402f8fd700b63d541f880971c9a01b438d8cb080db00e487280cf028a1924b158ef480bf017c0c2911e80bf003489085990105016e7268544802355147118fd702a200348908e4d0052041c07d8f5501764f2444980112f9617642988d4080233ad40188ef50022588c21e84451a39004675a8ef501a6018401787bf0f7a004494f90e52b4e51bc5038d42802300ec1968145019e1e9c1f6850c801b017c00690e500223f5c02d85b5099a262c7aa8145268a445402880cf00da02ec75a406d87aa3e44887405b80b601b405ec0df1d6901b602f800d21ca00440cd81931fae3d5488d911f092e51543e7887f18ea593c891405ba236017c02d8eb50326017c0cd911f1eaa125c0088fd71eaa03dc00690e5029a01b488a805107e6033c3d4406d80223f5c07b800d21ca053417d83fd00c2031c3d4405b801a439488d814d00223f5c036911509ba0ff4b478f5500b600e4872911b029a5e4c05e95cd019e3dcc77a406d80223f5c04b8039001a439488d806d190a533a036c00d019d004600690e500be388cb02817f095e137488d870b1eaa44540c08eb5132e061477a911f01a6125c88d8c7500da035a006c05f02a23934008800d2119004626f86b9062a08ac5d985d7005e5942006c1411dea00447eb809d01b201840b580c30f7e00341758a5127ae446c7aa9123028e1004609400d82823bd40088fd700be03640b58e4d09be04a475a819303363d5488f800d0f8a515438d911a82531b9c4f987bf100233348328a070382448c10c81f48023050477a806100be388c094960502fe06140c084dd05d60c5488d8f55223e3ad488a908d028e125c1f9801102d70864891401181a610ec3d487fd0021050602f8e4d09be1b9c4cb8fd702825514b47943f005e3d541758315211a05ac2d885b5223e446ca2a87c50ffa3334503906482d7361c02f414180be361c02f89971c9a137c35c81512bbe16c42bd94852f9606bc01482da80bf017c99b805f0b2a05040aa960514a2577c46f93b10b19018e202871517820c5465883ad2961017e0a0902103c2445402f910d1fae05ac0fb8ef50fee050c7aa8063210905ae810814100be44347eb81e1222a446c0a582cd089e5214683405f83c244540a0902101c643940a4820322360ff4102844f2b9a5214b47910f2f263ad40b5805f0ee50816101911b07fa40840a080e300c25a3c0b54203a04243940a481e1222a0504b028fd7059a))))) (q (q (q (ReplayFast.packedGroup 6 0x26fc0b68ef50696521421e837d0ae60154884400f802216ec88f85b52242057c0028fab00163d5407a813b022e351c0de910f080e01e410880271fae012488a83f10fc210fc25b800f079e468a024c00b1eaa00442da91210b76447c0138fd703e214440d78e4d2aca1d5c9098b511592197ca2788eb101a35a473e987f046a2d3c1428250804f101c00881bd0b7616d489081811d6a589c77a8eff0d164d4c2128432802300147d5800b1eaa03d409d8011022e009c89080051f56020c2d09021009e002c7aa87c50f961f4446d84b70ac6159488a84050096012456d923315d9013e0028fab004e4484008800b1eaa0ae420c8c810f9612dc88a840500961b22013c01100163d540028fab009e01c402d902100ba448c013821903f1017602d9021002200147d5800b1eaa03d409d8ef500ba3f5c04185a7223e045c0c787c50ed23ad202ecc292c0d016e02d962b1dea00440058f55000a3eac1909775000203b414080b51d69016e0718a7b2041013e0278a7b002200147d5800b1eaa03d409d804d0f520fc49a29114809f40840718011000a3eac0058f5501ea01340329844802300147d5800b1eaa004404783ed080e10148879115093e124c250911f00b6236cad984b9009e0bac8919115221e00147d5800b1eaa04ec725801700ba42346b7808120c9017609d803b103e1f1c04088191771016e89180051f56002c7aa813b00761f4c3eb87c7009e310c50d8099211a419487281c717720ae4503400983360022027c0e301be01b48104011800a3eac0058f5501ea04ec00889fd095e049c3eb804b00925232025c0051f56002c7aa813b007601340508001224603941ff861a809300147d5800b1eaa04ec01d804d21ca4c2c025800101ca0884011c06524ad00460028fab00163d5407a813b2042004488f89ad0fca1f9c3e887c711b62ee4257849901e100460088fd72042038c0028fab00163d5407a818f1d6a017c2918023155e416c884825f1dea01242c5843d2c461efc3e487d5020501260028fab00163d5407a813b095e132409391150fae00fe1f88854804700147d5800b1eaa03d409d803b009a058424c806501b612bc8919115024e1f5c92b88550422088c77a8e0d2161004600581630356002c0b181a72042002c7aa80e3000a3eac07a813b00760044257812725821f5c2d087c12242132488a95f903863bd410880e70a0d00460058f55000a3eac726849900225cdc82d82b902364c2a008c0051f5640848728393009d002e01180110016065c01f85b5032602e201fd11f000a3eac02e8fd701f2002c890851100c5008e00581970046446c1fe8eb501be31d402e8fd72c6a1ee4432846d087a00147d587b30faa03e400887fb222a4e3c2174011801605fc0028fab1fae03e4008805b221e12bc01f804922360fe40028fab18ea5662024c197001500fe008911b00b6443c033800a80231414005817f1fae016c887803f095e00147d5804d1c9a065c88f81931d6a018489089f10022037c87280492c6a04fc83287b30f4e012c110800080c3025c07c85112bed016e005805b02fe3f5c0cb911f00c216d48908511000a3eac07c80638326171475a40619c9a002c02d840702ae00147d5808d00de130c03080312dce1b9c65e40618326101c0cb96f10dca32dc84f802480bb05fc005405b800a3eac005817f1fae03e40118eb5223612bc01ccf891325008e0c9800a80230fe41f7911b09924452005c00b26c6408400580111fae008c88f81a11d6a4cdc0028fab027a4c62011c0051f56446c09e85a5165e1254887802300d61c12011d11b000a3eac25784b5018e4452008c00b22364084008818b223e169404140118316172c005d02102b6002c00885ad223e00e4887806101c616540028fab027a06e43f5804d1c9a448c1ff899d20ca016c0118a5f006201740904061800a3eac09e804d0dfe1c548918003019e07ea02ec6e71c9a32f201cc00b07ee40840718595000a3eac09e81b90fe201843f5400b82b600440028fab204204f40268e4d01c6002c35f86c7098614344d183ed080a443c88a91230e4200fc1d1805b00d24192005ce4d00164394646871505b5002e01c815b000a3eac810813d009a002c28689a3080a443c88a9123007e089402e400ba042038c01c84af001500e68108e712042038c0ad8011000a3eac09e8e4d0316036c7eb9115007214344d183ed221e448c01f808120ca016c8728225072e0e4c09c90b122120be412d908c807340840028fab031600e2008d0212242168400840399fae12bc38281a10fa61e9475a4011a042448401c801100c612bc071800b800a3eac09e800a80c7056c0028fab027a14341f68405222a10fc3f64039802200147d58039204204f407181b90fd60134032967900c300147d5804d1c9a448c112899d21ca419402dcc8d29b100e601c8eb50342171a005c1b90fce4a7c3f287d12582563c7eb800b030e02dc75a404f85f244246be908c802300145c2911b204244840028fab027a01ac3828fd70316061c88f8cd51d6900160028060801b038c810400580b64f240398005001a1424597400d80e6016c00890211c9a003418a814f0e360cfc846912301a2018c8f0804f043244547aa83f50076338a006c70300e6001402d8011204243940a483972162003437391e11eaa) (ReplayFast.packedGroup 6 0x154c5db880d02c3619c613415f8df6056e36f954682ab014402684c082a32f3c5bd836917d9022e381808f01160d043928d790a19041e9a5855111ce041c022815b02a22c145928053158505462a98083020e0554473815106ee056c2b3923911ea45c42318ad116265a6c574415b8aa6057c04141558aa6020c083815511ce1544022815b06fe057e5b784631651056e2a9808302b32c140abc463162505561bd86e30efe1bf42a8830482a31b8cbd5414d861e2bfa0a4d5bb2a0a56e208ecbc7174a29d45cf41078d16106c2a886e30cd6462c2a6818d04f5038e5da8c2281bf1c0c39b86e71572353ca8240698de201a205bd07915f900de1ba80b701be00da04dc2850cb219bc11c898308ae20e4a4095332d52026c30a83990f6e0e7206fc66f297a037c11c95332d520ddc56b40df95de5a9c1bb8ad8816f0dd43ad94bd2b7500de0a48afb029a196414286f5070222ecb6188f907fe23f43cf88f7103a2034b53968501be047401b839d0d5208ec11b83350666038c18487a3253e1fd405b8106829b051c5b1414980c241e4a5e8b0f028e19bc35b837f04721d8441c8aa11a12489440488c50329051e371918b00c3051c0a682850cb219bc30f80610572037c57d8151240220441ff821f02aa48d49768d290c32052445c882706750556373837b161e0cfc6bc89c682a31b6459840df850a1964337872d13c200dcb6186f507020cd447c88f7272e203440e86a50d520474b67830901be18d422e94ce80c301840a88afa80c31cec1bc814d050a2b94a6186db11c620448b081d300c230dc0aa832d246a0dec33d8b4b28465adcbf8817505de2cfa030cae5298623bc3cf873b06f20ab40308155850a053457294c311d62034b6788e322c222bc39d866f06f20ab41c3942314ba51cc0bc8b5f0a3207cc5a592630bfa179c8ce83aa80c31afc36d8739065a332438d9235025e0dec0d993dd00c10546b5396c3070227044e188f511fa046c3cd879f2dfa169c375414d84722c3c0a68147828e2d8a0a6c37115ca5a9ca618afb11c6508c52e9161030605e428c88c11696156c2b5890704662cfa0a3c375159a06645874145828a1ab463341458696050e09f8f3502823cd45b2414184720a543a58299105e20f4615835506f6058cadd86e30cd61ccc3818141013240a461a82e300f610da0a0c70317de0cb40a78d4b025e02fcbbc413f8dc60ae473392f6827b0cbc2a3413b8de22ffc93288c08273181cb0091f4826f0e0c9519173119504d6396916127861eb2099c6ad189104be142839e82530b4459a41278cfe1a7208fc3370f0a2ce208dc28511f223f4452879f2e962a1208cc1db22da5c741264117a0f22b02084c4791105041e0ef824c820b0dfc41940dd854a1c348ab820d01ba1af2081c05317a104063bf8bea81fb2d4426b8b7081f730942b840f586f619f2079c35d006903c636982af0212164a076c68923e503a62e1871d0b8d039e37382ce81cb061483540d98dce0b1c36a40d78d1256ea06ac0fd05b5034e55c8892819f108401a40c786de06341b340c5a7c646ba061c347023e32e205eca550b8e020a05dc6fd0f06489a05cc17b186d02d647488f7273d029620d87370a9219a490992b324ba29b421b96ad014a042c1e28c4704821822051c86710d24584474939e813b168c51b4099855e5f7204ac15d0c5902360ac970680af1cd402b4081b1ee2dba03cc99b16e101ce21a8c9080e300a4017870f179501be449813680db10441db406b87664972034c60b1175019ec5980b704a5019627886f30ac2465c699886f0c5660fa031c379000901862f085cb0105006600c835e80bf12241d8405d8536273a02dc73709090156373871e809f1bd4873404b91661dd2024c669117900e61138d6e804f1d345e240238e5e07ba00bc7370c850056369863880231ce416f400f82ea00d2006c09f16c9002e0978135090e041465440098146427a002c009001a003c88d80051f56002c5c284b5222a005477a82fb0021005606c8008802302f4004400b8012003c88d80051f56002c7aa8d21223e066c05e4009801e446c0028fab00163d5407a8011266e31d400484f1030a066c7eb80391d6900260028fab00163d5407a813b022e003c88d80051f560ff40058f55027600ec02687cb24ae033c0028fab009a002c7aa803b0276003c88d83fd0f96495c0088c75266e0024000822322450046007911b00163d540088017092e447cbc980051f5610ac75a83fd002a008c7eb80270f662184300846d1dea10f477f4027801e446c0028fab00163d5409d8bb0804703d4b1a929713250056007911b002a408200bc0051f56002ca4c8f548023003c88d80051f56002c7aa80f5009a0044afe80051f56002c7aa80f50276004408b87cf10fe003c88d807109fd0046007911b000a3eac25a9115095e002c0639792801f00147d5800b1eaa03d409d8e4b002e00442ca800f2042038c01191d503721f943f387d10f8e236cad98bb908ee1b8414983312a7e204c15f821f2245008e008800f2042038c2ca80051f56002c7aa813b007601340329678801f00442dd85b5224200147d5800b1eaa04ec01d804d001e1f143e587d10fba224446d95b3096e445420281bb0422009c0c08eb501be008a013c2eb223e44842ca800b000a3eac7eb81af0a22)) (q (ReplayFast.packedGroup 6 0x16e1ec805a807f12d401f40918f1a1e0c38e8107012202ae33f869b09b50246546936f0d2631ec05081530156092429080908157107c20d85290a5a14bc1f380aa820f334434d8a8d01421e343c187370e3a193c31f8261010656ec61c9102820309142cb40e3854a501cb479710819f0ebc24580ce81ab0abcb4e409f80362db204dc4cd0d85022e38387850afa1dea03bc7852d7501b60d681b106da0352033c6f10c8900fe01f94f9190d018e00d806280ab006c5a88b5316162a6457b4053991253da022c01b16e1008e04483e8803f1c0403f805480373cd4011801f00362b1a021c3390581008e00f8ac5003e041c5648023003e154c0418479120a57ac3568abd15821b84271829531b22afc46e9769159e48ec561402395aa007eaf5801f00463cd4099834b0e760bdc5ef86e917b604fc66081412315008e00f8043004657ac0298107165a0dfc033927311fa26ec29d80451669019ec768bdb17b9014e3568bdb1889010e00f8553165e007c02186ad160d010e021837f0136051a021c2390cde1d8440481608047007c2a98b2e803f4dd42a980830d5a57ac2ac87890efe041c00f804317d6008c02940438cd6041c5858369169d007e371918b0d5a57ac2ac87890efe007c29e878900862ba41a88b128087158429e84790cd60da456c8463160a010c0b581468087332c588926311f223d40ee8298803f1b8c8c586ad2bd6007c5768b1702862dba01bcfbf184201da011c0430045006e5ed86e30116006c0338f3500da0ae401b847f0e5e1ab48c580e3013e0402081c5cd02bd04060a28acc81c72f1c6368d0f052a08e42e686df2e4230c4a5e8d150dee5c2c3d6880b105a204c994969b07220dca036c2b9006e11fc39784af0dd259fc356971717de462c036935b02020ecc6608c6d1a2a14f437098a1052a038a080c4af05722fbc374971700da0fa49ad83b3020204cc0a08ba2820312bc083855309e214f437098a10c6e21ac433923d124a18cc204829918022e52071d72d10cd01ae40193fc80cf01acaf586e92e2e006c2578f3517de01b45fc935b17be0ecc033406d99961bfc1f2813880cf15640359381011613c400d803714e257ac5ea853d170208e40338ef908fe157437b8299105e21ac43992e1177e1292035d5eb003601ac79a8bf680d757ac00d80371e6a027a033d5eb0ab2006c79a804517f900de08380372bd6014c79a8bea80a7156408386ad26ea01143bf8cf1175e33a462d96dd2d5233bca5e80e2806f008c01b804386961ba42ee810723164b543bf8baf0f12050c67840378dd2041caf5810125a9008e37481070ab24b54538877f18b5006e0458107003657ac01180370ab229c45854037806e1564538935b07662c1c23f86f30aca14f4370939b10ce628201bcbdb0dd21ab48c592d517a62dcc5e6866f30e614f447c82832d81008eaf5801b01160dfc011803717d2010a01bc6e92e2e1564379856506fe1d8c47a91710eb612bc399803731da30ac11a8bdb26b62fbc08e846317221a2c639403796ee2f6c0298bdc8047041c596808b2bd6041c5f4802317b62f9a00dc6ad0036022c3798565006e019cc39876324c62c44230874e80cf57ac47c88a50dc62dcc5e88559231601145e9952d02a100de00d808b0de61594399837f0ec623d48b880370cd61564af5804500d6019c93492e1046a2df4231806d16e9019e033866f15d101ae566810317e5019e1bf86f30aca1d8c47a9171242e11fc355872d11ee23e4452806b11a604ec1a9816f0d661034205816705420a8c021887111fa1e7c7168155101a4b2c033819f12f616043ca884310a21f4c0929253098213cc4d48f8d07a1019e206847f02aa27245be85810f2a62343d787d300ce04940ec846524a505be2bf982716f904ee319834c80d7206c55e40438de615943b188f522e2485c47b887110d22494319862b2a6633da01bc6e302de008c08395eb17cd008e379856506fe1d8c47e879f11ea45c447b887111f222944068107165a13c423b983d033e57ac5bc401b81161bcc2b2872d020e006c011829506fe549c3b188f522e263b456688c708fe2cb2011c08b031e1564335801b0d5a01143ac81930046168c622847f0baa19ac33797f11a6623e41e492cb00862c4401b91571705010e36f85651c0a04ec7c6806b1711008e045818f08fe1ab42ac804503261754011866f0ce61d24603402381161594379847f004605549cd88a10e5a010cb6088d711ee1894206840f1caa0a5c4634193959a051c632402390de21c490b88f7119e18ac021401b8de615943ad84af020e154c27884770dc22fa43358559031e14f40118899273606cc43398a128820ecc15d8d4d085e4974b7985890036295438e90f4831f156433581070d5a01143ac8b8b18aa315c0b5d6dd02a300dc588408b8aa61b8c59795eb1e6a022c0b5815102df1e2496a415182de19ac0a8416f8aa61ab45f48c5d171a317c0b796dd02f752f4588416b820e154c672809f19f1022e79a95eb0aa62cbc371866717b64dd40a8918b0d5a5c5c0458c6312ca05aa045c553165e12bc083873317d205bc381808b06324e4c0f48c0f0da905462a98bf10ab21ab40a8416b8dc212bc2a981072fee1cc414a8be9176e33fc11c85cf0dee1fbc0b58d0282df154c6318b8d179e317cb538c0482d7) (q (ReplayFast.packedGroup 6 0x1c6419f871d0e26000c2d787710eda004400a832d0ab60b4c09284750a76020ca5680170afe0124b19802100b6017414d807b0156017c07f803f25c21bec544407b853611cc5628cfd158d01760508ac1173a48d202dc03306fa02845838b090e7e13c437d886f097a0bf43104049802e01340248463160a0df4578404d82520a14753805e80930e6441d879b08c628c4077401588ea0d1c19f800b0e6a156c1a2853b065a020c00a802b802e00ac050805f01ca08e4142837d2e0500ae00b8a3111d6238c477880d247a1e7c0158a17050a0e7c01985150c6618ac61396cf13f2087c1ff85a91f4a22ac28b403395ee0df4585402b87320e6c7d091031faa04a41448287050a052c02680f909ee13c4488935c802f2bfc59a809f16262b440a686d900b900563698ff1193a062c8d7866903d5004638c8347067e002c3b687710f061cd42d7855b068a000c389871d1922332416480d905960aac5148011002a069c0b19879193a194c2148e410106307c00b802b06fa2bdc07297cd15e500ae58580a12f9a2c1a00bc96d21fe4184883846305cd005645a8427014e02fc21583e1002a4db2008c2a9055601ea001c54f002221ec00880170f060cfc1c7871d002200ac00180170f060cfcadd84550105005e38e80030022040439b8347067e1c64389802b19462ef41a280490ee21db42c28033116a521400b818d00b501b612097b103a209ac4ae4049874e020a01cc73702260092001c011067e1c74015944d0aee1c4ca9585550e3200cca42878510f656ec1c7855b0e6e2f043c68595065a20a4c0c876511fa1e7c1cd800305aa061c7d08ef3255a3f52001c02b0e321c4c008833f0e6e54ac5e0871d0aaa5134019878510f60e3cadd8577290a156c0368a290f1a1e142ca833f0e321c741968829303228240948765009223d447e85ff04e64e3c3cd879f03e600e49d38d25073617b4001808d02a263a404a406d8e3a1c4c008802b0aaa54ac3c68345116a5134019c7372ebe01b416a80d90a5606a2015c4150e6e00441a3871302a600cc015802f004a05540ae8329037e022421784eb14950576008815302aa05741a3834529de00cc015802f0f1a16dc0de8535030605fc66e8a7d039261f4b6d415d82a605540088347068a53bc19f887b071e1e143b8824124ea291c29a9053038e33720aac713002200cc39b802b004a149c28f968082a7153c008815309ca0d1c5239275065231ac0088345067e04043b894db1265054e2db84e482a31b645bf40fd8e564f6200dc01b01f901e600d8078828f006c6c0414580364caa0a1c01b3221050600d8d22827f006c0e5413b803607fa09cc01b172d04ce00d9326824b006c996411d803625ba083c01b12d5040600d878e81ff006c5a240ef80362c9a072c01b1601038600d8b508157006c59b40a180362c5204ac01b16d1024600d8378811f006c575405f80362b4a01fc01b16c5004600d803f00220de2024c04900be449c24b8f5680bf126c24a8f5a809322dc89540118e6e1c6402489dd02a6120c008404982f200fc38e94230486021c54680490f0649045de942107161a242c2805f04f209d45d5822b1c2a00b41f293a680bf006c5164049803600fca118a8d0e321c4c39b84e10e3a0cb402f878f1b0220a4ba19727009260641bd8359199249fc9d380030da223e447a88fd115e1e6c3cf88fb07320e6c1e3808f166a2b74a618b36811f1c64389873709c203842ca834b0a1e1c740dc87e50fba05b40468fdd1e32125c7ed408d81c20ffcbaa405f84863342024c09331ae14dc1b7841f08420ad401a403f809200fc3c2854f00be02348d384e52d6e021a046c54f00be5ab438c87130e6e138401f878500921c742118b2f128e59ccb7b8a8c80bf1c6401f87370b0a1dc42a7871309c21e1438e81330a56332402d815d1dfe49d48d38ec1010d016e1818082807f006c38c87130e6e138402d8d810f1e00fc0d585b72d6900fe00d805b0f1e012439b8719007e02240478a8d00be14ac2bb935519920c2c186891a80bf5adc27a403f8036016c3c7804901221c6401f85b701ca06040de80a12ce6053c2f795bb071e280a01fc01b011a016c6c081b10036016c3c787370e3a00fc664852b289900fe00d805b0f1e1b4c959801b0e3a024402d873700921e3c36993170e321c4c64785f12e860254a4281770a5a017c2cb83e506c656ec01f405f8da64c5c64b95d100bd0256a4287190da659cc64b830b029e0c340778272807f440c7d09101007e3bca024c22f2726006c38e805b045e02543c78d8101fe1cdc664852b0e261c6464794d90122329424489dd0eba02ac1a180492aa102ae54695bb071e52c488191051e96125c08340958e261cdc38c80ff191e024404a85270a463324b7b82d8812b03fc39b822f012a14ac05540958e3a1e1404a842301050256b7b809481ff016c38987190202047407f81250af204ce0d5815d069103fe39b80ff29b1049600d878f0b6e06aa08ec1012d69041e00d84b10656248c6508bd9187a313c6084101803608bc02d87371b0204049c98cc90a4a61bc3b78c4a820308bc39b851f01574e4c66440918c9a006c02d8d8102f2456202dc0ab0d2a1a4c04883430f1a1e0c39b87130e321c74a3780830606139c290851f0ca2098c66481010d8a016c2c883d73061) (ReplayFast.packedGroup 6 0x1cac00e8ad501b20104563847f0a821b641d0874711c6244448a923d174e2b0c248808311d221a4a2095850aba23b43ce8075119e1034207926d036e62841fb8077157a54fc55f862b0c66464c40a8c2b052a21b41c9839515a255b4a3c407781ee043c15c8115002a1f143e5984b0f22495c55f81c1042207ac6044071803a2b5406c85410db2010456386691e262b4432b98dd19ae23a456188690922020cc5083b30bd5010600e8ad50082195c1d08f1315a1010600e8ad5008201dc0414041958a007456a80d90a7e1d14474872b0db211e46868ac30b0e010455f807124e22b3a038d3d502620a6c5604041803a5bdc56a401d80e2007456198891592029448293e7159e034c5668e7f008234d2069c071003a2b0cc448ac9014a24149f38acf0ce61bc43348ac513da0f2c56040a580e2007456198891592029456786f127522b12052d27100e10076038801d010654ac56484cb0a822b1200ec75b003a257c5644071958e02940388ac8814b1d6c00e854f0106034c55e8641158203d42ad88a92dda02940b18875159903d63ad801d0106034c55e864115820dfc2a78415158e20ac925816311ea1e6c56281510cf219a43768ad081a71d6c00e8083158e2a9c56098a5158619dc3ad80711592007404186f31a922b4432b8ac50db25524c5a979f0ab603d45604071af462b12020c041159e1bc40388ac901a62b04562939930da2b0c0418503022e03f6a0e9423030660ca069c6730de227b456240718eb60074a95808280831c0c069850300822b242ba97430a96499c03896ad0256082a020c0d31a922b4432b92711586010456240d38eb6020c00e8ac90d3e257c56089011585007656a801d157e34d40698abd158a313c56082930db61bd42a1946708ea4ed2069cad5003a2afcbb08ac11aca2a6200ec59515aa03f40808ad1000a00742ad85670aca2b0c563841b1545007656286d901a6150c00e837f0de22b0452e8ace81fb2b54089980d0ab603f2089cad5158e159407ed2fb159e498c47a879b28e22b1206ccac901fa03644368ad081b303f406c846315861614b7b40fd8226603407e41138b0603f655f80e701b22b045638ac50a8633f2073c17901b71bf434493f528460e2c2c280a681b31a2446c401199720d1400840d395026252068c737067a034a064d633014d021e3a187450d464e72042c7710c7e021436993da810b1db43b886fd192210a40c8817500f64f74ab18089010a021cae98c16810b4f74360808522a6036c3924085a7ba47ccae9808501b65d42005c00b1741031e2a09402805745bc47588e911c6203440a919300565a6a062c1db112e2054a05916d06e60b0c11283fb1ebd02a62c28f373135029e9888032813b485c3cd873c80b32bfc04f8b35168605348d040338e46020cc31855b013a02a42318af1014e2bc401980588153153c04e96a30e46020c054953d0006001c84380c501de2c6c58c872b09e21bec23b86d90a866254879912b1cda238c17687ac818b027439180bf88c6020a054c09d0e46020c0548af315ee2bc476a80e481530274c31855b0e46020c054803308c6016609d8b0501de2c6458e829b0cae1b6423c805924d500ce1be803301422c1476a8b068153020c053c0a708c603ba053c13b0cae118c49a893116322c7456186d9312a11e4be688eb11d2238c0b1880d102a48f49f7916715b62f5c319862b056e0cbc68980fd28ea6234900821f2c8d0276c31855b15fe027c5928b35013a2d3c0e68ad0813b027c3918083166a150ca9e8b4319fa056421a93b4811b06a40d680e70241022636982b5120600d203dc73507120ab446f8243283a508c4c380c702ea05c4103803500f60fac66483a9085d01eea11898711be017483c977307120ab4b0081790306062412180c7283a5bdc39a960500f60224ade81fd027222fc04e8dc31e3e3c741c8824a8113508c83c818903061cd446f805d04865bdc03d96050a2605c44c38389055a031cbb996011d1a08040bc941d0d120bac1a5875b265e0a3c8a980d1093a020c09f84551102225474f838507fe20d203dc71909bd017637e87852441016e918942080a3229440682850c6618ac205840f2d9e0dac9064049887a23ac45792cb095e48ec588860b1f1a17e42fd85e5292a5384666403bb02a1822017c65f0db2094cc5985e9012e58d41da974c805708e432f85f519f500a60188029025a1f3200bc98f0105005607b92fd2e690046369848d2c2e46ba005c5af067e000c38987190e3a002c080858f0b1a316400a9379002e00941c78010804b3244153828d2eb5005e054844f09d21b3424382ef1926091cc3c40158b5e002c08080030b1e1634991843d0d1a0cfc38987190e3a1a5c3a995bb002a291c227801709d21b3422587d8802f137c9eb93771ca236dc72b8d671ca600bc028803b1ae632bc10c8df2802b163c62c858d0ea6004619f95bb087a19943ec841108b20f741ed859f017e5584b3982d312d9002e2d78347067e000c38987190e3a1cd43c187710eda002c0088a47033a06149e98347037e49d42ad833f0a760cb40418015059211d40154015833a065c5f291af0da60aa412a8015074a0324012401589d21d442c540118e321dc439a834500061c4c008801506e21b4c8e893d32ac60f3431f8c8f03163aa406240158f06)))) (q (q (ReplayFast.packedGroup 6 0x49d480c89a1121a0d0401f8c4b2959012e1c686fd0e6a1b9c19f895b19a632ec50f4043808635240384043a49e161c00989cd0142010c0708d491e261e0c01f804b011e21b4072829b0e5e020c055885f08f25da436e937b0129012e92785870026010c0708d49010602acbb48885102a21b44e680a1052a3c4c01f80e5065e0dcc02f4043939a1e0c6a48083015602bc07f84f10142237c02f80e514564b8492780bb012a20b42ad888f0025006612082450071004e00c801316510066077804f0106013458c989511c6458400c8c7d00962422009cac300260134346807b2ee62bc4077804f0106013458c989511d220542a1804315b62f5c19794751a26074ca568b20809b004c027808301de2c940268b190a86012402a8b2911c602bc9888783249e48f458e80050ab6459c1ad84090cca015a026cb2516362c6423b804f010613c40268b290de631f402180ef0a8602d443884bb0792028cc5083b3268e011c5908a9d16450136027801326221e0c92780050b160d6c209404380ce03ba009c0ef009e020c58c947111d221c443485430db20184594873500862b6c373804d05d60e34b7b80dd0ab62c8c0098b1b28821bdc27640138e6a0e3400996f6809b03bc58c86d9009a2c12021c0ef16321b640308b29160a010c026caf12e8e2b0a021cb1901de1b6414a804f010651c447488150086238c91e88eb101a24d449896f710da156c5928657297a2c8cba48b1b2f7e2c74be6916702ca18cc020804d0056648c0eb81d52d9e183c2c094dc80c32c141bf80ef009e020c58c801928e22c6c63e88e30de656da027c0ef009e2bc40308b05010e2ca403397a4810f013c5788061160a0a6c07787850e4661048d98b1b269e1bec89c855b163a188458c40619632013c57880ef1a922c9436c98dd11c64584b61805d1651013e0778d49164a195c02780611652606452e94230a322c6402486d92a9205e421840678db22c62030c3890e45013e02788231651013e6a48b2501de2c1430f8ac2809745848c9926331522c8c52e8b04809300642ca80492a56012c027806115e60e0458c80873145018600c80492a56012c0278541018e132c4718af1247a45845fd838102e61bd48fc8b0515b618acc578eb6809f2bdc5968b1d0db2013c564404b80320124a95806100962bdc06c8b2d11ea1b643cd97a50e822c2c32983ca8097018400c80490b2a012c0338af31cc6021e6a4801d95e60e0449e8939166a046c00e40678de2173c3ad872d0db2150423c80c711d623a447188af11a648f48b08291244a398c1bd95bb0d16090c1b781630a3610240e283cb1a6e2bfc334906280c34f9c00c404b80922bf459983810dea1b64bcf97a516ce071458840498092019c00c927105d6012c5b38087283a508c03080b6810f19bc024806724e210f4c0b837f01d62b3a025cd49003101260258049297a2c8c4708b3280cf0064025872d0b9e1bc40338087160e1b6423c80c711d623a447188af11a64584148922506f61a2c2bd870f1fda4d4c06583c907b617f40f9814f0645021e00c942320f25074030c1830a0660ca024c04b0092132c2f980190b2a2c6403080c711d6238c91e942302c63adc6a48b2500a20072024c04b00ce19cc3788541160e007432f8049163215b4aa486db2aba2b72024c04b00ce1504583824f0091019e339837f01d60072030c0610996150458385db003901865828b1916461bc460c4049803201245878d4920f200740308b608093006417593150dae019c0248d491625019e00c9271262a238c8b082ad00ce0dec28180fd26d1019e28c8019244a47ec6a48b668097019c59686d90096181400c8d49297a2d3c5a686f12f3d019ea95801880970bac00c804b010e2cb436c80671a922d3a033c66f0cae019caa44087860e0062025c0190ab6508c83c8183046500663ad808300961ce4043813f00aa238c8b080f505d603dc08981150ab6090ca11941d20f2060c6498083020200645a74115a4c61912089c0830096021c09f805511c648f407a85612e7e227207bc2eb192a498c48f86452752297428c40f58106021c09f805511c6458491e804b01ea325493198ab3196247a07ac083010e04fc02a88e322c203d407b856124c662ac9388afc81ef33ac57b9555169d03d602a88e322c203d499180d881eb015447191610ac2498cc55932315f903665a68e6315ed021ea81804a80ab51c44668ac48097020c02588f522e21e6c07a9471160e0dfc34f915f165a058c2418ab902822a64579404b81061d6c07b813f01b20154025923b010e238c8c998a91616132c58240558eb656ec4dd805481ef020c3ad80f72b760dfc08998891609044e2b3926316224bec0ab40f7a44a609407b86d928e2150c471919302262c14bd28af115722b6cc768ac2822745d49388163162226cca128afd15722b9a07bcb3312322c6207ac79b28e22c1c56e837f1555036606c8b2d0c0a2d34914947081b3158404e869f11ea63fa069c1b3025d029652e8b4080ef0dc400240718e6a493c3c193110cca123c0934041958a01c40208ac7003a2b5406c85410db20e843a388e3247a2e9c56188ed0f3a23a44348acd0b9a11fc48a89110e56124404188cf0aba49b4a2098a12b0a01d4206840f036e0fdc0b18077157a54fc55f80a528462b02052cacd0b9a) (q (ReplayFast.packedGroup 6 0x8a056c68b04ee19a4228407ba3b25ce2027c03300be011407280712d4e023c1538739274e1bfc37783ad1c620114072803300be5a9c04780710412013c9f9403380e20394019807b011e03340f280ad00e20dc41334079808a0e04a9788cb0cee004c056841b00f204ca03dc2b900f658040664079808601141c088cb244a01e400d93e7012901ee025804500f6025433995ed04fe03aa038c0e5008a0e0437a811d014201c48fd88f911ea23f440688a522e21e7c0cf806080e3011407280a100e2025433997f900c101c602280b50106017cbfc81370cee1594009927101fd002e346800a803b1a3400e401780e2005a012c025002d03ce20b801681e31a340a340ef90da005a076c68d028503ae485801681cf1a6c00b40dd99a2005a06dc68d2dc103364aa801681970d9400b4047808e005a062cf13002d02f66418016816b352400b40ad9936005a04dc55f002d02366498016810f1a34b484085a5f6005a040d347002d01ee989801680bb1a34080405b8f06005a025c67f002d010633280168067198400b402782f21a340058b530cae058c59c854117321554471923d26e65c1475b855b0026102453683cb2df619a40c08187031a0034a2680bd0e3a32e2005c6892ee601ec1c581310ab6039c02e80330eb6005c0228083014e020403086eb0796008447488e30cd2205491e846b0016058c01395850a2e4fdc4a18b3f15be1a9c35a84810189009e5708b4b065e012a005c6fd07161a24098805d0016005c630807b014e009c03082850102016c21e80330e725084c6b86c10da60ad4042809b130a3f3c8668f93089e35cc07c90c50be60432013c3cb0486064401393dd034a10a4c6b82b5095a021c02080348067039c0198491027d02168a98c2d24ea0232019c05d071604c42c5807b2c661a2401940738db62742020c44f07be02d2005d1590d121c8c37e80170ef21df400580850106118c008c3cb0025002e0bc86fd0efa002c391875b002e41e402280810b1604fc020910500b600841428fa721560bd48a9936f21c1002eab186fd0e721b9c64883cd23a24f4c64782130c7e191c05687790efa00d403983a9001610e40c3950b002101a632a8068818715b42cd40658a7a019205fc6e701b900a6387802881470dc4061409f81e21aea04dc38b01d901662e6815a807719a40f2803a809f05c4007404b85260dca00bcb35013e032c2a1805511c6464c474896312ce005c1a586d90e5601640a68aff27961dac14d823d047e012c5b393d508f211f423d96988097013c025868900b2020404f80cb0a860154471919315fe005c1a5814d0ed6189c9e58163017e004c6869865169d0206b19803280b3012c027809f0196150c02a88e3247a5efc1c68b4f2c6611e42dc80128097013c04f80cb0a860154474801706962d0c02c84f100962ba414a97490e91012eb7b88df0e6a256c04d804a809f027c065854300aa238c8c99161002e16545b78049010262a200bc01702c6013c05180db1625028e589804f002e058c04f9423284249041c58689169e0a442ad862115fe029c37d95ef1685013e04f80cb0a861b643a188e911c6033406585950146013a066d249013e032c2a186d90e86238c474804f90e203345b74017802e492404f80cb0a862c4c51888e911c621c40668b6f0dfa0e2c34497b1009d033604f86d900922d0c23b80cc802f2d3c04f80cb0a8616545898a3111c648f4ac293731686005caf780a281b30e1ca0e9130819b4584379809f249604d4c55926306f60a4457f812316cd032e04180cd0f0a032cb5d8b428197032c066805d16261e1425788df00b10336065809f0db22dbc02494031686238cbd186f322c2464c5a792050a96004c13898a52e4e194c589874f02c65f5cc5a40cb813e1b6429d8541169e54ac20a8b43019a017406598a516de0decc0c80410de65e42066c09f0a822d3c066878511fd0336589809f0a822d3ca958b430a761b645b786f30e9e0104bc897c32e526062065c1790a6d02fe2c391ec80b7601c02d4017a492005a05dc39511c902de3439154816b35cc13e40af8b02459a051c25716dd02260418b390a860112043c2b3011101b606680f2808b010c02240618082017a026c1452a56006a021c04d0e461e1402e838d0d12493405080e50086027c003805f2dfe06cc9b1404d809a03fc03680a1010e039414d87310086027c0518013311249c4070805f012a02ac97087a10b9e1be423c882d03a6018446940a3808602fc04f4087809a03fc03680a10106010c04f96f72f7e161c0708013081619c4a5e80950b9e02acbb488873052017a036c68900860e2caf7804f80f600ca026c04f01c2017c0418043013e153c07380a1010e1b4c363804d01ca1e8423181d30026161403684e4809b013c0708083015613c407384150086027c25780070d120e34025804c810f013c070854f3106010c04f80678106015e2318012809f020c28784af0086027c055813f09e2013c07284630026015c02f808f00ce222c93992e12ee60282033c043013e118c009805f00ae023c23f88cf2b0a18bc0b1972f01421e84b9081d300c31b74a56803e80af11fc3978043013e017c1428103027a00fc12780a0809f010c04f80070d125bdc1c6848f009601ec026c08f0086027c02f82850e6a028404890a922a6) (ReplayFast.packedGroup 6 0x4404182390696006c36c94710a8623a4434887100420dec1bf8b4708ee5104c5084f1076600c42ad8c9f19ce1cdc4da83c900460ae405f8b6b0dee5cdc25f402380320004008834b00c62bb402e802b03b6008a018c001010651c447488690a861b645a398a107660dec05d881103a60c4c031811100ba008e0408b648043000400880830032006ca3888e910e221a42a186d905d608e432f95db02fa639c35a86af02c600845a3944109e22efc00c80110106156cb408ce68043004404180010032006caed86af0cbe150c36c861f0e2e4fac2b280851681006e0008b3916560dfc2b286628033006c00c8011010600840118af3005b30fcb7b8d2d2dad008e00096ff06fa0a6c2d384728043000407780c515e638a4598401b80360004008808328e2238c8c9923d0db25d1c00c86e705721cd411c834b004600849a8820f0dfa156c1bd834f05221abc36a8d39005a13c457a97c725ae632a016c00128e223b43ce88e910e221a42a186d9094e16acb9b81b3245e00dc57a40238046006c008801904720004041947111d221a4475880d0a861b640778285184e5b3c0e98c090166043c0d184ab076610ba011c0010022020ca3888eb101a1b64ba3801904720014010806b00b5008602d802100ad006e00086d92e8e00641a584750d6a11e423b8c3f2bb62bdc57a80d706f654f200cc01100322b741a5808300c6024402d80010db25d1c56b870928e223a443488eb101a150c11c865f050a5b3c23180b300260e34b7b96332f62156c56f8ae12f9a49b4bb5944080330d2c00080110106018c11c865f0db645bc015829511e2076cba388e911c6058c8c9969b06f6006402d8463002602dcb1980a90ab611ac00d8023297a00b2011c0010cbe08e4478916f11d6203414296cf012e238c91e802b007a076c0ea816522ce008cb1a840d12ae5d32016d76f0001008e000974f0055006e0008b2b165a2cc420e89650dee2cca00cc37b0696035c053802100b5004605a80110e460dec3c2834b00020a1446f80630c46022c373883b000e0e6419682c48023000405a861f023e0d2c000806316721b64ba38c2f1605003e0008049023d0006008834b0036024400d800f0e6e000400c80df2a0a1e2cb6b4019801e008c2a7801880470004381800f0e6e228c244833f15721b9c22f96b701aa014cb6b4019801e000438187371146122400c82a5067e2ae400d8023005a0b94b5b968f019e00e41748326805b1cdc45184890032122c1528ab905ba06a4aa2832701aa09ac06780b10071008e008805f001e011405989830135006e008800f0e6e000438180450036023c55c833f054a228c06893fd064e12248e681d301aa117c01c837b019e038c04a826d04d609949128651016223e432980b3101a12a402f401b800a006c0218011001e011402e952b01fe2fa4055401b802200040228085012a041403040118142003c0bc94230001003e022800f016a04cc0008085012a498c47a9171242e23e4406804b00be038408e8107002202841bf82392a22235435a82a3054204fc28a86250b0262343d7963504a209fc05e401180820f2c079400f805a0114337804301c2000402f800f06fe0044050801b14ba1464a11875f0156058c084400f80be003c0708001023a01140118013314623e447a88fd101a22948b8879f033e0284a5e8519284602ac0b18479018500b600780e10816004c02f801100470a14000811d008a48ec04a8069244a00fc47c88f511fa19a440688a522e21e7c1e5819f01410046000804506fe028452e83cb012a19a401f952d2dba182c46488c5011e22b48b08a82801f011407080ff0086003cc3b80130156004404180650792104460040118b2a017c02280e101fe003c05a97f130ea014447c400f81fe03840008703023a041c022853b027604fc05a97f111f223d447e92cb101a22948b8879f00be067c14280a10e720ab4004808f0232046c01f837b295a1bbcb0086bc80130cfc1b88cdf134e32b4b47803b0f0100060728071000200fc2e6800901561b7400780ff08ee01141c086f50e5a010403c88f710e2234c05a808309e215948f484bd07920bfc02380951a7a0042007c0ab001201c439c80e5001e1b9c153804100f223d490b802301061c0428e828d01c20234bb480128047002405a400f8156000401f807101ca023c007847508f24ed4070400f808a1bd4396805900c1002605580e5000200fc02286f5070247ec47a872d0012023c468829311ee17340388d2b08ee0384a8180fe8013011407286f5070247ec47c88a5000200fc00780090129003ea968060801301c49f987390dfe1b9c64782a70daa1a149d396ef075a08240074001809e00048d294ac8003039402180450dea0e0401991fb11f2017c0278095050a196445d88f5242e216cb53808f00e2008c016801308c6020c5f78669295a013405581e50002021cbb380e1081611e4c584001808a010c009846301060134233861107fe0a14337811d020e000407880091b6a03ec2fb85b30b6e430c0b48ffc8013004c0609485001210dc3b38409088e03fa016c24f00e1008e07280450066017cb53808f004600b401884ea80470394022803300be013cb53808f0dce01ec345807104860a9c39c80ad0046100c63940238dce17ac2f7863d01b6079c22d878709aa))) (q (ReplayFast.packedGroup 6 0x1b9400983b303a66284a3a8b47160615a4046400b8002001405a8083027601544719161000e000c00d801100923504c559263001600543508114801700a45844009800e000c0068b52800f0014001805b00c6001402d930e800b000400180070016002457686db298623a440a8005160651d40e981111049001600280070016002459c8001001e2d4c2a080ed055a03641bd93dd2846009c14540058012000c003800b001e2d4c0068b3901da0014387807f0dca1c7a007d7a1000d0026003800b0002002400782eb00920064c6e88e322c2005c2ad8d41070e19f200cc0030035003e001801b00020024041866f0cae637403e88e322c25b0c01040098cde000400180090036003a00bd26330e200a2007d20100c1002600380010012005c1c0800f0db6252437986f1009200a2007c01707020024003800100062b5c52e8519001e252200bc0090006000400c86ce8013001c00180230012007400b86f315bd007600086570db65e7cb4292ed0de600a2004c0230012001c00094c311c645841c0837b0ab6007400f942320f200940c1944c804b001c1c080012986238c8b0837b003a007c83c94230e060ab42ad85552bf60c940c180e8803f2bd4bf88af6803b156c33e8006802f19bc0008657000600249cb800f8db22b72004c007000600041c08ad7297a012457389170c1602e43728ae4800f000432b800300222b6436d80070106002458b866f00fa005a004c00300222b6400086fd0d12003c577806100e60024966400fadee0184004c011000e020c000800315b2530c471923d11d620341428463002616142c38b0b161214fc4678633184e4ca40e994ad161d001e000800300222b64a6188e322c2001c57796c3162e1e1403140078002000c0088ad92986238c8b086db0e06001c2aa85091ab2140c5838b1716125e8c379920530e22c2cbcf80130ab65bb404f96ad06f61a2c8bb810b22fe52f410387290069001e0088823162e1c0c000800315b2530c4719161000e2c3c37294bd1622498c2ad8061298623bc3cf8725289a0cb406940078002000c0088ad9298623ac45280612a5a05ea001c0110012003c00e8b17005a018400080110012007c587931511d6229400e8b17001e1b9ca968b110d02599cb77800301061e146ac956880070044004801d162e007c587800f00024c5447588a52a5a2c4434096ef2cce1b9c2318013302e112400395690006009429f8b0a804b000400782850022002400f8b0f262a23ac45284630026007458b952d16221a0447488710dae2bbc3739667302e11241e48b09065a000c37d92ef161611fc2ae8c7905fa130200fc0110012007458b8735001e1b9c000801f0f0a01841428bef2e7252b458383c303a61b64408823500ce1a1c639401f8022002400e8b170dfa001433486e70e420b4ca55401d8eb6003c00480110002007457795bb11e65a1200ec0110012008c58486f30eb6003c15c8001160e1b6453497a32f3e25240418b0b06f615bc0a480130f265b5a007c0110012003c58b8001002a005e0248b08802b00544719161016a020c008856524c662ac588808515dd005600080b501060044a388b06801f02d402d8005003e005a004c02500020dc4002811f001e00acbb08739014601bc0048b2d16761b64379979f06f65414675400980020dc4002802b004a047c0078595002a00bc0638b2b2fe2002400e402f8cde238c8b092f32d8641e457a402b816a0092014c0a515e90096012800b00ba01da012d77306e2020cbb082a70e7200543738025060600a409f911d0b42406a014cc210b1900960518371054e49d49d680cb01ce4fc200ac02b2ec20004014808300560054bb9853b0dce0dc4002805500922ce4078870109f6238c5a9847902c6009491e87750a2d00ae0148083002a0044000802b005e153c585803125ae004c4d58061039a2c1a018c011010614ec00080311622015458388e308f248f42dc9271002500c60088aef005624a449680830a76000439586f90d12032402a8b0711d2238c36c8479247a0a749ea829f00b60184c91837b07fe1b646949235036e06d411285a1015e1e62017c015005200ac041853b0022000461f8ab908ea2c2c02a88e3247a16e4bb68012805700440008049162d00a600a8029002200040078049162e237c0454029802a0dc40078004802b15542a780290a760ae40088001010600ac5848b0b013a226c03a8055160e23a447186d910d248f4a209583119e103c00a402b86e20014bb9858d27e6062c0c28cdf0e3a139a014c0110a9e15540418d412ee66332011c0490001004600880608043012457a401b8002006636c8c0c80230064000801101060d2c01095bb0c4623d4011804900361b64aed97470d5e3b4457a402380022ce43bb8b02804300640008011010608e4010804912ee25cc59c86d928e223ac47192cb101a48f40148ab900462d4c1bd97692bb605f400982a305421a2c01581d3184e2174017827f01d62d92015c33f0dce35e49fe402980320004008834b00c62bb402e802b03b6074c0668b64804700040418049167251c4471923d11d221a4475880d0db2022455c8b532ed211e400980230766128c27796d680470cfc014870f01321a2c32f835d00da00d4122827904fe204412881d301664ff460481890959008617580190002) (q (ReplayFast.packedGroup 2 0x31fc049808c8003002c00480070006006c0028001016a020c0088b17167202245a3947111d221a4c5083b302f2010423481e318fd002e0008005000e01240088b170012090c06e4009800e000c00d8005000202d404180110276015447488e310d2205491e800b162e2bb459c8b5300121ce4bb48081019a) (ReplayFast.packedGroup 0 0x280110016000400180151611000e0048007000a02d40bc87370a9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37980 : (runProg 6 (evenMask 217) (s37980,get4 s37980 0) p37980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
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
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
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
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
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
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h40 h64 h78 h79 h86 h87 h96 h102 h104 h106 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37980 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,Z7430,(R u1 Z4 1)⟩,⟨(R u87 Z948 87),Z4389,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u4 Z1838 4),Z5422,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2659,(R Z6453 u30 30),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z166 68),Z3733,(R Z7577 u64 64),(R u68 Z166 68)⟩,⟨(R u32 Z1193 32),Z4656,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2102 57),Z5725,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2843 117),(R Z6704 u116 116),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3899 u15 15) u79 79),(R Z7734 u30 30),(R u65 Z422 65)⟩,⟨Z1358,(R (R Z4964 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2273,Z5848,Z2273,Z2273⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7030 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4132 u86 86),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1560 32),(R Z5087 u86 86),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2438,(R Z6194 u30 30),Z2438,Z2438⟩,⟨Z3292,Z7212,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3583,(R (R Z7452 u30 30) u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),Z4536,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1917 117),Z5486,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2722 53),Z6524,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3775,(R Z7642 u64 64),(R u1 Z193 1)⟩,⟨(R u57 Z1253 57),Z4687,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2156,(R Z5759 u106 106),Z2156,Z2156⟩,⟨(R (R Z2911 u104 104) u116 116),Z6784,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4061 u15 15) u79 79),(R (R Z7767 u30 30) u64 64),(R Z490 u106 106)⟩,⟨Z1388,(R (R Z5006 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2323,Z5958,Z2323,Z2323⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z7072 u30 30),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4171 u86 86),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1659,(R (R Z5155 u86 86) u106 106),Z1659,Z1659⟩,⟨(R u40 Z2463 40),Z6284,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3341,(R Z7248 u30 30),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3620,(R Z7486 u116 116),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4584 u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u40 Z1984 40),(R Z5544 u106 106),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u117 Z2742 117),(R Z6560 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z281,Z3806,(R Z7666 u64 64),Z281⟩,⟨(R Z1311 u30 30),(R (R (R Z4907 u15 15) u79 79) u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2215,(R Z5785 u106 106),Z2215,Z2215⟩,⟨(R u121 Z2934 121),(R (R Z6883 u64 64) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4086 u15 15) u79 79),(R (R Z7832 u64 64) u116 116),(R u4 Z555 4)⟩,⟨(R u124 Z1429 124),(R (R Z5024 u15 15) u79 79),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2354,Z6046,Z2354,Z2354⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7117 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z811,Z4289,Z811,Z811⟩,⟨(R Z1738 u38 38),(R Z5185 u86 86),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2501 u104 104),Z6330,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3386,(R (R Z7292 u64 64) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3691,(R Z7522 u30 30),(R u4 Z147 4)⟩,⟨(R u87 Z1164 87),Z4620,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u40 Z2036 40),Z5570,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u117 Z2780 117),Z6634,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3868,(R Z7693 u30 30),(R u4 Z351 4)⟩,⟨Z1336,(R (R Z4944 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2235,Z5819,Z2235,Z2235⟩,⟨(R u57 Z2956 57),Z6959,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4104 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1479,(R (R Z5043 u15 15) u79 79),Z1479,Z1479⟩,⟨Z2404,Z6122,Z2404,Z2404⟩,⟨(R Z3233 u64 64),(R Z7157 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z892,Z4342,Z892,Z892⟩,⟨Z1805,Z5384,Z1805,Z1805⟩,⟨Z2580,Z6370,Z2580,Z2580⟩,⟨Z3445,(R Z7396 u64 64),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3527,(R Z7434 u30 30),(R u1 Z11 1)⟩,⟨(R u87 Z956 87),Z4406,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1871,Z5429,Z1871,Z1871⟩,⟨Z2665,Z6462,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z170 68),Z3739,(R Z7588 u30 30),(R u68 Z170 68)⟩,⟨(R u32 Z1202 32),Z4666,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2126 121),Z5732,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6730 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3934 u106 106),(R (R Z7740 u30 30) u64 64),(R u65 Z430 65)⟩,⟨Z1367,(R (R Z4970 u15 15) u79 79),Z1367,Z1367⟩,⟨(R u124 Z2285 124),Z5855,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u121 Z3038 121),(R Z7035 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4148 u86 86),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1592,(R Z5104 u86 86),Z1592,Z1592⟩,⟨Z2448,Z6222,Z2448,Z2448⟩,⟨(R u124 Z3301 124),Z7224,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R Z7459 u116 116),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),Z4549,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u102 Z1967 102),Z5498,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u53 Z2726 53),(R Z6534 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3782,(R Z7647 u30 30),(R u65 Z212 65)⟩,⟨(R u121 Z1270 121),Z4701,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2160,(R Z5764 u106 106),Z2160,Z2160⟩,⟨(R u57 Z2918 57),(R Z6819 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z517,(R (R Z4065 u15 15) u79 79),(R Z7781 u64 64),Z517⟩,⟨Z1392,(R (R Z5011 u15 15) u79 79),Z1392,Z1392⟩,⟨Z2330,Z5978,Z2330,Z2330⟩,⟨(R u124 (R Z3104 u116 116) 124),(R Z7081 u64 64),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4182 u86 86),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u65 Z1694 65),(R Z5165 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u40 Z2472 40),Z6302,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3355,(R Z7254 u30 30),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3637,Z7501,Z88⟩,⟨(R u117 Z1069 117),(R Z4588 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2016,(R Z5550 u106 106),Z2016,Z2016⟩,⟨(R u117 Z2747 117),(R (R Z6566 u30 30) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u87 Z310 87),Z3828,(R Z7671 u116 116),(R u87 Z310 87)⟩,⟨Z1316,(R (R (R Z4913 u15 15) u79 79) u86 86),Z1316,Z1316⟩,⟨Z2220,Z5794,Z2220,Z2220⟩,⟨(R u121 Z2938 121),Z6904,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4090 u15 15) u79 79),(R Z7847 u64 64),(R u4 Z563 4)⟩,⟨(R Z1441 u96 96),(R (R Z5029 u15 15) u79 79),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u102 Z2376 102),Z6082,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3199,(R Z7127 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z843 65),Z4297,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R Z5192 u86 86),Z1765,Z1765⟩,⟨(R Z2505 u104 104),Z6338,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3415,Z7332,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3710,(R Z7545 u64 64),(R u4 Z153 4)⟩,⟨(R u87 Z1169 87),Z4630,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u40 Z2047 40),Z5580,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z6646 u116 116),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3876,Z7701,(R u68 Z365 68)⟩,⟨Z1340,(R (R Z4948 u15 15) u79 79),Z1340,Z1340⟩,⟨Z2239,Z5827,Z2239,Z2239⟩,⟨(R u121 Z2977 121),(R Z6972 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4108 u15 15) u79 79),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1496,(R (R Z5049 u15 15) u79 79),Z1496,Z1496⟩,⟨Z2412,Z6142,Z2412,Z2412⟩,⟨Z3243,(R Z7170 u116 116),Z3243,Z3243⟩⟩,⟨⟨(R Z911 u86 86),Z4352,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1815,Z5395,Z1815,Z1815⟩,⟨Z2585,(R Z6394 u116 116),Z2585,Z2585⟩,⟨Z3471,Z7402,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3534,Z7441,(R u1 Z15 1)⟩,⟨Z970,(R Z4516 u106 106),Z970,Z970⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z5464 u106 106),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2673,(R Z6486 u116 116),Z2673,Z2673⟩⟩,⟨⟨(R u68 Z174 68),Z3750,Z7615,(R u68 Z174 68)⟩,⟨Z1235,Z4672,Z1235,Z1235⟩,⟨Z2140,Z5737,Z2140,Z2140⟩,⟨(R Z2881 u64 64),Z6740,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z450,(R (R (R Z4049 u15 15) u79 79) u86 86),(R Z7749 u30 30),Z450⟩,⟨Z1373,(R (R Z4974 u15 15) u79 79),Z1373,Z1373⟩,⟨Z2299,Z5862,Z2299,Z2299⟩,⟨(R u124 Z3084 124),Z7048,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4156 u86 86),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1611 32),(R (R Z5138 u86 86) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2452 u79 79),Z6236,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3317,Z7231,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R Z7473 u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R Z4553 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5505,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u53 Z2732 53),(R Z6542 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z225,Z3793,(R (R Z7651 u30 30) u64 64),Z225⟩,⟨(R u121 Z1277 121),Z4717,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,(R Z5770 u106 106),Z2194,Z2194⟩,⟨(R u57 Z2926 57),(R Z6829 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4077 u15 15) u79 79),(R Z7793 u64 64),(R Z541 u79 79)⟩,⟨Z1396,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1396,Z1396⟩,⟨Z2342,(R Z5990 u30 30),Z2342,Z2342⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7091,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4188 u86 86),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1706,(R Z5173 u86 86),Z1706,Z1706⟩,⟨Z2484,(R Z6310 u30 30),Z2484,Z2484⟩,⟨Z3373,Z7269,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3644,Z7508,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1100 u30 30),Z4594,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2022,Z5558,Z2022,Z2022⟩,⟨(R u117 Z2752 117),Z6576,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z334,Z3835,(R Z7681 u64 64),Z334⟩,⟨Z1322,(R (R (R Z4917 u15 15) u79 79) u86 86),Z1322,Z1322⟩,⟨Z2224,Z5800,Z2224,Z2224⟩,⟨(R u121 Z2943 121),Z6914,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4095 u15 15) u79 79),(R (R Z7852 u64 64) u116 116),(R u68 Z577 68)⟩,⟨(R Z1470 u30 30),(R (R Z5034 u15 15) u79 79),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u78 Z2384 78),(R Z6094 u116 116),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3205,(R Z7133 u30 30),Z3205,Z3205⟩⟩,⟨⟨Z859,Z4311,Z859,Z859⟩,⟨Z1788,Z5334,Z1788,Z1788⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6346 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3422,Z7340,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3719,(R Z7562 u116 116),(R u4 Z157 4)⟩,⟨(R u87 Z1175 87),Z4642,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u40 Z2055 40),(R Z5708 u106 106),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u53 Z2809 53),Z6678,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3880,Z7715,(R u68 Z377 68)⟩,⟨Z1344,(R (R Z4955 u15 15) u79 79),Z1344,Z1344⟩,⟨Z2243,Z5834,Z2243,Z2243⟩,⟨(R u57 Z3010 57),(R Z6991 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4116 u15 15) u79 79),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u78 Z1532 78),(R (R Z5056 u15 15) u79 79),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2423 u15 15),(R Z6166 u64 64),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3247,Z7190,Z3247,Z3247⟩⟩,⟨⟨(R Z916 u86 86),Z4362,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u40 (R u4 Z1825 4) 40),Z5402,(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨Z2611,(R Z6410 u30 30),Z2611,Z2611⟩,⟨Z3481,Z7415,Z3481,Z3481⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R Z7448 u30 30),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),Z4522,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1909 117),Z5476,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2690 u60 60),(R Z6492 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u1 Z181 1),Z3758,Z7638,(R u1 Z181 1)⟩,⟨(R u57 Z1245 57),Z4677,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2150,Z5749,Z2150,Z2150⟩,⟨(R Z2907 u116 116),Z6761,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z464,(R (R Z4057 u15 15) u79 79),(R Z7760 u30 30),Z464⟩,⟨Z1379,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1379,Z1379⟩,⟨Z2319,Z5871,Z2319,Z2319⟩,⟨(R u124 Z3091 124),(R Z7066 u116 116),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4164 u86 86),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5150 u86 86) u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u40 Z2456 40),(R Z6254 u30 30),(R u40 Z2456 40),(R u40 Z2456 40)⟩,⟨Z3323,(R Z7238 u30 30),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3614,(R Z7482 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4565 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z1975 102),Z5540,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u117 Z2738 117),(R Z6554 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z3799,(R Z7658 u116 116),(R (R Z253 u14 14) u38 38)⟩,⟨Z1288,Z4731,Z1288,Z1288⟩,⟨Z2209,(R Z5778 u106 106),Z2209,Z2209⟩,⟨(R u121 Z2930 121),(R Z6855 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z546,(R (R (R Z4081 u15 15) u79 79) u106 106),Z7827,Z546⟩,⟨(R u32 Z1406 32),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2347,(R Z6022 u116 116),Z2347,Z2347⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7108 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4272,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1734 u38 38),(R Z5178 u86 86),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2492,Z6318,Z2492,Z2492⟩,⟨Z3380,Z7287,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3651,Z7514,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1158 87),Z4608,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R Z2026 u104 104),Z5564,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u53 Z2757 53),Z6602,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),Z3841,(R Z7686 u64 64),(R u40 (R u4 Z341 4) 40)⟩,⟨Z1329,(R (R Z4938 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2230,Z5812,Z2230,Z2230⟩,⟨(R u57 Z2952 57),Z6934,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4100 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1474,(R (R Z5038 u15 15) u79 79),Z1474,Z1474⟩,⟨(R u102 (R u78 Z2394 78) 102),Z6110,(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,⟨Z3209,Z7140,Z3209,Z3209⟩⟩,⟨⟨Z877,(R Z4332 u106 106),Z877,Z877⟩,⟨Z1793,(R Z5373 u106 106),Z1793,Z1793⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6358,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3428,(R Z7369 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3726,(R Z7568 u30 30),(R u68 Z162 68)⟩,⟨(R u87 Z1179 87),Z4648,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u57 Z2089 57),(R Z5716 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2833 117),Z6692,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3884,(R Z7729 u64 64),(R u1 Z398 1)⟩,⟨Z1349,(R (R Z4959 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2264,Z5842,Z2264,Z2264⟩,⟨(R u57 Z3014 57),(R Z7015 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4120 u15 15) u79 79),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5080 u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2430,Z6182,Z2430,Z2430⟩,⟨Z3259,Z7197,Z3259,Z3259⟩⟩,⟨⟨Z941,Z4378,Z941,Z941⟩,⟨(R u4 Z1833 4),Z5411,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2634,Z6430,Z2634,Z2634⟩,⟨Z3493,Z7425,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3503,Z7431,(R u1 Z7 1)⟩,⟨(R u87 Z950 87),Z4390,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u68 Z1848 68),Z5423,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2660 u116 116),(R Z6454 u30 30),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u68 Z167 68),Z3735,(R Z7578 u30 30),(R u68 Z167 68)⟩,⟨(R u32 Z1196 32),Z4657,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2121 121),Z5726,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2844 117),(R Z6708 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3902 u86 86),(R Z7736 u30 30),(R u65 Z424 65)⟩,⟨Z1363,(R (R Z4965 u15 15) u79 79),Z1363,Z1363⟩,⟨(R u124 Z2274 124),Z5849,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7031,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4133 u86 86),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1566,(R Z5088 u86 86),Z1566,Z1566⟩,⟨Z2439,Z6206,Z2439,Z2439⟩,⟨(R u124 Z3295 124),(R Z7214 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3585,Z7456,(R u65 Z25 65)⟩,⟨(R u4 Z989 4),Z4540,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u102 Z1955 102),Z5487,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u53 Z2723 53),(R Z6526 u116 116),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3776,(R Z7643 u30 30),(R u65 Z202 65)⟩,⟨(R u57 Z1254 57),Z4690,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2157,(R Z5760 u106 106),Z2157,Z2157⟩,⟨(R u57 Z2914 57),(R Z6792 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z493,(R (R Z4062 u15 15) u79 79),(R (R (R Z7768 u30 30) u64 64) u116 116),Z493⟩,⟨Z1389,(R (R Z5007 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2325,Z5970,Z2325,Z2325⟩,⟨(R u124 Z3101 124),Z7077,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4173 u86 86),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u1 Z1663 1),(R (R Z5156 u86 86) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u40 Z2465 40),(R Z6286 u116 116),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3351,(R Z7250 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3632,(R Z7487 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4585 u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u40 Z1986 40),(R Z5545 u106 106),(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u117 Z2743 117),(R (R Z6561 u30 30) u116 116),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3823,Z7668,(R (R Z302 u15 15) u23 23)⟩,⟨(R Z1313 u30 30),(R (R (R Z4910 u15 15) u79 79) u86 86),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2216,(R Z5788 u106 106),Z2216,Z2216⟩,⟨(R u121 Z2935 121),Z6889,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4087 u15 15) u79 79),Z7843,(R u4 Z557 4)⟩,⟨(R u124 Z1430 124),(R (R Z5025 u15 15) u79 79),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2360,Z6054,Z2360,Z2360⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7118 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4291,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1744 102),(R Z5186 u86 86),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2502 u104 104),Z6332,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3390,Z7295,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3692,(R (R Z7529 u30 30) u116 116),(R u4 Z149 4)⟩,⟨(R u87 Z1165 87),Z4622,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u40 Z2038 40),Z5571,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u117 Z2781 117),Z6638,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),Z3873,(R (R Z7695 u30 30) u116 116),(R u40 (R u4 Z352 4) 40)⟩,⟨Z1337,(R (R Z4945 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2236,Z5821,Z2236,Z2236⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6968,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z599,(R (R Z4105 u15 15) u79 79),Z599,Z599⟩,⟨Z1485,(R (R Z5045 u15 15) u79 79),Z1485,Z1485⟩,⟨Z2406,(R Z6129 u30 30),Z2406,Z2406⟩,⟨(R Z3234 u64 64),Z7167,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z894,Z4344,Z894,Z894⟩,⟨Z1808,Z5390,Z1808,Z1808⟩,⟨Z2581,Z6374,Z2581,Z2581⟩,⟨Z3446,(R (R Z7397 u64 64) u116 116),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3530,Z7436,(R u1 Z12 1)⟩,⟨Z958,Z4414,Z958,Z958⟩,⟨(R u53 Z1885 53),Z5430,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2667,Z6466,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z171 68),Z3741,(R (R Z7595 u30 30) u116 116),(R u68 Z171 68)⟩,⟨(R u87 Z1215 87),Z4668,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u121 Z2128 121),Z5733,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6733,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3938,(R Z7743 u30 30),(R u65 Z431 65)⟩,⟨Z1368,(R (R Z4971 u15 15) u79 79),Z1368,Z1368⟩,⟨(R u124 Z2287 124),Z5856,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 Z3039 121),(R (R Z7036 u64 64) u116 116),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4149 u86 86) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u87 Z1594 87),(R Z5107 u86 86),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R Z2449 u79 79),Z6224,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨(R u124 Z3302 124),Z7227,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R Z7460 u64 64),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),Z4550,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u102 Z1968 102),Z5501,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u53 Z2728 53),(R Z6537 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3786,(R Z7648 u30 30),(R u65 Z214 65)⟩,⟨(R u121 Z1271 121),Z4702,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2161,(R Z5767 u106 106),Z2161,Z2161⟩,⟨(R u57 Z2920 57),Z6820,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z529,(R (R Z4066 u15 15) u79 79),Z7787,Z529⟩,⟨Z1393,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1393,Z1393⟩,⟨Z2334,Z5982,Z2334,Z2334⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7083,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4184 u86 86),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u65 Z1698 65),(R Z5167 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2477 u64 64),Z6306,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3357,(R (R Z7256 u30 30) u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3639,(R Z7502 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,Z4589,Z1088,Z1088⟩,⟨Z2018,Z5552,Z2018,Z2018⟩,⟨(R u117 Z2748 117),(R (R Z6567 u30 30) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u87 Z317 87),Z3829,(R Z7672 u64 64),(R u87 Z317 87)⟩,⟨Z1317,(R (R (R Z4914 u15 15) u79 79) u86 86),Z1317,Z1317⟩,⟨Z2221,Z5795,Z2221,Z2221⟩,⟨(R u121 Z2939 121),Z6905,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4092 u15 15) u79 79),(R Z7849 u116 116),(R u4 Z564 4)⟩,⟨Z1447,(R (R Z5030 u15 15) u79 79),Z1447,Z1447⟩,⟨(R u78 Z2378 78),Z6086,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3200,(R Z7128 u30 30),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z845 65),Z4298,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1776,Z5326,Z1776,Z1776⟩,⟨(R Z2506 u104 104),Z6340,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3417,(R Z7333 u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3712,(R Z7551 u64 64),(R u4 Z154 4)⟩,⟨(R u87 Z1172 87),Z4632,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u40 Z2050 40),Z5582,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z6650 u64 64),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3877,Z7702,(R u68 Z366 68)⟩,⟨Z1341,(R (R Z4950 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2240,Z5828,Z2240,Z2240⟩,⟨(R u121 Z2979 121),Z6975,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4113 u15 15) u79 79),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1497,(R (R Z5050 u15 15) u79 79),Z1497,Z1497⟩,⟨Z2413,Z6150,Z2413,Z2413⟩,⟨Z3244,(R Z7171 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R Z913 u86 86),Z4354,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1816,Z5396,Z1816,Z1816⟩,⟨(R Z2607 u116 116),(R Z6398 u64 64),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3472,Z7403,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R Z7442 u116 116),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),Z4518,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5469 u106 106),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2678,(R Z6489 u64 64),Z2678,Z2678⟩⟩,⟨⟨Z175,Z3754,(R Z7617 u64 64),Z175⟩,⟨(R u57 Z1239 57),Z4673,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,Z5742,Z2145,Z2145⟩,⟨Z2894,(R Z6746 u116 116),Z2894,Z2894⟩⟩,⟨⟨Z456,(R (R (R Z4050 u15 15) u79 79) u86 86),(R Z7751 u30 30),Z456⟩,⟨Z1374,(R (R Z4975 u15 15) u79 79),Z1374,Z1374⟩,⟨Z2304,Z5864,Z2304,Z2304⟩,⟨(R u124 Z3085 124),Z7050,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4158 u86 86),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1612 32),(R Z5140 u86 86),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2453 u79 79),Z6238,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3318,Z7234,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,Z7479,(R u65 Z33 65)⟩,⟨(R Z1018 u116 116),(R Z4556 u106 106),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5508,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u53 Z2735 53),(R Z6549 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z228,Z3794,Z7655,Z228⟩,⟨(R u121 Z1279 121),Z4718,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,(R Z5772 u106 106),Z2196,Z2196⟩,⟨(R u57 Z2927 57),(R Z6839 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z543,(R (R Z4078 u15 15) u79 79),(R Z7795 u64 64),Z543⟩,⟨(R u32 Z1399 32),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2344,Z6002,Z2344,Z2344⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7094 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z758,Z4254,Z758,Z758⟩,⟨Z1712,(R Z5174 u86 86),Z1712,Z1712⟩,⟨Z2486,(R Z6312 u30 30),Z2486,Z2486⟩,⟨Z3375,Z7275,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3645,(R Z7510 u116 116),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1101 u30 30),Z4596,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2023,Z5559,Z2023,Z2023⟩,⟨Z2753,Z6584,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z335 4),Z3837,Z7682,(R u4 Z335 4)⟩,⟨Z1325,(R (R (R Z4919 u15 15) u79 79) u86 86),Z1325,Z1325⟩,⟨Z2225,Z5801,Z2225,Z2225⟩,⟨(R u121 Z2944 121),(R Z6916 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4096 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1471 u30 30),(R (R Z5035 u15 15) u79 79),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u102 Z2388 102),(R Z6098 u64 64),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3206,(R (R Z7135 u30 30) u116 116),Z3206,Z3206⟩⟩,⟨⟨Z864,Z4326,Z864,Z864⟩,⟨Z1789,Z5336,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6348 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3424,(R Z7342 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3721,(R Z7563 u64 64),(R u4 Z158 4)⟩,⟨(R u87 Z1176 87),Z4644,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u40 (R Z2056 u38 38) 40),(R Z5709 u106 106),(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,⟨(R u53 Z2817 53),Z6680,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z387,Z3881,Z7723,Z387⟩,⟨Z1346,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1346,Z1346⟩,⟨Z2247,Z5837,Z2247,Z2247⟩,⟨(R u57 Z3011 57),(R Z6992 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4117 u15 15) u79 79),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1533,(R Z5074 u86 86),Z1533,Z1533⟩,⟨(R Z2425 u15 15),Z6174,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3256,Z7191,Z3256,Z3256⟩⟩,⟨⟨Z917,Z4366,Z917,Z917⟩,⟨(R u4 Z1827 4),Z5404,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2613,Z6416,Z2613,Z2613⟩,⟨Z3488,(R Z7422 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R Z7449 u30 30),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),Z4526,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1911 117),Z5479,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2691 u60 60),(R Z6493 u30 30),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u1 Z182 1),Z3759,Z7639,(R u1 Z182 1)⟩,⟨(R u57 Z1248 57),Z4678,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,(R Z5753 u106 106),Z2151,Z2151⟩,⟨(R (R Z2908 u104 104) u116 116),Z6780,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4058 u15 15) u79 79),(R (R Z7762 u30 30) u64 64),(R Z466 u14 14)⟩,⟨Z1381,(R (R Z5003 u15 15) u79 79),Z1381,Z1381⟩,⟨Z2320,(R Z5914 u30 30),Z2320,Z2320⟩,⟨(R u124 Z3094 124),(R Z7067 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4165 u86 86),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5151 u86 86) u106 106),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2458,Z6266,Z2458,Z2458⟩,⟨Z3331,Z7245,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3615,Z7483,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1033 53),(R Z4567 u106 106),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5541,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u117 Z2739 117),(R Z6556 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3800,(R Z7659 u64 64),(R (R Z254 u14 14) u38 38)⟩,⟨Z1291,Z4732,Z1291,Z1291⟩,⟨Z2210,(R Z5779 u106 106),Z2210,Z2210⟩,⟨(R u121 Z2931 121),(R Z6861 u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4082 u15 15) u79 79) u106 106),(R Z7829 u64 64),(R u4 Z548 4)⟩,⟨(R Z1418 u60 60),(R (R Z5021 u15 15) u79 79),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2348,(R Z6026 u64 64),Z2348,Z2348⟩,⟨Z3158,Z7109,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z797 78),(R Z4273 u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1735 u38 38),(R Z5179 u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2493,Z6320,Z2493,Z2493⟩,⟨Z3382,(R Z7289 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3684,Z7515,(R u4 Z144 4)⟩,⟨(R u87 Z1160 87),Z4614,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R Z2027 u104 104),Z5565,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u53 Z2758 53),Z6614,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3854,(R (R Z7687 u64 64) u116 116),(R u4 Z345 4)⟩,⟨Z1330,(R (R Z4941 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2232,Z5813,Z2232,Z2232⟩,⟨(R u57 Z2953 57),(R Z6936 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4101 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1475,(R (R Z5040 u15 15) u79 79),Z1475,Z1475⟩,⟨Z2401,Z6112,Z2401,Z2401⟩,⟨Z3211,Z7141,Z3211,Z3211⟩⟩,⟨⟨Z882,Z4334,Z882,Z882⟩,⟨Z1796,(R Z5377 u106 106),Z1796,Z1796⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6361 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3430,(R Z7390 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3727,Z7571,(R u68 Z163 68)⟩,⟨(R u87 Z1180 87),Z4651,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u57 Z2091 57),Z5717,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2834 117),(R Z6694 u116 116),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3885,(R Z7730 u116 116),(R u65 Z415 65)⟩,⟨Z1351,(R (R Z4960 u15 15) u79 79),Z1351,Z1351⟩,⟨(R Z2266 u60 60),Z5843,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z3015 57),Z7018,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z645,(R Z4125 u86 86),Z645,Z645⟩,⟨Z1553,(R Z5081 u86 86),Z1553,Z1553⟩,⟨Z2432,Z6186,Z2432,Z2432⟩,⟨Z3260,Z7199,Z3260,Z3260⟩⟩,⟨⟨(R Z942 u23 23),Z4380,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u4 Z1834 4),Z5413,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2635,Z6440,Z2635,Z2635⟩,⟨Z3495,Z7426,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,(R Z7432 u116 116),(R u1 Z8 1)⟩,⟨Z952,Z4394,Z952,Z952⟩,⟨(R u68 Z1853 68),Z5424,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2661 u116 116),(R Z6455 u30 30),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u68 Z168 68),Z3737,(R Z7586 u116 116),(R u68 Z168 68)⟩,⟨(R u32 Z1197 32),Z4659,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2123 121),Z5730,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R Z6710 u64 64) u116 116),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3910,(R Z7737 u30 30),(R u65 Z427 65)⟩,⟨Z1364,(R (R Z4968 u15 15) u79 79),Z1364,Z1364⟩,⟨(R u124 Z2276 124),Z5852,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 Z3036 121),(R Z7033 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4134 u86 86),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R Z1579 u15 15) u23 23),(R Z5095 u86 86),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨Z2441,Z6214,Z2441,Z2441⟩,⟨(R u124 Z3296 124),(R Z7217 u30 30),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3586,Z7457,(R u65 Z26 65)⟩,⟨(R u4 Z990 4),Z4546,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u102 Z1957 102),Z5489,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u53 Z2724 53),(R Z6530 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3778,(R Z7644 u30 30),(R u65 Z206 65)⟩,⟨(R u121 Z1265 121),Z4692,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2158,(R Z5761 u106 106),Z2158,Z2158⟩,⟨(R u57 Z2916 57),Z6806,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4063 u15 15) u79 79),Z7771,(R Z514 u15 15)⟩,⟨Z1390,(R (R Z5008 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2326,Z5972,Z2326,Z2326⟩,⟨(R u124 (R Z3102 u116 116) 124),Z7079,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4174 u86 86),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u65 Z1689 65),(R Z5161 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2467,Z6294,Z2467,Z2467⟩,⟨Z3352,(R Z7252 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3633,(R (R Z7488 u64 64) u116 116),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z4586 u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1995,(R Z5547 u106 106),Z1995,Z1995⟩,⟨(R u117 Z2744 117),(R (R Z6562 u30 30) u116 116),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3826,Z7669,(R Z303 u15 15)⟩,⟨(R Z1314 u30 30),(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2217,Z5789,Z2217,Z2217⟩,⟨(R u121 Z2936 121),Z6898,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4088 u15 15) u79 79),(R Z7844 u116 116),(R u4 Z560 4)⟩,⟨(R u124 Z1435 124),(R (R Z5027 u15 15) u79 79),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2370 u14 14) u38 38),(R Z6061 u30 30),(R (R Z2370 u14 14) u38 38),(R (R Z2370 u14 14) u38 38)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7119,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z833,Z4292,Z833,Z833⟩,⟨(R u102 Z1750 102),(R Z5188 u86 86),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2503,Z6334,Z2503,Z2503⟩,⟨Z3412,(R Z7305 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3696,(R (R Z7530 u30 30) u64 64),(R u4 Z150 4)⟩,⟨(R u87 Z1166 87),Z4624,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R u40 Z2039 40),Z5573,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6642,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),Z3874,(R (R Z7696 u30 30) u64 64),(R u40 (R u4 Z353 4) 40)⟩,⟨Z1338,(R (R Z4946 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2237,Z5822,Z2237,Z2237⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6970 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z618,(R (R Z4106 u15 15) u79 79),Z618,Z618⟩,⟨Z1487,(R (R Z5046 u15 15) u79 79),Z1487,Z1487⟩,⟨Z2407,(R Z6130 u30 30),Z2407,Z2407⟩,⟨(R Z3235 u64 64),(R Z7168 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z899,Z4346,Z899,Z899⟩,⟨Z1813,Z5392,Z1813,Z1813⟩,⟨Z2582,Z6382,Z2582,Z2582⟩,⟨Z3469,Z7399,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3531,Z7439,(R u1 Z13 1)⟩,⟨(R u87 Z961 87),Z4417,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u53 Z1888 53),Z5459,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2670,Z6474,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z172 68),Z3743,(R (R Z7596 u30 30) u64 64),(R u68 Z172 68)⟩,⟨(R u87 Z1218 87),Z4669,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R Z2131 u106 106),Z5734,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2859,Z6734,Z2859,Z2859⟩⟩,⟨⟨Z436,Z3942,(R Z7744 u30 30),Z436⟩,⟨Z1369,(R (R Z4972 u15 15) u79 79),Z1369,Z1369⟩,⟨(R Z2290 u106 106),Z5858,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3040 121),Z7038,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4152 u86 86) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u87 Z1597 87),(R Z5108 u86 86),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R Z2450 u79 79),(R Z6226 u116 116),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u124 Z3307 124),(R Z7228 u30 30),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R Z7466 u116 116),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),Z4551,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u102 Z1969 102),Z5502,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2729 53),(R Z6538 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3787,(R Z7649 u30 30),(R u65 Z218 65)⟩,⟨(R u121 Z1274 121),Z4704,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2162,(R Z5768 u106 106),Z2162,Z2162⟩,⟨(R u57 Z2921 57),Z6821,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z535,(R (R Z4067 u15 15) u79 79),Z7791,Z535⟩,⟨Z1394,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1394,Z1394⟩,⟨Z2336,Z5986,Z2336,Z2336⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7084,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4186 u86 86),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u65 Z1700 65),(R Z5170 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2481,Z6308,Z2481,Z2481⟩,⟨Z3359,Z7262,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3641,Z7504,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1097 u30 30),Z4590,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2020,Z5555,Z2020,Z2020⟩,⟨(R u117 Z2749 117),(R (R Z6568 u30 30) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u87 Z323 87),Z3830,Z7678,(R u87 Z323 87)⟩,⟨Z1319,(R (R (R Z4915 u15 15) u79 79) u86 86),Z1319,Z1319⟩,⟨Z2222,Z5797,Z2222,Z2222⟩,⟨(R u121 Z2940 121),(R Z6907 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4093 u15 15) u79 79),(R Z7850 u64 64),(R u4 Z566 4)⟩,⟨Z1464,(R (R Z5031 u15 15) u79 79),Z1464,Z1464⟩,⟨(R u102 Z2382 102),Z6090,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3203,(R Z7129 u30 30),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z851 65),Z4306,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,(R Z5330 u106 106),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6342 u116 116),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3418,Z7334,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3713,Z7557,(R u4 Z155 4)⟩,⟨(R u87 Z1173 87),Z4634,(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨(R u40 (R Z2052 u38 38) 40),Z5583,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨(R u53 Z2807 53),Z6673,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3878,(R Z7703 u116 116),(R u68 Z371 68)⟩,⟨Z1342,(R (R Z4951 u15 15) u79 79),Z1342,Z1342⟩,⟨Z2241,Z5830,Z2241,Z2241⟩,⟨(R u121 Z2981 121),Z6979,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4114 u15 15) u79 79),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1498,(R (R Z5052 u15 15) u79 79),Z1498,Z1498⟩,⟨Z2415,Z6160,Z2415,Z2415⟩,⟨Z3245,(R (R Z7172 u64 64) u116 116),Z3245,Z3245⟩⟩,⟨⟨Z914,Z4355,Z914,Z914⟩,⟨Z1818,Z5399,Z1818,Z1818⟩,⟨(R Z2608 u116 116),Z6402,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3475,Z7408,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3566,(R Z7443 u64 64),(R u1 Z17 1)⟩,⟨(R u4 Z976 4),Z4520,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5471 u106 106),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2679,(R Z6490 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z176 1),Z3756,(R Z7629 u64 64),(R u1 Z176 1)⟩,⟨(R u57 Z1242 57),Z4674,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2147,Z5745,Z2147,Z2147⟩,⟨Z2900,Z6749,Z2900,Z2900⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4051 u15 15) u79 79) u86 86),(R (R Z7753 u30 30) u64 64),(R Z461 u14 14)⟩,⟨Z1375,(R (R Z4977 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2316,Z5865,Z2316,Z2316⟩,⟨(R u124 Z3088 124),(R Z7052 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4160 u86 86),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1614 32),(R Z5147 u86 86),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2454,Z6246,Z2454,Z2454⟩,⟨Z3319,Z7235,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3610,Z7480,(R u65 Z34 65)⟩,⟨Z1023,(R Z4560 u106 106),Z1023,Z1023⟩,⟨(R (R u102 Z1973 102) u104 104),Z5535,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u53 Z2736 53),(R Z6550 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3795,Z7656,(R Z249 u14 14)⟩,⟨(R u121 Z1280 121),Z4719,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,(R Z5773 u106 106),Z2198,Z2198⟩,⟨(R u57 Z2928 57),(R (R Z6847 u30 30) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4079 u15 15) u79 79),(R Z7801 u116 116),(R Z544 u79 79)⟩,⟨(R u32 Z1400 32),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2345,Z6010,Z2345,Z2345⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7106 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u32 Z777 32),Z4256,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1720,(R Z5176 u86 86),Z1720,Z1720⟩,⟨Z2487,Z6314,Z2487,Z2487⟩,⟨Z3376,(R Z7277 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3647,(R Z7511 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1102 u30 30),Z4598,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2024 u104 104),Z5560,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u53 Z2754 53),(R Z6594 u116 116),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3839,(R Z7684 u64 64),(R u4 Z339 4)⟩,⟨Z1326,(R (R (R Z4920 u15 15) u79 79) u86 86),Z1326,Z1326⟩,⟨Z2226,Z5806,Z2226,Z2226⟩,⟨(R u121 Z2945 121),Z6920,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4098 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1472 u30 30),(R (R Z5036 u15 15) u79 79),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u102 (R u78 Z2389 78) 102),(R Z6100 u64 64),(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨Z3207,(R (R Z7136 u30 30) u64 64),Z3207,Z3207⟩⟩,⟨⟨Z869,Z4328,Z869,Z869⟩,⟨Z1790,Z5339,Z1790,Z1790⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6350,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3425,(R Z7353 u30 30),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3722,(R Z7565 u64 64),(R u68 Z160 68)⟩,⟨(R u87 Z1177 87),Z4645,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2083,(R Z5713 u106 106),Z2083,Z2083⟩,⟨(R u53 Z2818 53),(R Z6682 u116 116),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3882,Z7727,(R u1 Z389 1)⟩,⟨Z1347,(R (R Z4957 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2249,Z5839,Z2249,Z2249⟩,⟨(R u57 Z3012 57),(R (R Z7000 u30 30) u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4118 u15 15) u79 79),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u78 Z1536 78),(R Z5077 u86 86),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2428,Z6176,Z2428,Z2428⟩,⟨Z3257,Z7194,Z3257,Z3257⟩⟩,⟨⟨(R Z938 u23 23),Z4367,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u4 Z1828 4),Z5406,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2622,Z6418,Z2622,Z2622⟩,⟨Z3489,Z7423,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R Z7450 u30 30),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),Z4528,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1913 117),Z5480,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2692 u60 60),(R Z6494 u30 30),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u1 Z186 1),Z3762,Z7640,(R u1 Z186 1)⟩,⟨(R u57 Z1250 57),Z4685,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2152,(R Z5754 u106 106),Z2152,Z2152⟩,⟨(R Z2909 u104 104),Z6781,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4059 u15 15) u79 79),(R Z7763 u30 30),(R u78 Z472 78)⟩,⟨Z1384,(R (R Z5004 u15 15) u79 79),Z1384,Z1384⟩,⟨Z2321,(R Z5915 u30 30),Z2321,Z2321⟩,⟨(R u124 Z3097 124),Z7070,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4166 u86 86),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5152 u86 86) u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u40 Z2459 40),Z6274,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3337,(R Z7246 u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3617,(R Z7484 u116 116),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4573 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1977,(R Z5542 u106 106),Z1977,Z1977⟩,⟨(R u117 Z2740 117),(R Z6557 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3801,Z7664,(R u102 (R u78 Z263 78) 102)⟩,⟨Z1302,(R (R (R Z4905 u15 15) u79 79) u86 86),Z1302,Z1302⟩,⟨Z2212,(R Z5781 u106 106),Z2212,Z2212⟩,⟨(R u121 Z2932 121),(R Z6880 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4083 u15 15) u79 79) u106 106),(R Z7830 u116 116),(R u4 Z551 4)⟩,⟨Z1423,(R (R Z5022 u15 15) u79 79),Z1423,Z1423⟩,⟨Z2349,Z6030,Z2349,Z2349⟩,⟨Z3175,Z7114,Z3175,Z3175⟩⟩,⟨⟨(R u78 Z799 78),Z4277,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1736,(R Z5181 u86 86),Z1736,Z1736⟩,⟨Z2496,Z6322,Z2496,Z2496⟩,⟨Z3384,(R Z7290 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3689,Z7518,(R u4 Z145 4)⟩,⟨(R u87 Z1161 87),Z4617,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z2028 u104 104),Z5566,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u53 Z2760 53),(R Z6622 u116 116),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3861,(R Z7688 u30 30),(R u4 Z346 4)⟩,⟨Z1331,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1331,Z1331⟩,⟨Z2233,Z5817,Z2233,Z2233⟩,⟨(R u57 Z2954 57),(R Z6945 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4102 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1476,(R (R Z5041 u15 15) u79 79),Z1476,Z1476⟩,⟨Z2402,Z6114,Z2402,Z2402⟩,⟨Z3230,(R Z7144 u64 64),Z3230,Z3230⟩⟩,⟨⟨Z885,Z4338,Z885,Z885⟩,⟨Z1802,(R Z5378 u106 106),Z1802,Z1802⟩,⟨Z2560,(R Z6362 u30 30),Z2560,Z2560⟩,⟨Z3441,(R Z7393 u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3729,Z7574,(R u68 Z164 68)⟩,⟨(R u87 Z1181 87),Z4652,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u57 Z2093 57),Z5718,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2835 117),(R Z6700 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3886,(R Z7731 u64 64),(R u65 Z418 65)⟩,⟨Z1353,(R (R Z4961 u15 15) u79 79),Z1353,Z1353⟩,⟨(R Z2267 u60 60),Z5845,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7021 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4126 u86 86),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1554 32),(R Z5084 u86 86),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2433,Z6190,Z2433,Z2433⟩,⟨Z3263,(R Z7200 u116 116),Z3263,Z3263⟩⟩,⟨⟨Z945,(R Z4381 u106 106),Z945,Z945⟩,⟨(R u40 (R u4 Z1836 4) 40),Z5414,(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨Z2639,(R Z6442 u116 116),Z2639,Z2639⟩,⟨Z3498,Z7427,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R Z7433 u64 64),(R u1 Z9 1)⟩,⟨(R u87 Z954 87),Z4398,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u68 Z1859 68),Z5427,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2663 u116 116),(R Z6456 u30 30),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u68 Z169 68),Z3738,(R Z7587 u64 64),(R u68 Z169 68)⟩,⟨(R u32 Z1200 32),Z4660,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2125 121),Z5731,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2846 117),Z6716,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3914,(R (R Z7739 u30 30) u116 116),(R u65 Z428 65)⟩,⟨Z1366,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1366,Z1366⟩,⟨(R u124 Z2278 124),Z5853,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 Z3037 121),(R Z7034 u116 116),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4146 u86 86),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u87 Z1590 87),(R Z5101 u86 86),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2444,Z6218,Z2444,Z2444⟩,⟨Z3298,Z7220,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3587,Z7458,(R u65 Z27 65)⟩,⟨(R u68 Z999 68),Z4548,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u102 Z1959 102),Z5493,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u53 Z2725 53),(R Z6533 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3780,(R Z7645 u30 30),(R u65 Z207 65)⟩,⟨(R u121 Z1268 121),Z4694,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2159,(R Z5763 u106 106),Z2159,Z2159⟩,⟨(R u57 Z2917 57),Z6818,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4064 u15 15) u79 79),Z7772,(R Z515 u15 15)⟩,⟨Z1391,(R (R Z5010 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2328,Z5974,Z2328,Z2328⟩,⟨(R u124 (R Z3103 u116 116) 124),(R Z7080 u116 116),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4175 u86 86),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1692 65),(R Z5164 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u40 Z2469 40),Z6298,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3353,(R Z7253 u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3635,Z7490,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4587 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2003,(R Z5549 u106 106),Z2003,Z2003⟩,⟨(R u117 Z2745 117),(R (R Z6565 u30 30) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3827,Z7670,(R (R Z306 u15 15) u23 23)⟩,⟨Z1315,(R (R (R Z4912 u15 15) u79 79) u86 86),Z1315,Z1315⟩,⟨Z2219,Z5792,Z2219,Z2219⟩,⟨(R u121 Z2937 121),(R Z6900 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4089 u15 15) u79 79),(R Z7845 u64 64),(R u4 Z561 4)⟩,⟨(R u124 Z1436 124),(R (R Z5028 u15 15) u79 79),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2372 u14 14) u38 38),Z6074,(R (R Z2372 u14 14) u38 38),(R (R Z2372 u14 14) u38 38)⟩,⟨(R Z3183 u30 30),Z7123,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u65 Z840 65),Z4294,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1762 u106 106),(R Z5189 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2504 u104 104),Z6336,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3413,(R Z7306 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3707,(R Z7538 u64 64),(R u4 Z152 4)⟩,⟨(R u87 Z1167 87),Z4626,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u40 Z2040 40),Z5576,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u117 Z2784 117),Z6644,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3875,Z7700,(R u68 Z361 68)⟩,⟨Z1339,(R (R Z4947 u15 15) u79 79),Z1339,Z1339⟩,⟨Z2238,Z5823,Z2238,Z2238⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6971,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z619,(R (R Z4107 u15 15) u79 79),Z619,Z619⟩,⟨Z1495,(R (R Z5047 u15 15) u79 79),Z1495,Z1495⟩,⟨Z2409,Z6136,Z2409,Z2409⟩,⟨Z3237,(R Z7169 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z905,Z4350,Z905,Z905⟩,⟨Z1814,Z5393,Z1814,Z1814⟩,⟨Z2583,Z6386,Z2583,Z2583⟩,⟨Z3470,(R Z7401 u30 30),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3533,Z7440,(R u1 Z14 1)⟩,⟨Z967,Z4419,Z967,Z967⟩,⟨(R u53 Z1891 53),Z5462,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2672,Z6478,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z173 68),Z3749,(R Z7604 u64 64),(R u68 Z173 68)⟩,⟨(R (R Z1234 u86 86) u96 96),Z4671,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2138,Z5736,Z2138,Z2138⟩,⟨(R u40 Z2878 40),Z6736,(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨Z440,Z3970,(R (R Z7747 u30 30) u64 64),Z440⟩,⟨Z1370,(R (R Z4973 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2295,Z5859,Z2295,Z2295⟩,⟨(R u121 Z3041 121),Z7042,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4154 u86 86),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5114 u86 86),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R Z2451 u79 79),Z6234,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨(R Z3314 u96 96),Z7229,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,(R Z7472 u116 116),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),Z4552,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u102 Z1970 102),Z5504,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u53 Z2731 53),(R Z6541 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3789,(R (R Z7650 u30 30) u116 116),(R u65 Z219 65)⟩,⟨(R u121 Z1276 121),Z4714,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R Z5769 u106 106),Z2189,Z2189⟩,⟨(R u57 Z2922 57),(R Z6828 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4068 u15 15) u79 79),(R Z7792 u116 116),(R Z540 u79 79)⟩,⟨(R u32 Z1395 32),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2339,(R Z5989 u30 30),Z2339,Z2339⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7087,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4187 u86 86),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u65 Z1703 65),(R Z5171 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2483,(R Z6309 u30 30),Z2483,Z2483⟩,⟨Z3372,(R Z7264 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3642,Z7507,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1098 u30 30),Z4592,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2021,Z5557,Z2021,Z2021⟩,⟨(R u117 Z2751 117),Z6570,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3833,Z7679,(R Z329 u79 79)⟩,⟨Z1320,(R (R (R Z4916 u15 15) u79 79) u86 86),Z1320,Z1320⟩,⟨Z2223,Z5798,Z2223,Z2223⟩,⟨(R u121 Z2942 121),Z6910,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4094 u15 15) u79 79),(R (R Z7851 u64 64) u116 116),(R u68 Z574 68)⟩,⟨(R Z1469 u30 30),(R (R Z5032 u15 15) u79 79),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u102 (R u78 Z2383 78) 102),Z6092,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨Z3204,(R Z7132 u30 30),Z3204,Z3204⟩⟩,⟨⟨(R u65 Z854 65),Z4310,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,Z5333,Z1787,Z1787⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6344 u116 116),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3420,Z7339,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3718,(R Z7560 u64 64),(R u4 Z156 4)⟩,⟨(R u87 Z1174 87),Z4636,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u40 (R Z2053 u38 38) 40),Z5586,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R u53 Z2808 53),Z6674,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3879,(R Z7704 u64 64),(R u68 Z372 68)⟩,⟨Z1343,(R (R Z4952 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2242,Z5831,Z2242,Z2242⟩,⟨Z2999,(R Z6981 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4115 u15 15) u79 79),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1499,(R (R Z5053 u15 15) u79 79),Z1499,Z1499⟩,⟨Z2418,(R Z6162 u116 116),Z2418,Z2418⟩,⟨Z3246,(R Z7187 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z915 u86 86),Z4356,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1822 4),Z5401,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2610 u116 116),(R Z6409 u30 30),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3477,Z7411,Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3568,(R Z7444 u30 30),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),Z4521,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z5472 u106 106),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2689,(R Z6491 u64 64),Z2689,Z2689⟩⟩,⟨⟨(R u1 Z180 1),Z3757,(R Z7633 u30 30),(R u1 Z180 1)⟩,⟨(R u57 Z1244 57),Z4675,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2149,Z5748,Z2149,Z2149⟩,⟨(R (R Z2906 u104 104) u116 116),Z6752,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4052 u15 15) u79 79) u86 86),(R Z7759 u30 30),(R Z462 u14 14)⟩,⟨Z1377,(R (R Z4978 u15 15) u79 79),Z1377,Z1377⟩,⟨Z2318,Z5868,Z2318,Z2318⟩,⟨(R u124 Z3090 124),Z7056,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4162 u86 86),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1623 32),(R (R Z5149 u86 86) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2455,(R Z6253 u30 30),Z2455,Z2455⟩,⟨Z3321,(R Z7237 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R Z7481 u116 116),Z35⟩,⟨(R u53 Z1030 53),(R Z4564 u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5538,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u117 Z2737 117),(R Z6553 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3797,Z7657,(R (R Z250 u14 14) u38 38)⟩,⟨Z1282,Z4720,Z1282,Z1282⟩,⟨Z2207,(R Z5775 u106 106),Z2207,Z2207⟩,⟨(R u57 Z2929 57),Z6852,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4080 u15 15) u79 79),Z7824,(R Z545 u79 79)⟩,⟨(R u32 Z1405 32),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2346,Z6020,Z2346,Z2346⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7107,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u32 Z778 32),Z4270,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1726,(R Z5177 u86 86),Z1726,Z1726⟩,⟨Z2490,Z6316,Z2490,Z2490⟩,⟨Z3378,(R Z7286 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3649,(R Z7512 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1157 87),Z4604,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R Z2025 u104 104),Z5562,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u53 Z2755 53),(R Z6596 u116 116),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3840,(R Z7685 u116 116),(R u4 Z340 4)⟩,⟨Z1328,(R (R Z4937 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2228,Z5809,Z2228,Z2228⟩,⟨(R u57 Z2951 57),(R Z6931 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4099 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1473,(R (R Z5037 u15 15) u79 79),Z1473,Z1473⟩,⟨(R u78 Z2390 78),Z6106,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3208,Z7137,Z3208,Z3208⟩⟩,⟨⟨Z875,(R Z4329 u106 106),Z875,Z875⟩,⟨Z1792,Z5365,Z1792,Z1792⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6354,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3427,(R (R Z7361 u30 30) u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3725,Z7567,(R u68 Z161 68)⟩,⟨(R u87 Z1178 87),Z4647,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u57 Z2086 57),(R Z5715 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2820 53),(R Z6686 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3883,(R Z7728 u116 116),(R u1 Z392 1)⟩,⟨Z1348,(R (R Z4958 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2253,Z5841,Z2253,Z2253⟩,⟨(R u57 Z3013 57),Z7005,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4119 u15 15) u79 79),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1545 78),(R (R Z5078 u86 86) u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2429,Z6178,Z2429,Z2429⟩,⟨Z3258,Z7195,Z3258,Z3258⟩⟩,⟨⟨(R Z940 u23 23),Z4368,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u40 (R u4 Z1831 4) 40),Z5407,(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨Z2623,Z6422,Z2623,Z2623⟩,⟨Z3491,(R Z7424 u30 30),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3581,(R (R Z7451 u30 30) u116 116),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),Z4530,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1914 117),Z5481,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2721 53),Z6502,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3763,(R Z7641 u116 116),(R u1 Z192 1)⟩,⟨(R u57 Z1251 57),Z4686,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2154,(R Z5757 u106 106),Z2154,Z2154⟩,⟨(R (R Z2910 u104 104) u116 116),Z6782,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4060 u15 15) u79 79),(R (R Z7765 u30 30) u64 64),(R u78 Z478 78)⟩,⟨Z1387,(R (R Z5005 u15 15) u79 79),Z1387,Z1387⟩,⟨Z2322,Z5954,Z2322,Z2322⟩,⟨(R u124 (R Z3099 u116 116) 124),Z7071,(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4170 u86 86),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5153 u86 86) u106 106),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2461,Z6282,Z2461,Z2461⟩,⟨Z3339,(R Z7247 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3619,(R Z7485 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4576 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u40 Z1982 40),(R Z5543 u106 106),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u117 Z2741 117),(R Z6558 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3803,(R Z7665 u116 116),(R u102 (R u78 Z269 78) 102)⟩,⟨(R Z1310 u30 30),(R (R (R Z4906 u15 15) u79 79) u86 86),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2213,(R Z5782 u106 106),Z2213,Z2213⟩,⟨(R u121 Z2933 121),(R Z6882 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4084 u15 15) u79 79) u106 106),(R Z7831 u64 64),(R u4 Z554 4)⟩,⟨(R u124 Z1424 124),(R (R Z5023 u15 15) u79 79),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2351,Z6042,Z2351,Z2351⟩,⟨(R Z3179 u64 64),Z7115,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4281,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1737 u38 38),(R Z5182 u86 86),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2499,Z6324,Z2499,Z2499⟩,⟨Z3385,(R Z7291 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3690,(R Z7520 u116 116),(R u4 Z146 4)⟩,⟨(R u87 Z1163 87),Z4618,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2029,Z5568,Z2029,Z2029⟩,⟨(R u53 Z2762 53),(R Z6626 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),Z3866,(R Z7692 u30 30),(R u40 (R u4 Z347 4) 40)⟩,⟨Z1335,(R (R Z4943 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2234,Z5818,Z2234,Z2234⟩,⟨(R u57 Z2955 57),(R Z6958 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4103 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1478,(R (R Z5042 u15 15) u79 79),Z1478,Z1478⟩,⟨Z2403,Z6118,Z2403,Z2403⟩,⟨(R Z3232 u64 64),Z7155,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z888,Z4340,Z888,Z888⟩,⟨Z1803,(R Z5381 u106 106),Z1803,Z1803⟩,⟨Z2576,Z6366,Z2576,Z2576⟩,⟨Z3443,(R Z7394 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3732,(R Z7576 u116 116),(R u68 Z165 68)⟩,⟨Z1182,Z4655,Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z5724,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z6702 u116 116),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3898 u15 15) u79 79),(R Z7733 u30 30),(R u65 Z421 65)⟩,⟨Z1355,(R (R Z4962 u15 15) u79 79),Z1355,Z1355⟩,⟨(R Z2268 u60 60),Z5846,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7028,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4130 u86 86),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1557 32),(R Z5086 u86 86),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2435,(R Z6193 u30 30),Z2435,Z2435⟩,⟨(R u124 Z3291 124),(R Z7201 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z947,Z4385,Z947,Z947⟩,⟨(R u40 (R u4 Z1837 4) 40),Z5420,(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨Z2658,Z6450,Z2658,Z2658⟩,⟨Z3500,Z7429,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37980 ok37980)
