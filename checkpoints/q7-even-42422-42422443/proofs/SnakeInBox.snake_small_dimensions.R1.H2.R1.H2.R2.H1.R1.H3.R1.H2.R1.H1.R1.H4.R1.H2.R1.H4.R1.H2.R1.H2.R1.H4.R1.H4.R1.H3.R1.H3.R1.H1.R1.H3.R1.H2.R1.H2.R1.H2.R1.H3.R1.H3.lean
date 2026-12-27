import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s35945 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375405) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 1144052852743716988) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 1026938369496236116) (lf 13490512069) (lf 13490512069)) (node (lf 108203214755541699262988326) (lf 103364025614356) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 13624369291) (lf 3391845) (lf 13624369291) (lf 13624369291)) (node (lf 3959840787) (lf 9298194935630231552044) (lf 3959840787) (lf 3959840787)) (node (lf 936862535504150670) (lf 9371981942711529554020) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584194637) (lf 8117450182627737239578) (lf 7584194637) (lf 7584194637))) (node (node (lf 14429642899) (lf 1144008871808172037) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 9150503897146556252218) (lf 12416622745) (lf 12416622745)) (node (lf 52232775721031) (lf 1022424880169648188) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007267) (lf 103365233573926) (lf 2007267) (lf 2007267))) (node (node (lf 2886000675) (lf 117656670355540) (lf 2886000675) (lf 2886000675)) (node (lf 2089151) (lf 8265105227498765598796) (lf 2089151) (lf 2089151)) (node (lf 8389369933) (lf 8117243010447808053262) (lf 8389369933) (lf 8389369933)) (node (lf 1024123) (lf 8117540278809540624454) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597587) (lf 3473723) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 9297996777246626889772) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 1080990361923141716) (lf 13758980291) (lf 13758980291)) (node (lf 66527500754985) (lf 6936669408524805292054) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13892722831) (lf 3506545) (lf 13892722831) (lf 13892722831)) (node (lf 33538661720085) (lf 8265060178308352278580) (lf 33538661720085) (lf 33538661720085)) (node (lf 101553310987325458780586000) (lf 9372081032898448162936) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980484269) (lf 990888685782925360) (lf 16980484269) (lf 16980484269))) (node (node (lf 12416458905) (lf 1116991672695062580) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559963) (lf 1116994970223018042) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076770979996205891734) (lf 720654015100207116) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566549) (lf 846777891324133432) (lf 8389566549) (lf 8389566549))) (node (node (lf 6641602578041397330052) (lf 1008923973201428566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 9298185946023162839116) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 101164599672846) (lf 1843297) (lf 1843297)) (lf 1139544861982818492))) (node (node (node (lf 1237127) (lf 3195211) (lf 1237127) (lf 1237127)) (node (lf 11879637135) (lf 8855364991469339918380) (lf 11879637135) (lf 11879637135)) (node (lf 100344827939109294114947084) (lf 8855464093750886432854) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803273) (lf 103364159832086) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14026940557) (lf 3375485) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 1116991671688134708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132506252353737) (lf 15234924564) (lf 132506252353737) (lf 132506252353737)) (node (lf 1958119) (lf 104464342827070) (lf 1958119) (lf 1958119))) (node (node (lf 4093812749) (lf 1144016568860000314) (lf 4093812749) (lf 4093812749)) (node (lf 4094124085) (lf 8486529196882861523002) (lf 4094124085) (lf 4094124085)) (node (lf 103972048137830297449857048) (lf 855771899526365196) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8523800679) (lf 8117450201319434911804) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288670247) (lf 1144037459580928096) (lf 3288670247) (lf 3288670247)) (node (lf 1026930679425286276) (lf 1080977167783460942) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709823844512) (lf 82473304375316) (lf 123709823844512) (lf 123709823844512)) (lf 3547567))) (node (node (node (lf 1253521) (lf 3424599) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 9150548925446248644652) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132620) (lf 9150612004428334268512) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 614443) (lf 855771900465889306) (lf 614443) (lf 614443))) (node (node (lf 7748434236364146507923) (lf 918828890909671468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819161239) (lf 8855473082258443518004) (lf 12819161239) (lf 12819161239)) (node (lf 48933972369477) (lf 124808529707088) (lf 48933972369477) (lf 48933972369477)) (node (lf 1085498367919587536) (lf 14496825432) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6375858199) (lf 1144026464598868044) (lf 6375858199) (lf 6375858199)) (node (lf 139100906021045) (lf 7896134317226884448332) (lf 139100906021045) (lf 139100906021045)) (node (lf 14832722075) (lf 855760901323079692) (lf 14832722075) (lf 14832722075)) (node (lf 13872496543863466164280) (lf 107764890763326) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15637815465) (lf 1117019159478976519) (lf 15637815465) (lf 15637815465)) (node (lf 7896134315035445444742) (lf 9371954909019137376334) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076771388835266596) (lf 6936714443421567451156) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227927)))) (node (node (node (node (lf 548875) (lf 3244337) (lf 548875) (lf 548875)) (node (lf 26941055082509) (lf 810742496564248620) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399365) (lf 1144031961552699476) (lf 14027399365) (lf 14027399365)) (node (lf 128108608413863) (lf 855765299369590804) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5167751181) (lf 3359079) (lf 5167751181) (lf 5167751181)) (node (lf 12148170899) (lf 9298276000423524368428) (lf 12148170899) (lf 12148170899)) (node (lf 1071970524325265550) (lf 9298276031209849946212) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7315693613) (lf 8117504225823265783834) (lf 7315693613) (lf 7315693613))) (node (node (lf 3825410071) (lf 837768495663366196) (lf 3825410071) (lf 3825410071)) (node (lf 136901614280873) (lf 8265069188806141919290) (lf 136901614280873) (lf 136901614280873)) (node (lf 103367511432038939215151174) (lf 15235268670) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023635) (lf 11140841510) (lf 2023635) (lf 2023635))) (node (node (lf 8338730055520019054755) (lf 125353251864660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4094107697) (lf 9150548943038434689100) (lf 4094107697) (lf 4094107697)) (node (lf 139103322218701) (lf 8117261024846317568014) (lf 139103322218701) (lf 139103322218701)) (node (lf 14020088513050675347548) (lf 13288325190) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 172037) (lf 3375425) (lf 172037) (lf 172037)) (node (lf 103915460010125) (lf 7896125292435443646508) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695947) (lf 1117024657037197396) (lf 1695947) (lf 1695947)) (node (lf 66527500738633) (lf 84672461881366) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1140973581) (lf 3424627) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447603) (lf 9298077846437966217268) (lf 103916265447603) (lf 103916265447603)) (node (lf 101553901350691461164236816) (lf 1022431474018287628) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211047) (lf 12349341752) (lf 7584211047) (lf 7584211047))) (node (node (lf 1269787) (lf 918836587491065914) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 8412679170193105797178) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287348821) (lf 7010429357724455305228) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852433461) (lf 8117450199120411656248) (lf 7852433461) (lf 7852433461))) (node (node (lf 1368103) (lf 1080981567373705302) (lf 1368103) (lf 1368103)) (node (lf 55530505150531) (lf 9298194953222417596492) (lf 55530505150531) (lf 55530505150531)) (node (lf 12986944728738600517712) (lf 104463134605326) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544902398014))) (node (node (node (lf 598033) (lf 3490125) (lf 598033) (lf 598033)) (node (lf 16040468623) (lf 963864884029325356) (lf 16040468623) (lf 16040468623)) (node (lf 112713566560397) (lf 8855473100950141190230) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855486620552901755048) (lf 8117450180428713984022) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7674638256168252850316) (lf 3473789) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857885867424645268) (lf 8855401024664405458996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8855378520966094717072) (lf 15234940950) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1974385) (lf 107762877710404) (lf 1974385) (lf 1974385))) (node (node (lf 1279072875734843412) (lf 963882479369502796) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 8389107771) (lf 9371972912422530613306) (lf 8389107771) (lf 8389107771)) (node (lf 136903762043081) (lf 87970326233100) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130791) (lf 891816086621175868) (lf 16712130791) (lf 16712130791))) (node (node (lf 7046766629) (lf 1117018060839911524) (lf 7046766629) (lf 7046766629)) (node (lf 56630151012419) (lf 8265105228598277226574) (lf 56630151012419) (lf 56630151012419)) (node (lf 1859683) (lf 738678309751390228) (lf 1859683) (lf 1859683)) (lf 3227913))) (node (node (node (lf 1646745) (lf 3227993) (lf 1646745) (lf 1646745)) (node (lf 11216124826914660876304) (lf 8486511174787770613804) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232238784583) (lf 9150621011627589025888) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941707) (lf 972865490777735194) (lf 1941707) (lf 1941707))) (node (node (lf 5704687637) (lf 94566926155820) (lf 5704687637) (lf 5704687637)) (node (lf 855785096216887446) (lf 9298239976024551850036) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 51133264076869) (lf 127558583844968) (lf 51133264076869) (lf 51133264076869)) (node (lf 1085498367650955440) (lf 15570567272) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1288081174635429902) (lf 1008919575154917454) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 1135011022429913260) (lf 8855365009061525962828) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 120960373571738) (lf 107761535320076) (lf 120960373571738) (lf 120960373571738)) (node (lf 136905775456441) (lf 8560280146579838173246) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3959791659) (lf 1144040758115811430) (lf 3959791659) (lf 3959791659)) (node (lf 8486466157489704943750) (lf 9371972923417646891086) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108474179749) (lf 91269397528596) (lf 128108474179749) (lf 128108474179749)) (lf 3490077)))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 1597573) (lf 1597573)) (node (lf 90673421238057828838834188) (lf 9297969755648862617644) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638077641) (lf 1117015860944044116) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 108861583835156) (lf 1908841) (lf 1908841))) (node (node (lf 918813498284261508) (lf 3359083) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824099) (lf 8264979113515059462196) (lf 12550824099) (lf 12550824099)) (node (lf 62127843434573) (lf 9298240003512342544486) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177957) (lf 990876586725834778) (lf 16175177957) (lf 16175177957))) (node (node (lf 5973155865) (lf 98961684070407) (lf 5973155865) (lf 5973155865)) (node (lf 34638576115739) (lf 9150512904345811009594) (lf 34638576115739) (lf 34638576115739)) (node (lf 119311441748119) (lf 124807858077766) (lf 119311441748119) (lf 119311441748119)) (node (lf 1728691) (lf 104465416306736) (lf 1728691) (lf 1728691))) (node (node (lf 55528894341157) (lf 136347495596039) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926021685296) (lf 8486511192379956658252) (lf 175926021685296) (lf 175926021685296)) (node (lf 69825498701903) (lf 846764700405825550) (lf 69825498701903) (lf 69825498701903)) (node (lf 114852565098911132447113276) (lf 120960775323736) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 8707709976289488486564) (lf 8855355984270085161004) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 1144050653250650196) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 990879889018814486) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5435957261) (lf 3408249) (lf 5435957261) (lf 5435957261)) (node (lf 134702859493557) (lf 8486430114392524308532) (lf 134702859493557) (lf 134702859493557)) (node (lf 132505178595529) (lf 124804099981326) (lf 132505178595529) (lf 132505178595529)) (node (lf 7449927759) (lf 972880884343177276) (lf 7449927759) (lf 7449927759))) (node (node (lf 12550627467) (lf 1026922978548154426) (lf 12550627467) (lf 12550627467)) (node (lf 846779546229620890) (lf 9298122885732774887482) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332287332425) (lf 82472767504396) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980549861) (lf 118759604551736) (lf 16980549861) (lf 16980549861))) (node (node (lf 1384615) (lf 1144031961552699399) (lf 1384615) (lf 1384615)) (node (lf 55531042086981) (lf 9372026965513663807564) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457315920) (lf 114358739402766) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 140204243271870))) (node (node (node (lf 1187975) (lf 3490127) (lf 1187975) (lf 1187975)) (node (lf 16040386703) (lf 1080958476085788716) (lf 16040386703) (lf 16040386703)) (node (lf 130306960662733) (lf 9150666042126304673878) (lf 130306960662733) (lf 130306960662733)) (node (lf 909421) (lf 8117540252421261557782) (lf 909421) (lf 909421))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 12819308711) (lf 8412724202890844700724) (lf 12819308711) (lf 12819308711)) (node (lf 1728595) (lf 1022435873004388378) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 108862389338182) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812127759) (lf 1035940073407561804) (lf 1812127759) (lf 1812127759)) (node (lf 499757) (lf 9371981919621785370682) (lf 499757) (lf 499757)) (node (lf 1117015867454570696) (lf 101164465455116) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17114783959) (lf 8117540273311982485564) (lf 17114783959) (lf 17114783959))) (node (node (lf 11342766245) (lf 1135032458745249799) (lf 11342766245) (lf 11342766245)) (node (lf 98531217785703672605851654) (lf 9150548944137946316878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892579) (lf 855771900063236116) (lf 1892579) (lf 1892579)) (lf 3195149))) (node (node (node (lf 1006739467) (lf 3318163) (lf 1006739467) (lf 1006739467)) (node (lf 16174686377) (lf 9371954890327439704108) (lf 16174686377) (lf 16174686377)) (node (lf 100949364644900102929465414) (lf 9298240000213807661152) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958059) (lf 96767358402586) (lf 1958059) (lf 1958059))) (node (node (lf 810731505810817156) (lf 963864884028997639) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107989974287171734) (lf 9372080995515052818484) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 102762974726248130400632900) (lf 1044959919126413348) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958515) (lf 103365099356196) (lf 958515) (lf 958515))) (node (node (lf 123156108083344) (lf 1117005966212005966) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150149804) (lf 963882476215369804) (lf 138551150149804) (lf 138551150149804)) (node (lf 68725987057749) (lf 990868890144440332) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905641107641) (lf 8560181070686570725444) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11611234467) (lf 1135039056553410672) (lf 11611234467) (lf 11611234467)) (node (lf 5973286983) (lf 9371981930616901648462) (lf 5973286983) (lf 5973286983)) (node (lf 9003074085041039229092) (lf 8117396136133673811988) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3490079)))) (node (node (node (node (lf 1204363) (lf 3309881) (lf 1204363) (lf 1204363)) (node (lf 103915460059301) (lf 8264979109117012951084) (lf 103915460059301) (lf 103915460059301)) (node (lf 5167996995) (lf 1080989262411497556) (lf 5167996995) (lf 5167996995)) (node (lf 57731273498665) (lf 8560280123490093989908) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1171471) (lf 3408241) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 9371783757939645825076) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843434513) (lf 9372081023002843512934) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980484325) (lf 828752502127525924) (lf 16980484325) (lf 16980484325))) (node (node (lf 14563877015) (lf 1035926879268028468) (lf 14563877015) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 1008908577555513402) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135804116066455) (lf 124809066037336) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131109) (lf 118759067680816) (lf 8121131109) (lf 8121131109))) (node (node (lf 125906229436579) (lf 139646433132549) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 9371954907919625748556) (lf 13356277955) (lf 13356277955)) (node (lf 6376054863) (lf 90169483231246) (lf 6376054863) (lf 6376054863)) (node (lf 139104597410012) (lf 14764720220) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 188423) (lf 3211591) (lf 188423) (lf 188423)) (node (lf 8707709976289488437388) (lf 927836086876094508) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132727140365) (lf 8855446079352376918102) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789388489) (lf 7010609507207108591638) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11879456911) (lf 3506553) (lf 11879456911) (lf 11879456911)) (node (lf 134702859460773) (lf 9371873829932193398836) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709085556937) (lf 1022431474555158548) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194319) (lf 12617777212) (lf 16175194319) (lf 16175194319))) (node (node (lf 6241345557) (lf 1035930177937129530) (lf 6241345557) (lf 6241345557)) (node (lf 4094124077) (lf 8855446063959214129210) (lf 4094124077) (lf 4094124077)) (node (lf 66526426865689) (lf 84671790792716) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023543) (lf 855787289602146364) (lf 2023543) (lf 2023543))) (node (node (lf 15503515811) (lf 1080987064931844192) (lf 15503515811) (lf 15503515811)) (node (lf 125907840311491) (lf 963883575726997582) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890896033) (lf 9530228750) (lf 123709890896033) (lf 123709890896033)) (lf 3227907))) (node (node (node (lf 1187973) (lf 3342673) (lf 1187973) (lf 1187973)) (node (lf 1071953479747289230) (lf 8265105209906579554348) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 130306960629901) (lf 9372062999808240975958) (lf 130306960629901) (lf 130306960629901)) (node (lf 909411) (lf 10067099670) (lf 909411) (lf 909411))) (node (node (lf 12013723795) (lf 3506559) (lf 12013723795) (lf 12013723795)) (node (lf 16577405079) (lf 9298167918430513791028) (lf 16577405079) (lf 16577405079)) (node (lf 14430134467) (lf 124807187529788) (lf 14430134467) (lf 14430134467)) (node (lf 132507191877809) (lf 114359947477072) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6375563279) (lf 1135019264605519877) (lf 6375563279) (lf 6375563279)) (node (lf 68723570810925) (lf 9298276008120105762874) (lf 68723570810925) (lf 68723570810925)) (node (lf 9150593986187843141784) (lf 846753702068322316) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2023639) (lf 120958896275516) (lf 2023639) (lf 2023639))) (node (node (lf 11879653541) (lf 1144039658738401380) (lf 11879653541) (lf 11879653541)) (node (lf 118211393151171) (lf 8486511193479468286030) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731139018789) (lf 972865490375082004) (lf 57731139018789) (lf 57731139018789)) (lf 3227925))) (node (node (node (lf 13624254603) (lf 3473761) (lf 13624254603) (lf 13624254603)) (node (lf 1080961228892078224) (lf 9298185928430976794668) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 114912858267791) (lf 9372081019704308629600) (lf 114912858267791) (lf 114912858267791)) (node (lf 1071986468854513834) (lf 846761398649716762) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 10256777027746147745798) (lf 1035922481221517356) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8120639529) (lf 8265060181606887161914) (lf 8120639529) (lf 8120639529)) (node (lf 102762974726246480931749908) (lf 1022420481854636088) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 811059) (lf 11006623780) (lf 811059) (lf 811059))) (node (node (lf 123156108083344) (lf 1135020364855738446) (lf 123156108083344) (lf 123156108083344)) (node (lf 1040447) (lf 1080976068271833164) (lf 1040447) (lf 1040447)) (node (lf 8389402717) (lf 720657313769357326) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521802424) (lf 120959433146436) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1532075) (lf 1144050653250650117) (lf 1532075) (lf 1532075)) (node (lf 7047028805) (lf 9298276019115222040654) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 7231970434992514236436) (lf 1892455) (lf 1892455)) (lf 3309861))))) (node (node (node (node (node (lf 548869) (lf 3440941) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 1144052852877934716) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399367) (lf 1080981565829988436) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563297027211302) (lf 7231979442191768993812) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7453250302387237781643) (lf 3424613) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482931) (lf 9371981911925203976236) (lf 1482931) (lf 1482931)) (node (lf 8781587041621250719886) (lf 9150666049822886068324) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584194605) (lf 882790195668746266) (lf 7584194605) (lf 7584194605))) (node (node (lf 963853893275631750) (lf 1144008872278605868) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711622837) (lf 9298077849736501100602) (lf 16711622837) (lf 16711622837)) (node (lf 52232775720983) (lf 1022431477239513148) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007251) (lf 7674728331454972461094) (lf 2007251) (lf 2007251))) (node (node (lf 11208532131) (lf 117656804573268) (lf 11208532131) (lf 11208532131)) (node (lf 4228358201) (lf 8412679180088710447180) (lf 4228358201) (lf 4228358201)) (node (lf 15101305037) (lf 675618015739559950) (lf 15101305037) (lf 15101305037)) (node (lf 1040507) (lf 118760544075846) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597603) (lf 3506491) (lf 1597603) (lf 1597603)) (node (lf 130304007577765) (lf 9371783753541599313964) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679563) (lf 1117019159478976596) (lf 1679563) (lf 1679563)) (node (lf 66528037642341) (lf 7010456384819777716246) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13892706443) (lf 3539313) (lf 13892706443) (lf 13892706443)) (node (lf 93091568025198314593337380) (lf 8412634130898297126964) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 101553901283135817486237712) (lf 124805308317708) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 15906480301) (lf 11812470832) (lf 15906480301) (lf 15906480301))) (node (node (lf 14563942553) (lf 1135006071070359604) (lf 14563942553) (lf 14563942553)) (node (lf 103916399648923) (lf 1135009369000935482) (lf 103916399648923) (lf 103916399648923)) (node (lf 1108004270018969750) (lf 78074720927756) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8389566517) (lf 103366441533496) (lf 8389566517) (lf 8389566517))) (node (node (lf 8412490009117514285188) (lf 1035945570965700694) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161633475) (lf 9371972922318135263308) (lf 14161633475) (lf 14161633475)) (node (lf 53332690051161) (lf 103363622961166) (lf 53332690051161) (lf 53332690051161)) (lf 2089087))) (node (node (node (lf 1368199) (lf 3375437) (lf 1368199) (lf 1368199)) (node (lf 16040468647) (lf 9150512896649229615148) (lf 16040468647) (lf 16040468647)) (node (lf 100344827939107644646129676) (lf 9150611998930776129622) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905372803241) (lf 8117423158830949711894) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11879587985) (lf 3391869) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759956) (lf 1135006070466052148) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132506252353681) (lf 1022425977131155478) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718415) (lf 12751994942) (lf 17114718415) (lf 17114718415))) (node (node (lf 6241296397) (lf 1144016568994218042) (lf 6241296397) (lf 6241296397)) (node (lf 68723570860085) (lf 8855464078357723643962) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709622509769) (lf 936836692819181580) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800663) (lf 107764756545596) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825541159) (lf 1144037459110920199) (lf 3825541159) (lf 3825541159)) (node (lf 1026932878448541828) (lf 1117005965339295822) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709823778976) (lf 720660612706942996) (lf 123709823778976) (lf 123709823778976)) (lf 3383707))) (node (node (node (lf 1384593) (lf 3473751) (lf 1384593) (lf 1384593)) (node (lf 3288702993) (lf 9298122878036193493036) (lf 3288702993) (lf 3288702993)) (node (lf 8707854107422429315212) (lf 9298185957018279116896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 109412288176133264657432618) (lf 882793498230161434) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1220629) (lf 918828891043889196) (lf 1220629) (lf 1220629)) (node (lf 16577454247) (lf 9150620987438333214772) (lf 16577454247) (lf 16577454247)) (node (lf 48933972369429) (lf 124809066578008) (lf 48933972369429) (lf 48933972369429)) (node (lf 1085498367919587504) (lf 120957017243740) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6375858191) (lf 113258623828046) (lf 6375858191) (lf 6375858191)) (node (lf 139100906021037) (lf 8265069198701746569292) (lf 139100906021037) (lf 139100906021037)) (node (lf 14765670602) (lf 104463000387596) (lf 14765670602) (lf 14765670602)) (node (lf 13872496543863466033208) (lf 114361960628286) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15637881001) (lf 1135033558256893957) (lf 15637881001) (lf 15637881001)) (node (lf 8486430125394151096454) (lf 8855464089352839921742) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134706081112293) (lf 7231862348601457147924) (lf 134706081112293) (lf 134706081112293)) (lf 3293463)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124849165) (lf 8264952087519248678956) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564270277) (lf 1026943867054456916) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394310) (lf 104463537258516) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000834017446539126980612) (lf 3408231) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1532083) (lf 9372062976718496792620) (lf 1532083) (lf 1532083)) (node (lf 1712209) (lf 9372063007504822370404) (lf 1712209) (lf 1712209)) (node (lf 8389501005) (lf 936833391197290522) (lf 8389501005) (lf 8389501005))) (node (node (lf 5972893719) (lf 918833288956182580) (lf 5972893719) (lf 5972893719)) (node (lf 136901614280857) (lf 8412643141396086767674) (lf 136901614280857) (lf 136901614280857)) (node (lf 103367511432038939215151126) (lf 15235317828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023603) (lf 127554489745446) (lf 2023603) (lf 2023603))) (node (node (lf 1351717) (lf 126452763508820) (lf 1351717) (lf 1351717)) (node (lf 1441185969646010416) (lf 9298122895628379537484) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 138553499295948) (lf 693632414249074702) (lf 138553499295948) (lf 138553499295948)) (node (lf 14020088513050675347516) (lf 120960238452816) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 303109) (lf 3408193) (lf 303109) (lf 303109)) (node (lf 130304812884133) (lf 8265060173910305767468) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893197963) (lf 1135039055815114836) (lf 13893197963) (lf 13893197963)) (node (lf 66527500738601) (lf 846764700942696470) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288473615) (lf 3539315) (lf 3288473615) (lf 3288473615)) (node (lf 103915996995749) (lf 9371864822732938641460) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709085573325) (lf 1022435872064864268) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523751535) (lf 855787294031331388) (lf 8523751535) (lf 8523751535))) (node (node (lf 483355) (lf 927843786745823290) (lf 483355) (lf 483355)) (node (lf 855787295844221098) (lf 8486466146488078221370) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526426882133) (lf 7231790286609372577804) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980582645) (lf 107764488110136) (lf 16980582645) (lf 16980582645))) (node (node (lf 1324080283297005574) (lf 1135024762163740677) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 55531042021443) (lf 9371981929517390020684) (lf 55531042021443) (lf 55531042021443)) (node (lf 12986944728738600517712) (lf 8117450176030667472910) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544365527102))) (node (node (node (lf 598057) (lf 3359055) (lf 598057) (lf 598057)) (node (lf 11476983951) (lf 1008900880974118956) (lf 11476983951) (lf 11476983951)) (node (lf 121509793849485) (lf 9150621006130030886998) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150634525732254580904) (lf 8560172038198548529174) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (node (lf 12819308723) (lf 9150548929844295155764) (lf 12819308723) (lf 12819308723)) (node (lf 8855446076609906966672) (lf 124805308432410) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856716849) (lf 1044942876427747396) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1279072875734843404) (lf 963882479503720524) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 4094074925) (lf 8855473085556978401338) (lf 4094074925) (lf 4094074925)) (node (lf 136903762043033) (lf 10738565132) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130775) (lf 108864268189756) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825606697) (lf 1117018059967332359) (lf 3825606697) (lf 3825606697)) (node (lf 56630687883331) (lf 8412679181188222074958) (lf 56630687883331) (lf 56630687883331)) (node (lf 827491) (lf 792721505279934484) (lf 827491) (lf 827491)) (lf 3260681))) (node (node (node (lf 1646761) (lf 3277145) (lf 1646761) (lf 1646761)) (node (lf 11879686313) (lf 8855446056262632734764) (lf 11879686313) (lf 11879686313)) (node (lf 44535523106831) (lf 9298194964217533874272) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941675) (lf 990879889287249946) (lf 1941675) (lf 1941675))) (node (node (lf 83418980840614172431630340) (lf 94563637493767) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107989974287270054) (lf 9372026952319524274228) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 51133264076821) (lf 1859744) (lf 51133264076821) (lf 51133264076821)) (node (lf 1085497268139327664) (lf 96768029491236) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1288081174635397134) (lf 1026933973664432206) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 138551150198964) (lf 9150512914241415659596) (lf 138551150198964) (lf 138551150198964)) (node (lf 14094516378) (lf 114358605185036) (lf 14094516378) (lf 14094516378)) (node (lf 136905775325369) (lf 120959030493246) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3959775267) (lf 1144040757645852679) (lf 3959775267) (lf 3959775267)) (node (lf 1646665) (lf 8855473096552094679118) (lf 1646665) (lf 1646665)) (node (lf 134706081079461) (lf 96766955749396) (lf 134706081079461) (lf 134706081079461)) (lf 3522845)))) (node (node (node (node (lf 1138823) (lf 3473717) (lf 1138823) (lf 1138823)) (node (lf 97318390292645) (lf 7527109346167288709164) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638143177) (lf 1135030259721961556) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243941) (lf 114359142055956) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7527046280383705464964) (lf 3457387) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824083) (lf 8486340042399976734772) (lf 12550824083) (lf 12550824083)) (node (lf 44535523155985) (lf 9372026979807314968678) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980517101) (lf 120956614574106) (lf 16980517101) (lf 16980517101))) (node (node (lf 10268893333) (lf 1008905281503756340) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 9298086856935755857978) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441649815) (lf 15235334214) (lf 119311441649815) (lf 119311441649815)) (node (lf 1108019663920054450) (lf 107763951239216) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 88253503491431971867082756) (lf 138546787287045) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175925887434800) (lf 8855446073854818779212) (lf 175925887434800) (lf 175925887434800)) (node (lf 6510338127) (lf 936836692953399310) (lf 6510338127) (lf 6510338127)) (node (lf 14020088509751603462204) (lf 14496284760) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1351813) (lf 3195205) (lf 1351813) (lf 1351813)) (node (lf 8707655931444491223180) (lf 9150503889449974857772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921925) (lf 1144052852273938516) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789404873) (lf 10738647062) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5436219409) (lf 3424633) (lf 5436219409) (lf 5436219409)) (node (lf 101716973625493) (lf 8855364995867386429492) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353743) (lf 15234875406) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523735119) (lf 990895282852692028) (lf 8523735119) (lf 8523735119))) (node (node (lf 102264984453258) (lf 1035930175722176517) (lf 102264984453258) (lf 102264984453258)) (node (lf 855786745484361882) (lf 9371909862027747311674) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526963769429) (lf 720660612170072076) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980549813) (lf 120958627840056) (lf 16980549813) (lf 16980549813))) (node (node (lf 15503532199) (lf 1144031962157006934) (lf 15503532199) (lf 15503532199)) (node (lf 97926090784102505085681668) (lf 9298276018015710412876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401323098192) (lf 118756785979406) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 17114775742))) (node (node (node (lf 1253511) (lf 3211601) (lf 1253511) (lf 1253511)) (node (lf 16040583311) (lf 1116987273641623596) (lf 16040583311) (lf 16040583311)) (node (lf 121510062301325) (lf 9298239994716249522262) (lf 121510062301325) (lf 121510062301325)) (node (lf 893027) (lf 990874387702579222) (lf 893027) (lf 893027))) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (node (lf 12819308695) (lf 8486511179185817124916) (lf 12819308695) (lf 12819308695)) (node (lf 5839167571) (lf 124804905287706) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510795824) (lf 1044943975939375174) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 4228079639) (lf 1035940073541779532) (lf 4228079639) (lf 4228079639)) (node (lf 8389107757) (lf 9150666026733141884986) (lf 8389107757) (lf 8389107757)) (node (lf 1008925627905540248) (lf 7231970430594467725324) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089207) (lf 972880879913992252) (lf 2089207) (lf 2089207))) (node (node (lf 11879653543) (lf 1144039658134208517) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821732469624815622) (lf 9298122896727891165262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859779) (lf 882793497827508244) (lf 1859779) (lf 1859779)) (lf 3162383))) (node (node (node (lf 9597722763) (lf 3375457) (lf 9597722763) (lf 9597722763)) (node (lf 16174686353) (lf 8486529189186280128556) (lf 16174686353) (lf 16174686353)) (node (lf 100949364581849158054887438) (lf 9372026976508780085344) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1859787) (lf 101165404979226) (lf 1859787) (lf 1859787))) (node (node (lf 98966046916740) (lf 1008900883457245228) (lf 98966046916740) (lf 98966046916740)) (node (lf 1107989973884518550) (lf 7600977394952135344186) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 102762089264516544363790356) (lf 15235055652) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974947) (lf 8117423166527531106340) (lf 974947) (lf 974947))) (node (node (lf 15033704600) (lf 1135020364117164037) (lf 15033704600) (lf 15033704600)) (node (lf 1564735) (lf 1008918473160163404) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 120955675049996) (lf 6510321749) (lf 6510321749)) (node (lf 136904835801273) (lf 114362363281476) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12550774955) (lf 1144046255673950320) (lf 12550774955) (lf 12550774955)) (node (lf 7047028807) (lf 9150666037728258162766) (lf 7047028807) (lf 7047028807)) (node (lf 8707908163813707907236) (lf 8560117993903508357140) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3178789)))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 8412553061706957799468) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996939) (lf 1117018059967332436) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642343) (lf 120956211920916) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5301739535) (lf 3441009) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286629) (lf 7600977391653600460852) (lf 33538930286629) (lf 33538930286629)) (node (lf 62128917192781) (lf 9298276037806919712880) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676941) (lf 846766900637040676) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805780629) (lf 1080962875541815348) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 1026922976333430842) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1108004270019068102) (lf 15235481688) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121131093) (lf 120958090969136) (lf 8121131093) (lf 8121131093))) (node (node (lf 99517413531813) (lf 139646903238740) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624713411) (lf 8486529206778466173004) (lf 13624713411) (lf 13624713411)) (node (lf 8523604055) (lf 6936723447322287325198) (lf 8523604055) (lf 8523604055)) (node (lf 139104597409980) (lf 127558113624156) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 319495) (lf 3227975) (lf 319495) (lf 319495)) (node (lf 11879669927) (lf 7896134299634698403884) (lf 11879669927) (lf 11879669927)) (node (lf 51132458639373) (lf 9150593984532266614870) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789388457) (lf 7305757412386998288406) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14026940559) (lf 3539321) (lf 14026940559) (lf 14026940559)) (node (lf 134702859460757) (lf 963869282075836468) (lf 134702859460757) (lf 134702859460757)) (node (lf 132505178579145) (lf 1022435872601735188) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974511) (lf 882809991307231294) (lf 1974511) (lf 1974511))) (node (node (lf 4093861901) (lf 1080966174076698682) (lf 4093861901) (lf 4093861901)) (node (lf 499771) (lf 9150593969139103825978) (lf 499771) (lf 499771)) (node (lf 66526963769417) (lf 792721504743063564) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523817079) (lf 8560145037491505184828) (lf 8523817079) (lf 8523817079))) (node (node (lf 1892519) (lf 1117015861950873696) (lf 1892519) (lf 1892519)) (node (lf 125907840344261) (lf 1008919572671791182) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709622460577) (lf 127552879132686) (lf 123709622460577) (lf 123709622460577)) (lf 3416479))) (node (node (node (lf 1253509) (lf 3424597) (lf 1253509) (lf 1253509)) (node (lf 1071961176731369614) (lf 8412679162496524402732) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8707854109071898132676) (lf 9372081014206750490710) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909387) (lf 127553416003606) (lf 909387) (lf 909387))) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (node (lf 12819259559) (lf 9371954894725486215220) (lf 12819259559) (lf 12819259559)) (node (lf 14430134419) (lf 124807321747518) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856721) (lf 13959954512) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6375858203) (lf 1135019265209892940) (lf 6375858203) (lf 6375858203)) (node (lf 8389107765) (lf 9372062984415078187066) (lf 8389107765) (lf 8389107765)) (node (lf 1117015867454455960) (lf 103363488743436) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2039929) (lf 12617236540) (lf 2039929) (lf 2039929))) (node (node (lf 12416524453) (lf 1080990363332509798) (lf 12416524453) (lf 12416524453)) (node (lf 127007486173379) (lf 8855446074954330406990) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076773038304280644) (lf 990879888884596756) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277077))) (node (node (node (lf 10403045515) (lf 3490145) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 9371972904725949218860) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 8855473108646722584676) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 103364428267546) (lf 1941613) (lf 1941613))) (node (node (lf 10268893331) (lf 1080958477495304236) (lf 10268893331) (lf 10268893331)) (node (lf 8120639513) (lf 8412634134196832010298) (lf 8120639513) (lf 8120639513)) (node (lf 102762974726248130400518164) (lf 12348842040) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 679987) (lf 96768163708966) (lf 679987) (lf 679987))) (node (node (lf 2617548835) (lf 1144027563976278094) (lf 2617548835) (lf 2617548835)) (node (lf 8523341883) (lf 1117004865827668044) (lf 8523341883) (lf 8523341883)) (node (lf 68725718556749) (lf 81373390077966) (lf 68725718556749) (lf 68725718556749)) (node (lf 9187586568371679461560) (lf 1044942872669569092) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1400971) (lf 1144050653720461432) (lf 1400971) (lf 1400971)) (node (lf 5973352521) (lf 9372062995410194464846) (lf 5973352521) (lf 5973352521)) (node (lf 57731273252903) (lf 7969840197942238478356) (lf 57731273252903) (lf 57731273252903)) (lf 3162407))))) (node (node (node (node (node (lf 286727) (lf 3457325) (lf 286727) (lf 286727)) (node (lf 24741897609229) (lf 6862999537914772619308) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270279) (lf 1117010363385823316) (lf 14564270279) (lf 14564270279)) (node (lf 131407277777095) (lf 7674701299961603538964) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1155085) (lf 3457381) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 9298239971626505338924) (lf 12550840499) (lf 12550840499)) (node (lf 1071971074416656526) (lf 9298240002412830916708) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8389501029) (lf 107762474844186) (lf 8389501029) (lf 8389501029))) (node (node (lf 1253401) (lf 1144008871808172039) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 9371864826031473524794) (lf 16711622825) (lf 16711622825)) (node (lf 48934106488855) (lf 1044959920737026108) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 108862791794726) (lf 2007219) (lf 2007219))) (node (node (lf 12013838499) (lf 123154228576340) (lf 12013838499) (lf 12013838499)) (node (lf 4228358193) (lf 8486466156383682871372) (lf 4228358193) (lf 4228358193)) (node (lf 16980386013) (lf 82472901722126) (lf 16980386013) (lf 16980386013)) (node (lf 1007675) (lf 990900775981645894) (lf 1007675) (lf 1007675)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511117) (lf 7600977387255553949740) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 1135033558256894036) (lf 13758980235) (lf 13758980235)) (node (lf 62129454227529) (lf 8117261029244364079126) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 927820697673220230) (lf 3359091) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 93091568025198314593337364) (lf 8855355988668131672116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 101553901350691461298487312) (lf 1022420478901846028) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 9298240007367613317292) (lf 846777895753318456) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14564139161) (lf 1144013270325116980) (lf 14564139161) (lf 14564139161)) (node (lf 103916399583387) (lf 1144016568389894202) (lf 103916399583387) (lf 103916399583387)) (node (lf 1108003719927611542) (lf 720657313635139596) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852564565) (lf 8117423177522647384120) (lf 7852564565) (lf 7852564565))) (node (node (lf 8412526037914533249156) (lf 1035945571099918422) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8338874188302428700867) (lf 8855473095452583051340) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690051153) (lf 8117423154432903200782) (lf 53332690051153) (lf 53332690051153)) (lf 14093884496544902529118))) (node (node (node (lf 1630343) (lf 3440973) (lf 1630343) (lf 1630343)) (node (lf 12819243151) (lf 9298086849239174463532) (lf 12819243151) (lf 12819243151)) (node (lf 100344827939109294114897932) (lf 9298185951520720978006) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063176) (lf 855766398881218582) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14027071633) (lf 3416479) (lf 14027071633) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 1144013269855010868) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8855446076609906966728) (lf 1022435872735952918) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2089199) (lf 891820489096872004) (lf 2089199) (lf 2089199))) (node (node (lf 6241624085) (lf 927853682350473292) (lf 6241624085) (lf 6241624085)) (node (lf 4094124077) (lf 9150611983537613340730) (lf 4094124077) (lf 4094124077)) (node (lf 136904298930391) (lf 972865489838211084) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986798679) (lf 7969885255928744820796) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288670245) (lf 1035953267547095140) (lf 3288670245) (lf 3288670245)) (node (lf 1026932878649892996) (lf 1135020364117213262) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709555343520) (lf 6936669407425293664276) (lf 123709555343520) (lf 123709555343520)) (lf 3178761))) (node (node (node (lf 1646737) (lf 3178841) (lf 1646737) (lf 1646737)) (node (lf 7583703085) (lf 9371909854331165917228) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898083468) (lf 9371972933313251541088) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958125) (lf 891800697484918810) (lf 1958125) (lf 1958125))) (node (node (lf 46730922074131) (lf 927836090164428844) (lf 46730922074131) (lf 46730922074131)) (node (lf 16577454231) (lf 9371981916323250487348) (lf 16577454231) (lf 16577454231)) (node (lf 51132995625029) (lf 124809335013468) (lf 51132995625029) (lf 51132995625029)) (node (lf 8892402629997261095088) (lf 14765260892) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1288063580033433614) (lf 963883578881130574) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 139100905971885) (lf 8412643151291691417676) (lf 139100905971885) (lf 139100905971885)) (node (lf 14765670554) (lf 8117450174931155845132) (lf 14765670554) (lf 14765670554)) (node (lf 13872496542763149099064) (lf 118760007204926) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8560118009301034123428) (lf 1135033558861054054) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486466154191170060422) (lf 9150611994532729618510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134705812644037) (lf 7969732111551181389844) (lf 134705812644037) (lf 134705812644037)) (lf 3391773)))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651620) (lf 8412526040109193527340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012101) (lf 1035951066443415636) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394278) (lf 8117450179329202356244) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552835723) (lf 3424615) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466531) (lf 9372080991117006307372) (lf 1466531) (lf 1466531)) (node (lf 44535523156041) (lf 9372081021903331885156) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389500973) (lf 114359544709146) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825410069) (lf 927840488210939956) (lf 3825410069) (lf 3825410069)) (node (lf 1116994424494424216) (lf 8486430117691059191866) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 103367511432038389123694614) (lf 1022431477910601798) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859795) (lf 101166881374256) (lf 1859795) (lf 1859795))) (node (node (lf 55528357404707) (lf 131950321729620) (lf 55528357404707) (lf 55528357404707)) (node (lf 1441185969646010416) (lf 9371909871923351961676) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 69825498701911) (lf 84671925010446) (lf 69825498701911) (lf 69825498701911)) (node (lf 14020088513050675216444) (lf 13959413840) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 565253) (lf 3440961) (lf 565253) (lf 565253)) (node (lf 130304812884109) (lf 8412634126500250615852) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663171) (lf 1144046255204073556) (lf 1663171) (lf 1663171)) (node (lf 132506789404901) (lf 936836693490270230) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5435957263) (lf 3252619) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447589) (lf 7896134304032744914996) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178595533) (lf 124803965763596) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211023) (lf 882808891795603516) (lf 7584211023) (lf 7584211023))) (node (node (lf 3959644171) (lf 102263507550266) (lf 3959644171) (lf 3959644171)) (node (lf 855787295844221082) (lf 8855401027962940342330) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526963769431) (lf 81373255860236) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114405) (lf 114361557975096) (lf 16712114405) (lf 16712114405))) (node (node (lf 10847144904496058220550) (lf 1135024762768031830) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 55530505183301) (lf 9150666036628746534988) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457348696) (lf 107761669537806) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 115457101795695841518534718))) (node (node (node (lf 79791760605869320014184452) (lf 3440975) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12819193999) (lf 1026915279752036396) (lf 12819193999) (lf 12819193999)) (node (lf 121510062301381) (lf 9298194958719975735382) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579047833768) (lf 8117459187627968741398) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (node (lf 12416606375) (lf 9298122882434240004148) (lf 12416606375) (lf 12416606375)) (node (lf 8855446076609906933904) (lf 1022425977399590938) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129454063665) (lf 13154648132) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10478164998019837231116) (lf 1008918475643289676) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 499765) (lf 9150620990736868098106) (lf 499765) (lf 499765)) (node (lf 136904298930377) (lf 90169349013516) (lf 136904298930377) (lf 136904298930377)) (node (lf 2040055) (lf 8117504244514963456060) (lf 2040055) (lf 2040055))) (node (node (lf 7046832169) (lf 1135032458745249797) (lf 7046832169) (lf 7046832169)) (node (lf 56630687948871) (lf 8486466157483194499150) (lf 56630687948871) (lf 56630687948871)) (node (lf 843875) (lf 828750302298963988) (lf 843875) (lf 843875)) (lf 3293449))) (node (node (node (lf 7379454317793767374980) (lf 3293529) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879686289) (lf 9150593961442522431532) (lf 11879686289) (lf 11879686289)) (node (lf 52232238784527) (lf 9371981940512506298464) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958115) (lf 87971265757210) (lf 1958115) (lf 1958115))) (node (node (lf 810731505810817156) (lf 963864884028997637) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107989974287270038) (lf 9298276004821570879540) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 48933972254741) (lf 1022420480512458788) (lf 48933972254741) (lf 48933972254741)) (node (lf 974965) (lf 101166076067876) (lf 974965) (lf 974965))) (node (node (lf 10551960982613441822734) (lf 1035941172919189582) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 138551150198956) (lf 9298086866831360507980) (lf 138551150198956) (lf 138551150198956)) (node (lf 1810525) (lf 972854491634925580) (lf 1810525) (lf 1810525)) (node (lf 136905641238745) (lf 12751454270) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3959775243) (lf 1135039056419192944) (lf 3959775243) (lf 3959775243)) (node (lf 4899528773) (lf 9150621001731984375886) (lf 4899528773) (lf 4899528773)) (node (lf 134705543946405) (lf 7231952420594004721684) (lf 134705543946405) (lf 134705543946405)) (lf 3359007)))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 103915728511147) (lf 837764094328520748) (lf 103915728511147) (lf 103915728511147)) (node (lf 1663051) (lf 1144037459110920276) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 118757188632596) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918828891447050372) (lf 3285391) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482805) (lf 9150422829054728552500) (lf 1482805) (lf 1482805)) (node (lf 62127843434569) (lf 9298276032309361573990) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177933) (lf 10335535130) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805780631) (lf 1026919680013271092) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 9371873833230728282170) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804250415255) (lf 124808529166416) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 108863462883376) (lf 2007157) (lf 2007157))) (node (node (lf 99517413499043) (lf 138547391594580) (lf 99517413499043) (lf 99517413499043)) (node (lf 1597507) (lf 9150593979034708475980) (lf 1597507) (lf 1597507)) (node (lf 8523620447) (lf 990879888481943566) (lf 8523620447) (lf 8523620447)) (node (lf 139104664395965) (lf 127557845188696) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1613957) (lf 3227973) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488486540) (lf 9298077842039919706156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132727140421) (lf 8412724221582542372950) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789404841) (lf 8117306065240637866006) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731956877) (lf 3449251) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025301) (lf 9150512901047276126260) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085573265) (lf 124805308383252) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194343) (lf 103364831199292) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111373) (lf 1035930177802911802) (lf 1812111373) (lf 1812111373)) (node (lf 1548349) (lf 8412724206189379584058) (lf 1548349) (lf 1548349)) (node (lf 53332287332377) (lf 6936669403027247153164) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443547829) (lf 12348801080) (lf 16443547829) (lf 16443547829))) (node (node (lf 1368227) (lf 1026943869269082208) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 9372062994310682837068) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961617) (lf 990869989656068110) (lf 123709890961617) (lf 123709890961617)) (lf 140204243271870))) (node (node (node (lf 1384583) (lf 3244369) (lf 1384583) (lf 1384583)) (node (lf 855780697633505422) (lf 1135001672419541036) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 130306155323533) (lf 9372026971011221946454) (lf 130306155323533) (lf 130306155323533)) (node (lf 893003) (lf 8560280124589605617686) (lf 893003) (lf 893003))) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (node (lf 16577454265) (lf 8855446060660679245876) (lf 16577454265) (lf 16577454265)) (node (lf 5704933395) (lf 124805576917028) (lf 5704933395) (lf 5704933395)) (node (lf 13577312604388730732592) (lf 13288865862) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 6375563287) (lf 1080976069681348684) (lf 6375563287) (lf 6375563287)) (node (lf 1024061) (lf 9298239979323086733370) (lf 1024061) (lf 1024061)) (node (lf 1117015867454570648) (lf 7969840193544191967244) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16577781975) (lf 118759872987196) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416524455) (lf 1144039658604183652) (lf 12416524455) (lf 12416524455)) (node (lf 118211393167559) (lf 9371909873022863589454) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859747) (lf 891800697082265620) (lf 1859747) (lf 1859747)) (lf 3211535))) (node (node (node (lf 10403029131) (lf 3408225) (lf 10403029131) (lf 10403029131)) (node (lf 132503030833321) (lf 8855464070661142249516) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912858300559) (lf 9298276029010826690656) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859755) (lf 7010609509406131847194) (lf 1859755) (lf 1859755))) (node (node (lf 98966248267908) (lf 1026915281966759980) (lf 98966248267908) (lf 98966248267908)) (node (lf 1515577) (lf 918836584202731578) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 15235072038) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974931) (lf 104464611000356) (lf 974931) (lf 974931))) (node (node (lf 15033704592) (lf 1135020364721520718) (lf 15033704592) (lf 15033704592)) (node (lf 516155) (lf 1026932871938080844) (lf 516155) (lf 516155)) (node (lf 68725987057741) (lf 9396011020) (lf 68725987057741) (lf 68725987057741)) (node (lf 1121531563521933528) (lf 118760409858116) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11611234443) (lf 1144046255808168048) (lf 11611234443) (lf 11611234443)) (node (lf 5436416069) (lf 9298239990318203011150) (lf 5436416069) (lf 5436416069)) (node (lf 9003056068993060733092) (lf 101165002326036) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195173)))) (node (node (node (node (lf 1597579) (lf 3391803) (lf 1597579) (lf 1597579)) (node (lf 103915460059277) (lf 8486340038001930223660) (lf 103915460059277) (lf 103915460059277)) (node (lf 12175202411205714526218) (lf 1135032458745249876) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129454243913) (lf 9932881940) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9961593089371192508422) (lf 3457393) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 33538930286613) (lf 918833285667848244) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843418129) (lf 9372063014101892137072) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906676909) (lf 11007164452) (lf 15906676909) (lf 15906676909))) (node (node (lf 12416393365) (lf 1116991672560844852) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559987) (lf 1035930175722389562) (lf 105016045559987) (lf 105016045559987)) (node (lf 972895731106496662) (lf 1859678) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121131061) (lf 11811930160) (lf 8121131061) (lf 8121131061))) (node (node (lf 125905692598437) (lf 139646433132551) (lf 125905692598437) (lf 125905692598437)) (node (lf 14161584323) (lf 8855464088253328293964) (lf 14161584323) (lf 14161584323)) (node (lf 8523604047) (lf 91268994875406) (lf 8523604047) (lf 8523604047)) (node (lf 139104597278908) (lf 15570108510) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 581639) (lf 3260743) (lf 581639) (lf 581639)) (node (lf 11879669903) (lf 8265069181109560524844) (lf 11879669903) (lf 11879669903)) (node (lf 100344827939109294114947140) (lf 9298167937122211463254) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835899593) (lf 7969840199041750106134) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10805715085) (lf 3187075) (lf 10805715085) (lf 10805715085)) (node (lf 134702322458773) (lf 1008905279020630068) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353741) (lf 124804502634516) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718439) (lf 936853186835775550) (lf 17114718439) (lf 17114718439))) (node (node (lf 6241345549) (lf 1116994971095728186) (lf 6241345549) (lf 6241345549)) (node (lf 8389107771) (lf 9298167921729048674362) (lf 8389107771) (lf 8389107771)) (node (lf 103971162662587912732344344) (lf 828750301762093068) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121147495) (lf 104466221613116) (lf 8121147495) (lf 8121147495))) (node (node (lf 1384489) (lf 1135030260326170720) (lf 1384489) (lf 1384489)) (node (lf 918844288368394372) (lf 1026933971449708622) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709823844560) (lf 720658413683654676) (lf 123709823844560) (lf 123709823844560)) (lf 3449251))) (node (node (node (lf 1384581) (lf 3473749) (lf 1384581) (lf 1384581)) (node (lf 1071961176731336846) (lf 8486466138791496826924) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8117504253868195217548) (lf 8486529217773582450784) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909355) (lf 792721505682587674) (lf 909355) (lf 909355))) (node (node (lf 12013756563) (lf 810742499852582956) (lf 12013756563) (lf 12013756563)) (node (lf 12819259543) (lf 9150611980239078457396) (lf 12819259543) (lf 12819259543)) (node (lf 1728707) (lf 124807724400708) (lf 1728707) (lf 1728707)) (node (lf 132507057660081) (lf 990910676015480920) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 4228046863) (lf 1135019264605519879) (lf 4228046863) (lf 4228046863)) (node (lf 8389107757) (lf 9372080998813587701818) (lf 8389107757) (lf 8389107757)) (node (lf 14832787659) (lf 7231979437793722482700) (lf 14832787659) (lf 14832787659)) (node (lf 66527500640313) (lf 127555966140476) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15637749925) (lf 1117019159478976517) (lf 15637749925) (lf 15637749925)) (node (lf 127008023044291) (lf 9150593980134220103758) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304280612) (lf 87970863104020) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162391))) (node (node (node (lf 13624270987) (lf 3514795) (lf 13624270987) (lf 13624270987)) (node (lf 3959857203) (lf 8855473077860397006892) (lf 3959857203) (lf 3959857203)) (node (lf 113813078204559) (lf 9150621013826612281444) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194661) (lf 855768597904474138) (lf 7584194661) (lf 7584194661))) (node (node (lf 118207768879251) (lf 1116987274514333740) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511308765289616048152) (lf 8486421110491804434490) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1761367) (lf 15235219512) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 101166210285606) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2885984291) (lf 1144027563506122759) (lf 2885984291) (lf 2885984291)) (node (lf 1564859) (lf 1135019264605585484) (lf 1564859) (lf 1564859)) (node (lf 6241820749) (lf 5682272792713718054926) (lf 6241820749) (lf 6241820749)) (node (lf 1121531562716496056) (lf 13154107460) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12550758563) (lf 1144050653250650119) (lf 12550758563) (lf 12550758563)) (node (lf 7047094345) (lf 9372081009808703979598) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798918) (lf 8117414150532183326740) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211559))))) (node (node (node (node (node (lf 286731) (lf 3211569) (lf 286731) (lf 286731)) (node (lf 33538393350181) (lf 7527082324569524437036) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638012103) (lf 1135024762163740756) (lf 15638012103) (lf 15638012103)) (node (lf 135805324288199) (lf 8117423157731438084116) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5167521805) (lf 3506533) (lf 5167521805) (lf 5167521805)) (node (lf 12148170915) (lf 9372026947921477763116) (lf 12148170915) (lf 12148170915)) (node (lf 1071971074416623758) (lf 9372026978707803340900) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7315693645) (lf 891797394923503642) (lf 7315693645) (lf 7315693645))) (node (node (lf 1677910037) (lf 1144008872412823596) (lf 1677910037) (lf 1677910037)) (node (lf 16711622809) (lf 927843783457488954) (lf 16711622809) (lf 16711622809)) (node (lf 52232641372183) (lf 15235252284) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023651) (lf 936839988267057190) (lf 2023651) (lf 2023651))) (node (node (lf 11476983971) (lf 123154362794068) (lf 11476983971) (lf 11476983971)) (node (lf 4228325425) (lf 8855401037858544992332) (lf 4228325425) (lf 4228325425)) (node (lf 16980353229) (lf 7010456380421731205134) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 120959567364166) (lf 2072701) (lf 2072701)))) (node (node (node (lf 106501) (lf 3350935) (lf 106501) (lf 106501)) (node (lf 130304812916909) (lf 918828887621337132) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893198019) (lf 1144040757645852756) (lf 13893198019) (lf 13893198019)) (node (lf 62129454227497) (lf 693636812295585814) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1187857) (lf 3391859) (lf 1187857) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 9150503893848021368884) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 101553901350691461298454544) (lf 1022425976460066828) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1957999) (lf 972878685319921720) (lf 1957999) (lf 1957999))) (node (node (lf 7969822190145161576596) (lf 1144013270459334708) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911276699) (lf 8265105217603160948794) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777753) (lf 6936642381429482881036) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 7969876246530466807864) (lf 7852564533) (lf 7852564533))) (node (node (lf 8412526040113757855876) (lf 1080981567239487574) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1613893) (lf 9150621000632472748108) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 855762000834707470) (lf 53332690018385) (lf 53332690018385)) (lf 14093884496544902529086))) (node (node (node (lf 335889) (lf 3457357) (lf 335889) (lf 335889)) (node (lf 16040583345) (lf 9371873825534146887724) (lf 16040583345) (lf 16040583345)) (node (lf 114912724082829) (lf 9371972927815693402198) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063144) (lf 104463671476246) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14027202705) (lf 3441021) (lf 14027202705) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 8265105214304626065460) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8265082710607389065360) (lf 124804636852246) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1958095) (lf 990899680899203140) (lf 1958095) (lf 1958095))) (node (node (lf 6241624077) (lf 112159112200268) (lf 6241624077) (lf 6241624077)) (node (lf 68723570860077) (lf 9298185936127558189114) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709622509721) (lf 990879888347725836) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114800375) (lf 8117459208518689669180) (lf 17114800375) (lf 17114800375))) (node (node (lf 3825541157) (lf 1080989263820882020) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 1144027563506171982) (lf 1630279) (lf 1630279)) (node (lf 1013430876934635680) (lf 84672327663636) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3211529))) (node (node (node (lf 1384601) (lf 3211609) (lf 1384601) (lf 1384601)) (node (lf 7583703057) (lf 8412724198492798189612) (lf 7583703057) (lf 7583703057)) (node (lf 1695823) (lf 8855473106447699329120) (lf 1695823) (lf 1695823)) (node (lf 1941731) (lf 936836693758705690) (lf 1941731) (lf 1941731))) (node (node (lf 5704458261) (lf 94563637493765) (lf 5704458261) (lf 5704458261)) (node (lf 16577257623) (lf 9150666023434607001652) (lf 16577257623) (lf 16577257623)) (node (lf 46734814781461) (lf 15235022942) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919390896) (lf 1310814) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1288081174635429910) (lf 963883579015348302) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 103916332548268) (lf 8486430127586663841868) (lf 103916332548268) (lf 103916332548268)) (node (lf 14765605018) (lf 882782499087351820) (lf 14765605018) (lf 14765605018)) (node (lf 136905775456473) (lf 990896377935134782) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1400875) (lf 1135033558256893959) (lf 1400875) (lf 1400875)) (node (lf 8486466157489772093574) (lf 9298185947122674466894) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 134705812644005) (lf 90169885884436) (lf 134705812644005) (lf 134705812644005)) (lf 3473693)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 9150395803058917769260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564335817) (lf 1080987063388209236) (lf 14564335817) (lf 14564335817)) (node (lf 9076870067985174806694) (lf 107762072190996) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 774698310208405636) (lf 3457383) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466515) (lf 7527109350565335220276) (lf 1466515) (lf 1466515)) (node (lf 53331750412365) (lf 9150666050922397696102) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315497005) (lf 118757591285786) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972893717) (lf 98964972666932) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 8855364999165921312826) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 1022435875957178438) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859763) (lf 103365904662576) (lf 1859763) (lf 1859763))) (node (node (lf 55528894308389) (lf 136348368306260) (lf 55528894308389) (lf 55528894308389)) (node (lf 175926021685304) (lf 8412724216084984234060) (lf 175926021685304) (lf 175926021685304)) (node (lf 6510338135) (lf 792721504877281294) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050138345532) (lf 990910671586295896) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1155205) (lf 3522881) (lf 1155205) (lf 1155205)) (node (lf 6936768500368374268044) (lf 8486421102795223040044) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663115) (lf 1135043453861691476) (lf 1663115) (lf 1663115)) (node (lf 136904835916005) (lf 972865490509299734) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288473613) (lf 3375481) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447573) (lf 8265069185507607035956) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085573321) (lf 1044959917515800588) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523735143) (lf 936852087324147772) (lf 8523735143) (lf 8523735143))) (node (node (lf 12550627475) (lf 963872583764852794) (lf 12550627475) (lf 12550627475)) (node (lf 855787295844155546) (lf 9150548933142830039098) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66526426882073) (lf 720658413146783756) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712114357) (lf 8117540271112959230008) (lf 16712114357) (lf 16712114357))) (node (node (lf 1324114368224616454) (lf 1144031962022789206) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 55531042054213) (lf 9298239989218691383372) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457348688) (lf 108861181181966) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 17114775790))) (node (node (node (lf 1106053) (lf 3457359) (lf 1106053) (lf 1106053)) (node (lf 12819161231) (lf 1035922479140995116) (lf 12819161231) (lf 12819161231)) (node (lf 114912724033677) (lf 9371981935014948159574) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052578913616040) (lf 114359276273686) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 12416606359) (lf 9371909858729212428340) (lf 12416606359) (lf 12416606359)) (node (lf 8855446076609772716176) (lf 1022431474957811738) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510992464) (lf 936857584882286662) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1279072875734794252) (lf 1026932874152804428) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8389107765) (lf 9298194943326812946490) (lf 8389107765) (lf 8389107765)) (node (lf 136904298930329) (lf 96766418878476) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114783975) (lf 114361826410556) (lf 17114783975) (lf 17114783975))) (node (node (lf 7046897705) (lf 1135032459349426276) (lf 7046897705) (lf 7046897705)) (node (lf 98530627489893313900199942) (lf 8855401038958056620110) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876195) (lf 846764700808478740) (lf 1876195) (lf 1876195)) (lf 3326217))) (node (node (node (lf 1138699) (lf 3277151) (lf 1138699) (lf 1138699)) (node (lf 16174686381) (lf 9298167914032467279916) (lf 16174686381) (lf 16174686381)) (node (lf 52232104501263) (lf 9150666047623862812768) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958091) (lf 10738679834) (lf 1958091) (lf 1958091))) (node (node (lf 83572884127876) (lf 963864887183458348) (lf 83572884127876) (lf 83572884127876)) (node (lf 1107986675349635222) (lf 9372062981116543303732) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 51132995510293) (lf 1022424878559035428) (lf 51132995510293) (lf 51132995510293)) (node (lf 958547) (lf 846766896207855652) (lf 958547) (lf 958547))) (node (node (lf 10805772432) (lf 1080977169192976462) (lf 10805772432) (lf 10805772432)) (node (lf 1135011022429913260) (lf 9371873843126332932172) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332555767885) (lf 118756651761676) (lf 53332555767885) (lf 53332555767885)) (node (lf 136905641238713) (lf 127556100358206) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1417387) (lf 1135039055815114759) (lf 1417387) (lf 1417387)) (node (lf 5436416071) (lf 9298194954321929224270) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229124) (lf 7969822183543728963604) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408159)))) (node (node (node (node (lf 1597575) (lf 3277113) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 7896044227642150830124) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302231115) (lf 1035953265466703956) (lf 5302231115) (lf 5302231115)) (node (lf 57731273498697) (lf 990873288190951444) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 918828891648401540) (lf 3375473) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638579221) (lf 9297996781644673400884) (lf 31339638579221) (lf 31339638579221)) (node (lf 62128917192783) (lf 9372063008604333998182) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177901) (lf 127553684439066) (lf 16175177901) (lf 16175177901))) (node (node (lf 12416393367) (lf 1026919677798285319) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 963872580610719802) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 118211661586583) (lf 15235416144) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389599349) (lf 114361021104176) (lf 8389599349) (lf 8389599349))) (node (node (lf 125905692565667) (lf 138546787287047) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294659) (lf 9298167931624653324364) (lf 4765294659) (lf 4765294659)) (node (lf 69825364418639) (lf 10738581518) (lf 69825364418639) (lf 69825364418639)) (node (lf 139104127525053) (lf 1044956066809102428) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 122887) (lf 3162439) (lf 122887) (lf 122887)) (node (lf 8707709974640019669132) (lf 9371864818334892130348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 8486511197877514797142) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803301) (lf 96767089967126) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10805715087) (lf 3473785) (lf 10805715087) (lf 10805715087)) (node (lf 103915996881045) (lf 9298086853637220974644) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178595473) (lf 1022425976996937748) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114734831) (lf 1044938478381236284) (lf 17114734831) (lf 17114734831))) (node (node (lf 4093861909) (lf 1035930175722176519) (lf 4093861909) (lf 4093861909)) (node (lf 4094124085) (lf 8486511182484352008250) (lf 4094124085) (lf 4094124085)) (node (lf 66526426865737) (lf 693631314737446924) (lf 66526426865737) (lf 66526426865737)) (node (lf 1135043461982748852) (lf 127555697705016) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 15503515811) (lf 1080987064797626464) (lf 15503515811) (lf 15503515811)) (node (lf 97926681115943860034904068) (lf 9372081008709192351820) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709890961569) (lf 120955809267726) (lf 123709890961569) (lf 123709890961569)) (lf 3162371))) (node (node (node (lf 1646727) (lf 3260753) (lf 1646727) (lf 1646727)) (node (lf 1071961176731369638) (lf 1144008871808499756) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 121509793800333) (lf 9298276023513268551766) (lf 121509793800333) (lf 121509793800333)) (node (lf 892971) (lf 120956346138646) (lf 892971) (lf 892971))) (node (node (lf 10403111059) (lf 3473791) (lf 10403111059) (lf 10403111059)) (node (lf 12416508055) (lf 9150593965840568942644) (lf 12416508055) (lf 12416508055)) (node (lf 1761491) (lf 124806919094328) (lf 1761491) (lf 1761491)) (node (lf 132507192074449) (lf 990906277968969808) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 4228079631) (lf 1117004866700378188) (lf 4228079631) (lf 4228079631)) (node (lf 4094074925) (lf 9372026955618059157562) (lf 4094074925) (lf 4094074925)) (node (lf 1117012018962432152) (lf 8117414146134136815628) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2023655) (lf 990895278423507004) (lf 2023655) (lf 2023655))) (node (node (lf 15637749927) (lf 1144039658134208519) (lf 15637749927) (lf 15637749927)) (node (lf 127007486189767) (lf 8412724217184495861838) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876069) (lf 936836693356052500) (lf 1876069) (lf 1876069)) (lf 3195157))) (node (node (node (lf 11476770955) (lf 3440993) (lf 11476770955) (lf 11476770955)) (node (lf 132503030833297) (lf 9150611975841031946284) (lf 132503030833297) (lf 132503030833297)) (node (lf 131405666967751) (lf 9372063005305799114848) (lf 131405666967751) (lf 131405666967751)) (node (lf 1663147) (lf 8117414153830718210074) (lf 1663147) (lf 1663147))) (node (node (lf 1237015) (lf 1026915282100977708) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 7896125300132025040954) (lf 8120639541) (lf 8120639541)) (node (lf 102762974708232082422267924) (lf 15235153968) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974899) (lf 990882084283973668) (lf 974899) (lf 974899))) (node (node (lf 123156108083344) (lf 1135020364117164039) (lf 123156108083344) (lf 123156108083344)) (node (lf 8523341883) (lf 1035940071327039564) (lf 8523341883) (lf 8523341883)) (node (lf 6510321741) (lf 127552744914956) (lf 6510321741) (lf 6510321741)) (node (lf 1121531563521933496) (lf 990899676470018116) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1400995) (lf 1135043454465704056) (lf 1400995) (lf 1400995)) (node (lf 5973286981) (lf 9372026966613175435342) (lf 5973286981) (lf 5973286981)) (node (lf 9003074083391570215076) (lf 7010609506107596963860) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227941)))) (node (node (node (node (lf 1335443) (lf 3440955) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 8855274919476792344620) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893214411) (lf 1144039658134208596) (lf 13893214411) (lf 13893214411)) (node (lf 66527500755017) (lf 127553281785876) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9731956875) (lf 3482023) (lf 9731956875) (lf 9731956875)) (node (lf 31339638464533) (lf 7896125296833490157620) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553901350691461298487368) (lf 9372081028500401651824) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16980484301) (lf 846768000148668454) (lf 16980484301) (lf 16980484301))) (node (node (lf 14563877013) (lf 1116991671687872519) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559979) (lf 1080966172667183162) (lf 105016045559979) (lf 105016045559979)) (node (lf 1108004270019068054) (lf 15571116136) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8389566565) (lf 127555160834096) (lf 8389566565) (lf 8389566565))) (node (node (lf 125906229502117) (lf 139647037456468) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 9150611993433217990732) (lf 13624729795) (lf 13624729795)) (node (lf 12913288357932668993614) (lf 96766553096206) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 139104060407996))) (node (node (node (lf 1171591) (lf 3342663) (lf 1171591) (lf 1171591)) (node (lf 12819243175) (lf 8412643133699505373228) (lf 12819243175) (lf 12819243175)) (node (lf 100344237589254090412032012) (lf 9371954913417183887446) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899561) (lf 846759199626461206) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11879456909) (lf 3219847) (lf 11879456909) (lf 11879456909)) (node (lf 6936804533563976614036) (lf 1080962874132299828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556881) (lf 1044959918052671508) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040911055) (lf 990896382364319806) (lf 16040911055) (lf 16040911055))) (node (node (lf 6241624091) (lf 1135009369605242938) (lf 6241624091) (lf 6241624091)) (node (lf 33539064504365) (lf 9371954898024021098554) (lf 33539064504365) (lf 33539064504365)) (node (lf 103972048137830297584074776) (lf 846764700271607820) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147479) (lf 7969876248729490063420) (lf 8121147479) (lf 8121147479))) (node (node (lf 2751782949) (lf 1144037459110920197) (lf 2751782949) (lf 2751782949)) (node (lf 8412634141899923931268) (lf 1035941170838667342) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013430876934635680) (lf 8117243013746342936596) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3514795))) (node (node (node (lf 1646725) (lf 3490133) (lf 1646725) (lf 1646725)) (node (lf 1071961176328683662) (lf 8855401020266358947884) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8707800064226900869260) (lf 8855464099248444571744) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811051) (lf 846764701211131930) (lf 811051) (lf 811051))) (node (node (lf 14161240211) (lf 837764097616855084) (lf 14161240211) (lf 14161240211)) (node (lf 12013854871) (lf 9371972909123995729972) (lf 12013854871) (lf 12013854871)) (node (lf 1728659) (lf 124807858618438) (lf 1728659) (lf 1728659)) (node (lf 132506789224625) (lf 118757993988184) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6375530511) (lf 1144026464464650316) (lf 6375530511) (lf 6375530511)) (node (lf 103916399665325) (lf 927853679062138956) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832787611) (lf 8117423153333391573004) (lf 14832787611) (lf 14832787611)) (node (lf 13872496543863466164312) (lf 8117450202418946539582) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416589993) (lf 1117019160351539302) (lf 12416589993) (lf 12416589993)) (node (lf 127008023109831) (lf 9298167932724164952142) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678058756990325784612) (lf 10738630676) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3211543))) (node (node (node (lf 11476885643) (lf 3375461) (lf 11476885643) (lf 11476885643)) (node (lf 3959840803) (lf 9150620983040286703660) (lf 3959840803) (lf 3959840803)) (node (lf 1071971074416656582) (lf 9298194966416557129828) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8389533805) (lf 104463939911706) (lf 8389533805) (lf 8389533805))) (node (node (lf 14429659287) (lf 1135001673023848492) (lf 14429659287) (lf 14429659287)) (node (lf 12416622761) (lf 8855355991966666555450) (lf 12416622761) (lf 12416622761)) (node (lf 48934106587207) (lf 1022421581634715708) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023669) (lf 8117414160427787976742) (lf 2023669) (lf 2023669))) (node (node (lf 3422855203) (lf 1144027564110495822) (lf 3422855203) (lf 3422855203)) (node (lf 17114325179) (lf 1144026463994544204) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 7010438366023221690382) (lf 8389369941) (lf 8389369941)) (node (lf 1121530463204868280) (lf 114362497499206) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12550758539) (lf 1144050653854679160) (lf 12550758539) (lf 12550758539)) (node (lf 7047159881) (lf 1008923970718318676) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798886) (lf 846758100114833428) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309863))))))
set_option maxRecDepth 524288 in
private def p35945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1724823904b20262b743508aed0e3e132c83188cf0f8623042c0878889971e0c19a878b1186132c82f5047835217248388aa70d021ef42489069141e1aac3c1866920be233c3e1889711821b3c369861104c208c419a8363208e2bb2838d069141e1ef481c81a90d4616742e49016a0d31ef42ce9068a0df0994368503b8c2617fa2e4c6ab0b92173c2e88add15c61d04309903aa0db411446a50638f06418a835c5d30baa0092834c6ab04ca417c1bc8351105d417e3d2874120bd419e3a185970f4941964648847913e211a831c7ab20c30dcc7e847bd956a1ef482fc1bb15c5411e823878aa0bb1b4482dc8c3118a226282acfa9112d413635190128f7b1aac0d485cd0e8241341b9905911aa1ef444685ff20aa184c2e78adca0b31aac82bc7830f4d415682687410b9a1aac0d485ff0c06184c1e38add085240e41b986ab0f0607e43d388cf0f86225c12786792096120c33d8a0f09160994369504d85161d042e686ab0f0606a40fc832b066a0de43d388cf11aa1f0c3de88c1111a17fc308861315ba173c82a904d15d9415633f90538f1e41462bf8ac0a09f173c826c7310d3217c2825c5cf0d3a404a824d033119d411e38a871f0be22b72822c8b5111940ee81d85fea0830f343014863911e227c431503f89a6142281ec4d70ac51e963c187a4a0731a9c33681a90d821aec3628ae315ce2bbc2e68741207240f45658759207e0b7c26b8713208a410457650458e2a135c3a087830d4e19bc33f87a5119e1f0c46087890ada158a820c73115ba184c82085fea07b40e43608ae30d8a2bbc3a087830b9a1b1c55a86a703520f3481e50418d8a2bbc3608ae30e8240e4820503b8f0640ea81fd0390d822b8c3628aef035240fa821c125061941063c186a7207540fe3a087830b9a1a9c26b8525078e40f6301903b911a1ef446a87a4a0731b1457786c7206f167455a503589ae1492819c8d111811f2e44a87caa0630a3c38980db05d940be1cc83e2859300cc0e8818303490afe15f8705059140b60618178811f00bc112808e81ab135c2b240d381aa034c389502b850a0caa814c7590205409e35d8097011e1a54812c07903f619e2811c28305d94086018872f01e905d63ab8174a03f100c23b84c89d9f0fc41fd8ece9da700c408e806c9d97060c0d14ec5808a0e7c20f83e087e70fcc76983ed1d950fce1f983f91d89404e0f9867881db07bc809400781a203b2000c0070002071c0c9501d81a20474076501ba00e024480cc1ef0d46405e2118678a02b04840b750138d820962808c045080e01b2807cee9201b1b3476d500b8452401a804c0bd02dd401e017808e8feb22fc3fa5005824205da41bc8bd106d400e0f9823704620cc403a80bf01210d5e0c883570421400634c87310f353ffe208806c9ffb033c07948458f060dec7ef8fc90f5908462be83b10e4a02242e585e111061ef4401884504223fee33084429ff301842a94ff789a614a42844ff58d8e12227f9c4d71f6615ac21683e29fe3234440d44cb8f76234a262c4c500ca132a7f7c7110ad53e867d0856a9fdb123c2d742118d1e08427e1c5cb0e4e1a247e14feb850a0b1a7f4c5cf0bdd3f9e3ac87129fcb108c2b44fe38d3e108c3d08fe18e0615a27efc78306f604ac1a281e9062d20be46d83910f831f044174fdd88161dd23f7c28b0e250c6e3f7831b06762d2c1a6835115c229f414281f306fa0caa7edcfa910e50c6e18d8c8f19261fbc7ed8c910e561e6c4ed869f0d422e9453e8eb90112356c05e80969fb73f145a58fcb86f60d247e54fd98f1e195c1894fd789ae3f5621485629fa710a42b54fc586fa3f121acc7230d1a0d643c54fd185160caa3f7cc9306f21fba7e7c1731f6d1fbe64987ef169616547e6c37d1ed91fbe19a87ef1f9632427dac7831f9920763c18fb50f8623047dc881d0f76234c7e6c7a90f561bb4328878a9f730c543788fb89f9716543c1812b0af23ed43e188c10f1a1bb437887a9062a3f264698fc7918a20727dac7831036233c18a86f70f511fbe3c18fb5103620743e187bb10e61fbc4698fc6842302241084fc78b2a1e0c3d487ab0e721d0c3598c4917d604ac0b380f709ae10a428f85630a4e15b42d6431b86361c6c6104fc585163f060fc832a86370c6c7e08b4a9f8706442f04fc199263efe2d08fbd82e60de47dbc37d1d850c6e7db8c9119261cec2ca878306f61ea446987bb103a0c6c7dac12b1f693eee17b838e9f6b0cd418b831503d209f453e836515c10c6e64985950e761e0c1bd87a911a61eec40e8fb719220c6c7dd8129062e0c540f4827d14fa2b8435087330f4215b47da4fbb825639ea18dc12b1926165439d878306f61ea47da8c930b2a1cec3c1837b0f52234c3dd88a7103a233c3e188af10fe3edc648856d06361e8434f857717490c6e399873115c231ec610827d0b9614cc37e831b0ec6139432b829b0bc13ede2bc8fb69f730c5c32b878a9f6f324c39d85950f063edc46087c3119e0de43d44fb78e2e324c3c183550f193ed646787c310e6308429985ac9f6710a47d8c4d70ad53ebe38b868b0f153eb61cc84010e5a0f027d5c8291f5323444674fa78d1a0d743c74fa586a202240a54fa38ad23e8626e84df004905d62e886c10376183a0b9c17300c205d27cfc7530f69191e030806704f11916322806b0c8d) (ReplayFast.packedGroup 6 0x1348718192a20f1c7c34285cb058a0b0c0c583350bba1e2c882c883116a231a881c11700d91f7645e87dca203153c03650ed824243b2453c8c5114e1bf287fc30700d91f5e45f87d68a830fdc2a050fd87ca122287dc54f21f3130c03650f78082010c1794a11869a0d4450850f58e4e22a645a88a90df9203e462880e8fa722f43e950f38e8a142443185fca1e3214c3e8c8bf0fa143be09190ed818601b2875c37305d543a6020804305dd439e2078774a1cb031403650e38fea1f1a870c5410f9701343e5886aa1bf437c3e4486990d2437e45688548fef22b43fb50dd93aa276403650db817601b21c6cfab07194366092806ca1af08941b650d583d20d1c18b50d384de1aec12d50cf8212044428550c785e60bac06b8117020543160e28192a17f1b0c21487b520e71c242b141f1a15215a433c84df09ba07d40f8802495cf07a40f58192941f22d443043118622132c54a4311a0e62b041888aed15ce2b2c3508a0f0f2e161456b8551068a14a47aa507386222bb434c8add0d3e2a9c3348ac1076224742b184dd078615f47bc4ae786222bb43508a0f0d3e2a9c3498ae70d322b74334891d09ae158c56087970b0a0ec456b834509363d3c7a184090789214643e8850a0a304940ef881b818e01b23d3c83110490c4640d8a0f0d462a9c8678aef0b0242fc46088d1119e0c443d386f706920ddc86247a78d2e2b9c35590c68623206c507869715ce433c57786a3154e160485f88c111a2233c46388b511521aac34e8add0e3e134456e85cb154e1e1448e84d709ba2b2c56083c30e860ec43d386fd1ef20c442af8e84911f227c447481b903623444609051217d206e0f483470f0a206c46790cf15de0dec18b831302521bdc83987a8a1a315442948f92a19f199484250cd87be182a865c8cf103643263c187a70dee0c4a863c78306ee1e9a862c7850cd2158c2b5856d025242fc18a90c39fe22302860c6d104c2095a85fc7850cf61e243c7871f068e2b7434e8a0ea17b031c26790bb80d609e285cd06b0cf142de0b98ceaa16b0d8c3cf50b3918a21d2858c8730b5d212e468884aa083173482050af8e821abc3d250ad83760962855c0b9014942a6339870d0ad1429e1e685fca14b05cc77250a382e63ae2850c6930f3d427604483b10885426620f845aa12b1f2c0264fa38cee07f40ff8fa2903321c440c50858ea61eba840c6090c9541e634a86e0a0a71aac3d248938d761b9a331c8930cc52b8e35b87ae8f871a5c21490788b9316143ce85558e06158a265c4cb0aaa42047b645558aaa421426583211eb60d541a88aed141e16142e44555a10a132c84a8aed0f022b8c0ff842f1fde159c2b583350ada160c38884d715822a9c1998acb0e421a2c1b9879111821f0c467855495c742545768ae308462a9c345891d1242411c84c8331066a42743e188c10f02414a84ecae308522ad4337891d1242411c84c833306e6425457687810996233c84e8acb213e421c577509f8ea21eba84ec8cf123a2484823909906660dcc84a8aed0996155684d855495c72474490904721320cc419a833306e642545768781210a132c2b3856b0ada160c38484d709ba2b045538acb0e421a2c3c888c10f86233c84d8aef0f5e1b0c35e8ab515c60fa41e68f88a1371e043a187a8a13319dc0fe8fa0a08f1c441488293208e15aa840d08106f21d4c577509789ba0092840c37921022bba3ddc7bb1185425684284cb123a16142b385650cd210bc2118703154e1e845608363141e02542be80891ae1424e24886d2a12307e433c508f90520e427f7c131085e3fbc84647ab8f061eaa846c1ff02620cc2845c06500d205c2844c3df02e9421e35987aaa10b132c841c1731dcd404e1c888c3118a20aa43dc6b920251efe3df887aa1031b143da455586fe2bba2a8c55100d21552838c7590a49132e0fc907109962bbc83fc37f1f3d41c68388acb09962bbc3618599156941c62658aef206f1d442f5c37f0f65132e2ce8ab50d8e132a291c68b20f9132e838903705160ccc2ce8ab50b362b2c19583350f06248448e859515ae04c409784d70ac641ac2b68585158219e457687210cf61e4446187bb1132148c23f848b09662b9c35584cb04ae09843694523923a248483583d9004a17ac7f3451d8a461c2428e50798d7219e281bd03720e541d62158427004940de2cd8acb206e0dcc490891d0b2a2b5c2148131025e135c560906b0ac615b42c2858315da2a9c390868b20ea41e4571907d8f061e2483dd04920ed17ae39b86910bd62b9c2658188a0f30f7c3aa860f049e122283bc7830e821abc3d350758f061afc35c8ae315ce1d0482c90490f11180e2e68602a0e716742cd8ab51f662b2a834c5d10d7e0f7c3aa860ea0bf107c82650398e422b023c9c68b0e421e4a448c3810f611ef63e188910cc5132e81c891d0996060c16481d10342412c3de8423154d1ef62658183123a07440d09069066a1ef4576867f20720b2482586ab0f0616043c788c10f86233c82f9071885240da834d03909960b240c1891d03a2068482581f30516248448e833120c702040979047885a0092212c425084200923dec91d0996060c0e882c9034240e482583630e621a743d0828b03e6158419844cb83f2132a2e4c6a10f3d132e3de859d20e22a9c3409069141e1aac3c190390352)) (q (ReplayFast.packedGroup 6 0x22f43db47cf917a1fea37ec8ab0df91f3645286fc883b210420e404d8f9e01323e3c7cd00991f163e3804c8f731f14026400b8f72002a412c8251062236c3d6503b8d52173481d50878f06421a189c78506250c563c2831486331e1418c47898f021e223c8c7810f211e3e3c0878e9f5f1e047d747ad8f061eb22eec5cb0bb9177e2e585de8bc3172c2f043578d1e0d5a8b3c03f22cd45662e99158a15700fc85551158ba244528aac4ad22a9452e34a914aa28f1a548a350d383de434a8b8c6c520fd40a60209028811f02fc047502f808a40ba833c6b320cd3b2e0e88ecaa03b00c480e40078062001a805c07520150f9602283e487d301141f443e3808a0f8a1f0c04507c10f9e02283e6834700cc0d14fe38b0e3f8a04ac02f012902460178090831317540c443a58ba60e92079c03101e503be01880ee8c1f17443074ffd80623ff2081c0410205029601f80a4812700bc0494097805e025a078c03101e103d601880f48be3173c2f845f58b9e17d2306c5d10c19182e2e8860a834300cc0d041a78066069a0d2c03303490efe01a83be877b00d41de43c3806a0f0a1e0c03507810f1601a83c486b31e041ac45f38b9e17ca2fbc5cf0bed45ae01f916aa21f1a4488751278d2e449a7d6c0351f591ede3db800aa2df01f433c4f1f9e3e3c643ae8f0c87430f942e983a10e25136e33a81ff03fa1c4c26cc4d909b600928b6c6af0bfd45ae05d847522cd45a638087070ee9459e03e80a4a2cb07e41be825aa2c700fc0218258a27317440dd9138a2c316742cd8bd2a2bf1cb431b8774841b1a240c8820ca19b1d2c35c85d10c6243328aec0450a39454e2ea8675034a08ca87ec7410e8631327cbc30722a53bde7cb8ef70bb23dda2f7c72d1fba17ba3bfc01d085643f23bec77d0dfe1dfa8adc12302f14566202840b074944062a69100a2af046408b8778a2ab1ae420f8484a2a70c1403651518e9a190c18287769d0315f41d88e80a29f39ac71881511b293a067068e81026a35928a5c6b9095a1b9a89ec6b9096e1b9a89ac6b90c8212c437050b39f5221fa461d0b3118540ce3c09032a25f1c0c2888778a25b172c43f880d0bba0a8c30882f50eed233e38f86850f171e043c5434ba25e00d4887834b224224521a5c34b224e44b48a587810d0a1c7c3c588c111a24484467834b227a449c896914b225e24241b483771e7a1d3489a513da25e448489e514b86a60cf446f513d8d762494898c747112144b6890874d069644bc2f5913103f244f43c08035221e245438f86850f16230446888cf224e44d4145912ca26b0dcc83b89190ba2452a898d121124917ae3a385eaa25f0a54893834b069e44c489783691a0d44c61a58295224e44bc1b4834f224e1aec01a910f0e9a224489a913113aa24c41bb8f3ca2630d3c01991311de23cf40c8837711bd45364098805913e201289ac34f0e46449c01a910f06e6452c89a834f0e4600cc342913110c23bc40c888f8a26300cc8988902a26b275489a88f4a2971aec318860d047e432a8a4cef11c020a7c791512f83f20a54893912ea28f00bc01a84bd08c945160bb8ceaa28704d4665513d805e00cc19a8353227a08dc46e51418d0a448a89fc6b90dc544f601880330e5e3faa89dcfab071d1e363c0878ca27318c43a49114a26f085433c51358d1a21844e251339bbe352c09a8e6ea2630644778512b8d7212cc37350cb8c621ad437150338f1640cc865484f913e213a891c37910c13aee01a8ebaa23734fc09a8e5ea22f370c6bc81591bb921863c0907b0f15200e0d482568697200c01a910f139e449c47f87010066446c491819106960dc46764803a22e448c89386bb10c218c44f28035221e273c02c800d009e200c13086e7225607e41be867904b611d4052512b91fe00cc49f83392256446c1b48ef0a2571cbc1b48e9a900723fc34486110b9644ac88d89230e4e0d2c2ee8883116a200c10681e703d224fc897c28b06fa44b61b8832aa2571d3434486110b961c1438a872f0ede1774491887f11060d2c46888b51112200c106865d03d224fc2f5837d14020bac3a081a90bfd448e89388ff006a443c4e78191224544a61b682c6a24f00bc019826f224b07bc119512392464486397911aa23f19c4373511d86d608da88dc03100660a0c18182c490c321840198cf310c200d488789cf1a16176468f51198d7212cc370511780b601640b74de18d7607e41be825e8f631adc3d8486190c21cbc4918995006a443c4e786bb0dc609bc47f834b032200c401980e906e2378288ac6b50c1921864308a0122271d1c5714861806a443c4e7886112ea1ae437084b3095a444c4ad8995076200d47be5113937a16344d6910d8b163f5a430c8610b22165c4de89ad207f1d2c2a2877490c31aec88689bd0d661b8424584bd12b6105c8898471109a22d4430903f0e9a1dd281fc5270a8a26b44ca8743207d444e1e391150eea182c2a29112a22b1d243a5911393ca0f344d6510d88ce168435d86e100b2017c88684c6a21f173c887488d911a22d4426511185160baa886c9bd095a25d424584232219443e39686370bdd44362c886b3005e00d4231910d215e1e944f287390ba218c435a860d0dc608ec33c510d8ada42c646788d12161221644f8884a2171abc2fe47c9915a1f240265109894e437e86f804ca1c7) (q (ReplayFast.packedGroup 6 0x20ac4148fc71f524322963c70f0e0e0bba962c7850de6198c41088d721911bce37986f92587415c960cfc906254afe03b92bd8182024295dc1d90349417682e8788a57341d494352b783b6068a95ac74d05d54ace39085710f194ac626b851ea55f21643b052ad94320d4c59e52ab8e321cec3b088b7115e22147d485db2553194482b52a7a20a176a252c6f70625127e08e82af0619012624f804909494a963ab860e89b3136428f52a38e8241dc836889ca5431c4428f529f90b2235294ec17b0325088611081a2997f32fc1508cf0a5371a143468a5aa5330d4c19e834f14094a5e01a802f08bd4a561a6838ea5270a2c7f35291823e03d20a7c089029d49d61459274a51f0de4843528d87123aa2945c0bd012d4a2635f81b90c1d4a1e35f8678a50b1ccc1b082850f3619ac198528381d20a92940c0e9159149fe38b878ca4fb0d748cdc721233549ee29485aca4f31a1c920527784fa0cdc18a527586fa07e419952738e761ea28e6cc2d239a2baa938c72b0ee949be35083630f3549363a6924ca4db06ec179526b816212a4878d0f1011549a6345878ea4cf035c08151978606465a932c8d911961eac3d486510dda1e22931cb0f091e2bfa930c6c320fd22ce19e88b2a49b1cbc926525f8e7648ba92ec06101dd48f6142923ca4b71afc3aa83df0c1549660c887270bb9465e1419196a4af1c843c652558e661e6a929c75311231b1444852518e561de2927c73d115149361818778a497195c3c8524983de08d2923c7350e2549160f78678a43b1a2c90e52438d0a1a3453a52418762178291fc19f058d48f60cf9002a4772a942478ab2a4730c8c3895233a4663b0a91bc3551d7148d61aa8ec31cde0c8475c5233864239ba918d0750cf1467639a919ca45f1e2482487a889b7136c198522d8eaa1c4a8f4c6bf23d148ae39a8fe8a4531d1c3d9522780e60092912c68d0f11488e3918721157d46d639191b4a44314ac285521f833e17c290ec68d1461486e1ad87230f19486638b87211851485e3e688c0a42b018c0338170a17304c409783292171484e03283be82ef048c2ad806502ed3e162828f84a4231efc45c520f80c2133a906c12b0629482e14282c2845708ac33c520986b647328d9c4d323653fb62ca8feca40f067c902c69d0bed480e19c81e9062d48063638678a3ff134c27851fd8e8614a48fdc7a91fb616b28fcc1f3065547de1428712a3eb1c84294878d118616b214bc84110b222a427a82970ec5437e86f84a2a3e70de43d451f18d0a1c7c3c4502b83e640aa8f7c51b0b6a11fa8f6c12100d944b6211912ca3d71fa40a551e987be11fa8f3c6bf0e061bfc1ef860b0eda146a8f2c7210e8614a48ebd1d70b59478e1ce83bca3c31d3c35ec6bd0f5d477e34683530f1547767e487a8a3b714b42d651d9906221528ebc87510e61eec7d4878923ab19443d251d3910a176a8e8c1731d85473e30883c70c1547360748148a397149c3af51c9a0921e2a8e3c1850341471642f88caa3871a9433c51c18f16430c18a485d8d0e14a439284d30ade0ec4278843d108e21728dfc589232146f6307860b03ae193a1eac06909ae3ecc1ea85430a3614748ddc0d7205146e62768e1ca36f03a46ff51b586b61e428d9c52b0a1146c634c87310f3146be1d88f729f07215c457463d88263e0a2f7c63d0bdd464e34c9192a35b1cac88384130ef146ae3dd88b0a35304942ad51a783c619228d2c7190c2a1d828d1c11d01e146867748ee10eba3aa28cfc61521db1a1c876519d833e0b02813d0271f39466e3468790a3330ec47bc51978e5e0b0a8cac0f90fba1ee28c9c7311fd1464634f8798a31f1d74284518d80f642aa8c5c07b014946263348798a30f035c09951858956107c23f51838d8a44c28c0c6c5213d45fe3628f9ea2fb176c278885f110d45ee2ba91798d161e228bbc69f0b0e1e628bac4290b0a158a8b9d0c3062d45b634f879aa2a71b0c84f512f818a05c2896c5830ac5442e0ec81a6a20f1cac3bb50fb83c21922879c71b0a661d7a876c3b10bb54356296875ea18f078432650c58e8e429e36187ae890319bc24050279e6a1d747c9501b8f6e1ee27f9c52b0ebd3f66393912c9f731e048834fa78f023f62573c5cf22a51dfe009877e91a3173487948c5898243ea45fd0f7218d22f60179026916b00bc80d48b38f023ee22f7c5cf0bdd22b63a290a6915701147f942118d1e0842452c5cd22d9227e384912e913b1734885489583be43b2444c02b15cd220e3c290d4910300ac862487d8f023e9a300c5cd0c010c5e3c283168bb7172c2ed45fd8b9a17f20c9c02b03250ed601683b4876700b41d9408b804e022a07cc03901f103ae01480ea813b00dc04e41ad807606b20d5c03b03550ede01683b6835f00ec0d743d1807a0f421e9c03d07a50f3e01e83ce8f531e0c3d445ff8b9a17fa3f2c8c50fc921c646288808f9b23443e6485791a222223f6c8d10fd920f644a88569077225441e400b915a002a41ac8ad10691f8645687e08fb322b43ec4831915a20ea3f5c8310fd5217e43e885e909321f442447f190fa1fc23f4c87d0fd1198e44f866290b7227c44e4859916a22ca408c8b51021210645a885a907f22d44414827904e2162419c827107d202e438880a8fff21c43ff47f990e21fe220ec8bf08391fee45f88328f6f) (ReplayFast.packedGroup 6 0x3bc16152eb82264baaa00c11b02f14ffe05e8178a7fb114c04853f98b9e174c9fc4cef805a00ac67750e382f6438a9fdc11d25b14fe622b83c2a7ef004c0288090a7eb0acc90f53f3a59609629f8cce319ce169c67053ef80c6018418653ed80d201ac18653eb86ee415633e9054a7d342dc38086a126954f9e08a816e9b3b01646ce53e5823603d29f1c31502921fa441153e19836184c61153df81a203ca9eec40927954f6e2e785d103c6192c034830ca43f173c2ea921ea7b33fc440653d7822e1c1c386851ea7ab347c9e9cd1b0eba33f28bec687076245f29e8cd0b09da346a9e7ccdd09da338a9e6c2770dcd4f2e2e785d307814f2606086e6a78f113420483bea78b184c68f53c384ea078c37150e98e0e1c3c8744dbb806236ea9e0c11d01e907960d881e4a77f173c2e88c1f185a184c61353bd91a63f1c18a53bb9b661dea9dcc5cf0ba64ede20583c0a5ff030497f53b58182131a873c7070e02104487353b38f9e1ee29d8c59b0b3a2f2290fc1db0349346607a8cc099ab335c66a829f1969331e6888d190a0a331a840c26f0dc540c634383a90832110a6ddc0d100ea41aa6d9c5cf0ba236b603480670c91367603180c3017a2b9a6ccc12b24ed272e06384cc93231cc43d047cb8d561cec82b45ed8e6a487a15ec039057a3612173c7cb0a79096e332866b04b50af601d8d9d007a36bc17382d71b4217b43978735122e36cc4c88407080236ec15e8dac93231cd4397803b1b3a00f46d7891f1b5a40c46dd82bd8eba272c4c88d9909da0af46bd49178232144c488c4050aad17b601d8d9d05ae3684173803d1b5e3ff46bd85ed1b66046428984050aae3eb4396876d1b5a0b2448b8dba8bdb3ff46bd803b1b3a0b5c6d082e7007a36bc48884ed1b5a10042f6491180763674488829f1b320b242f3872d1b761d744c845ed9ffa35ec173803d1b5e3eb41cc891f0bca17b46dd503183ae42024e5c75d0bb2272a48fc399078117b6173803b1b3a0b5c6d0875d1322247c276829f1b5a36642f683c0922f366414f85d9122d1466214848485cf365c08a803b1b3a00f46d78cb305c20b9c16f82d72062040c28b85190e254ebe0d282c903ba1832195c29103fa0caa9d6c5f703ba3fa29d5c6a3046d4cbe38c932ea63f14cc39d931f0b591b6636e86d90cf14d963ab85630ace137426f813126ca22fa9d4c67703fa425c2b153a78846160c2b350478e22411a9d2c67703fa07fc7d053a38186456a9d0c37920f94e7e7d4928f8b3a4a3a9cec59d0f494e6e20f84ad23d14e662118562a72f076c0d353958e5649ba9c9c6b50c621b829c8cfa9271f0de4939538d8d260d8492a538b8e9a0bb2375d1c90f491ba637586650dd14e2634a84bd0dc122b62e688aca0ff1adc83f5387822a040a9c2d1df20b641ba9c1c78923561d7a9c0c7510f653b5e2c58173098a126c76b537f8e5645da9bec3c7091611fa9bdc85711814de633787aea6ef232442d86cea6eb05cc76c50478ad610bc8235373832a4ce29b8c3df0eaa146a9b7c74d0fdd4db61bc9056a6d7188c3af536986f21eaa9b3c763115e3ea48f95365837200928dccf7d23723e4a9b1cfa9215d4d86214847ea6631a2417b81912661201e30986a920dd1f463e88806a6bf4cb43af535da0ae197418944e39022216445482a509c61d8a9adc76110b2226a837c68320dd4d66349934aa6af1d4c57153558d6e427a9a9c75d09e14d468f183bd0732146a7eec3c5081a3f729a7c1dd034d4d3620683c4a69716143cc5349879a419c2cb88d7109e11c29a3c75325c14d161b29000a68707a418953418c22098436850558d561cec311905520ad42662559098a67f0d54467533d82522072992d32511ad4cee1bc882f20ad4ce61428feb0582047407753378cfe0d543c75335833e1a74118533390e22262957d2af11a94cc62ee932d0ec14cbe31185daa65b21c445851d3a3a622da995c123225d4ca67d49056a64f0d243c7532590b61b42991c74d0606408a990c72306861e2a98fcfdb0f49487e34e921ea0ab4154367531d8ae21c843c4531b8636319a06cc0d90232040c28882dd09b10d2e321834b00d9036606c80db09b14c6606285bb02e113663b687670e2503f600f801901fa1362762c3e507c23b14943531781b60364389531580e602d4803809125964c4e20f86c725e94c463608256a61f02dc0b752dd82324b72986c0cd01d54c2e332866f08bd1196232866908b9112e22c844b0cf14c2608d80eea60f009c05887b8a60b1f443fd808b076e08042eb81a6a6071cd42fb448789da0e5c1d944818902121a405c7c7101609a2980c0c7099d4bfe22984cea5fb01ac0338552a5f7101c1f352f98cca19bc23052f78ea6429a97ac6a324894bce7f892f190520e3a977c6cd1f394bb626b851a876b184c1da52eb819e03ba82ec67f20b94ba633f8723069e1e2a973c28325694b963ab86c10376183222ac6690cee08c2223c6a10e661e82178c44708aa19e2174c2f10e160ba23f0c8550fc203e2971c0dd0e254b861418712830b06140d252df8bd2193a96ec51302054b6e27e8552a5b3034407742d985b20b3c38952d78bd20f0296ac44d07794b4e1f1862d09994b4603a80908fab1f443ea52cf851e009204ec07101394b363ff81aea59701cc05a80a4a1933ea47f890c8a593)))) (q (q (ReplayFast.packedGroup 6 0x538618b86f70cba415aa6fc2610dd15376342871f0bb9536e39d8717105620a43dd8fa925521e2aa6cc42f0049535e26e842d0ac553560fc8285036e06540c454d38d2a108c896870d0cf15346992873b0712532aa67c6b90909533634b81f30461532e31194c9a55e1f2a992c6ab0cfa1f2c3119324a1831b0497281bb0c2243027ddc8c10cba3eeaa63c1f31fa153160f786970cf1530e0ba92e52963101c1f0487b8d2e10a443d54a589ae44b2a50c6870cfa2de22e4c79f0cd217229add35b0da1524e8e49056a1f3130487c534384fa0cfc9a154098c4650221a5c64106954ae62e892b8a75307fc9d44003807a000a998c72726614b4e20192d2a3eb15c48fa51fd8b1a47f21d0c045074147fe39091fea8e319fca49541f8672507a9a4c73b28e103f602d80fc8de71acc9a446598cb21bca573c66715cd439620494a487f3010487243d187f20f42923c5cf248d51e62169478a7871a5c9e1531982364c62243c3f1090d469639e91a4a87b0774a585427822650f296fc1dd25bd508e2069426a53b06fc94e4d9d8cce3672997c67d265d5036333940ca5cf0c0c97348ad8d6222b2944c75725110276054809ca4fb15fc93e422183b2088290ec67f2439490e33f9242914b1d04452489d8e8222729a2c07328454bd608d92d8857b00dc15e491f8802247a903c735240d40be200902e9d9700cc765524986fe3f425b9c289294107c60f88c0f0cfe304c3408b730b0e07c4607867f182619f48d88c0a88934bd42248232a0c309bc9245003919a1e327ddcff10625261e37f8ae283e307c439cd357182907c6a6181f1066a0cec1aa834d1632304c55e94c5050a19ec4c28b7320061a1c0cf8c0a83e3530c7dd8b190e72418413e8abd084607c4a628c1283e30ddc32b865120c21bdc82b88d31f8e0c5c09486f121922304a61867b130e26143c6856d0d7607c2830c37725861cec3a08c112272303239ccfbb16320ddc5b986871816418455e827d25861ce439d87411822303431b910f0d6a48f6a24860aa0c32dcc3458c130d0e302c9a294c29f77530c328867b130a07cca638b730d161a1c6098c0b06c64e548308c110e76415c46d87c11f7648f455e54c7a986531c60986851816108c35d904aa98f530c0f9865106c64e5460890610e76415c46d87c1298a3eec55e54c58b0e111aa61ca4b0d1e2dcc3448c0b0d1a304c3989176a587194432b92c288a7114c37354c18826156a86cc1df21b152fe0f0864ea82b0474a0a54bd87f602cc3dc54bb8182025aa0ad415286552e636392caa96f00e408587c8a457068491581a284a307ec128916ea96b1ae437294b38cd21212a58c5e9034952be34b86e4a95b02fca3954ab8182114c96854a98cca19c411854a787360ef2a52c0350182113c0368017077d528e3a585249fff07847ff4081810201fc33c54a1850e0092a4fc6b9083e527634a8678a9373e84a4cc12f0049439608a90e48f631d443d854978d2a107c11e9154a3ff15ec8ff5495882e10f2a49c26523be416c36954918e5646faa47c7030e121de2a46c5d30ba21c34383851b2917100c1f1425d823605ba12ac25d0ce20952a44c62f25c9521e0ba8c96a90b05d463654838f3a1e7c39587330621379638187a093231a644c84de39bca13a46f1546da8da116aa40c1150206137c2b1445d88ba118434d891e9f5b41ac7d683990e260a44012547f919222142f0547da0a63f6e7ed85b0a8f702dc8c55479803a008426e81330ad151de38282eca8eb02f4a39c075200d51c638b86eaa8df16042bf8b72a8db1a8c8038464a8d71ad430548d1879a1854468453fa12a21ac29f5469877a51241cd847ea8cf1a442f8542987c250a41f252e381be4b8aa23c397288d05ee0bd81aa85e30bc40485465881e01b2a31c76b0ee2034aa30c40308f20f820b8c5a102e14ff606093fca8bf16dc0b8545d88221a7436d864ea8b711e405242398b6e048c2ad422f845e19ac11c52d780424b5aa2cc12321e1515e00c9006a8730494a1c5455881a0f02a29c40707c9514622b8090a89f04943b984130aad513605e8090a89702f480352478506491aa24c39908020ef23dac7510f69511e1f783cea88b078c03654438c6e1a443715441a62e040aa1fc2dd05ca1c4a05ac073016a0242a1ec0cf02050b2e16a82cb0e2550ee0ee9010a873078c186543781a25062a1ac00f002a01b2009c00d002601b2810d02101dd50ce06980eea8630fbc23484a0a85f0184032855aa85b0e6c1df5021a042034aa15c4b5220150a635f860ca3470abc8d1501d855e4072a13c5e9077d4b5e20692d687a30e5c2fd83d0a79b1a5c9e654258232499aa11c0b5200d43c601780bd00d9128e1fa80ad086e01c487884a288eb11d423d867890730fb41cb83cf07661fec41c47b58d861ed2a10c7170f15507e1bb81e92191111e1b28446a83b0e741e1423d847a092433c52df881a4b7a2f3c5e70591506e0bd803b0f8e1ffc0d55419823e03ba7fcc0651ff120ee0f181db0be1000e41d909500060f3aa0bc4cd098e1a542314fff818e3ffa96ac40925a9505615a93c0a8271ccc39881a4911708c411b80bf012121c6438888aa8230c0c9e0540f80f641aaa06c675046e4aec11a540b8606487aa04c61b182d501e019802f046d4aee2e785d52575501608f855aa807) (ReplayFast.packedGroup 6 0x319417c82fb04ce1974330901aabdf108c92984310d921a54af79091167d588635d9018ac3f0cf440e465f86ee1cec3c1865e8dfb207cb0f46598cb21bf445487a72c3f23549ae465f85ee09f419b961f09c6196632f8658ac3f0cdc17b8377105a0e3ab0ed5f1167d586e3559492a1231aec84856199eaa3d0cb0bc4ed1c01022e3468353292501c603880a90115531635d94c4ac2b1c0c2925613a92e452ab08c0ff2981583e8a5824522a9583619e833914dd582e3599492ac1304c4097906aac0f0204abb5605ac022c9ab01c52b1ea958062958ee0abff1b1480c55fdabde31c2afdc12b2af557e679993c11c3557de29581731dc157d63999176abe755a49ec8d98abe304ac73755ef867a1c6c2bf87d10f1957b67ad8da302be39023e8c12b06760dd446088cb119a3fc43f487c12b861f441c755bdab7a0cca3e8c39105f202bcabd920303da09a43e8808a914f0c9433c46f98df2229aaf5c62d0dc957a61ba8312aaf70dd418b541789ba137cabd8678a52f017c01a802f00b2505c94b55e7895a107c22f55df81ee577aaf2c4090789578e59e91f1166957861b194c6abbf0bd48114d33828234ca152c27d06ea0a928fcc36323f1576eaed85b2aab353042099558a48b1a849f49244abbb102c1e255db90b621e2a8ac035006617da2f8d5150be157662069350a3534fb48d455d783160a9a6f8c4d31be148862699220abab42ac0da9062aba707e435d826f22c6449c1be927504ae04c409781b520d6418ca6255d1830608caae7c42308c157363af84e90bb55716ae28232a6a743b41d89352ab9718b4972524f8b9a493aae4c52b1fe656bc27855c7810a052aae2c0852b8704ac0a544b988c212e423155c18ce61c4aadfc3ff0a7d56f60f98370ab772dcc389554f8e421e04269954e8df3197c37c8312a56315143a592b0ab731d3439783030ef50cbe199832f050a0dc2adbcebf06423acaadac3b1292956ce0748924ab631b1c24255af8c220e9c7f455ad87ee14faad5ca7b0c262a0aad4c7490c15569e08684f4ab4b05446da559f8d52567aad1c75f09c24cbaad0c61125c9567e30d9585070e1b42acec1292405566e02180450c1d566633b8232aa6b1aa4a9a55978e6a47daacac5010c05564e0948148ab231aa430d873d0bfd563e34e85f2ab1b0d541c7558b8cb61102ac4cb410bda2a4aac3c029005a13e2ac2c61b0e7a1d82924c1f3249155fe095957eab070fec088853eab030264239554f8b9a553aabfc37524ed554e09583752aa5034e06980f2a9cb0a34a72557d8852159aabdc1fb03ee0092abcc491292955de9718132aabb108caae55758d12176aab9c73d0bf955a617b9568aae30ec4646556f89ae1c4a7f9c71b1fe555b61b994e8901f1c6c407501b8cfa172c3c288850cc64cbc0f581ed075e0eac80d481390b6204aab5c6c7085219e2ab4c27d2505559e1d8932eaacb04a406a556383760baaab0c3750721557e3ab81bb05dd53ce97294f302e95576255955b8d8e11fa7f9c73f1fe55566033864eaaaf0b54a0a555589221b3a999c6ad0c4619f41d88491265e4ccc3675553a40655467f8908e9117067caa2801d1115553e3a288a8aa9b06a417a82ea9be314ac27a44e38e36138a6f7c40b077937b66f78ded1be1552e1ce9544889307bca9086a303de173c903819f089154862e7869d240e5484aa2554984ca0e422f8d3032a8617c2aa3c01d004204ca910c73f244112e625c83c0aa8b481c2f69543881a0ef291fc735247d55061d89522a02f1a5480b553f86be3f12a9ed3ef202954ee044868f041d39867308dd1026a3502793c52b18b538ae34786629b233644715815f1d6938c60a081431d6537be6f884eb09de3c9a152c72901d20d341524d959b2a38c40af8ee29bdb37b42748deeaa7336f46ee815f1af134be6a48d2102be34baa9bc1f3050a0d7c198502b86be40aa849c6ad212554d630d86d0aa674e948238330aa63326ca97cc850c2a3242a96c623192954ae9ef9517869a545aa94c74b0a3d1f563ea809caa4f40940485525911601d411b55238cfa188c99793330da154861cd8678aa3f02fc04b551d8cca19bc22d551b86fa4302750c39b078520ae4158ea0aa3303a46fb551781d2373aa8ac1990049209e0268827094139760328dcb80d205ba415cdcb02723972407c73f0a561d8a152c2a5071e203c41555138c463ca2a88c04507ba0092a87c52b1db953ee0ec94faaa1b4bac162550b89161192a84c1a92a0f095c12a86c72315541608c8102aa07191c998c0c302dd4c460dd9310a4db1d5c9364f2f8c2a4cc2794c61b190137c67978df109da3ca2a80c0e915d5425e199871325c604c484b50ab84ae42ac12f54ff836a0952a7ed3ad0c9a3fa27c1c73d0d52186c2ff8f830ec1075603381d501de0b12a7dc0b904f153e69d29047066553de145927509ae04c426e88bf036a0092a7ac73b0e86301284dc3790b36426aa01c6950d72107c8aa847f268a247c22f52b780ea02527f5c285280603447f592b70585500e14293390346019c0ed9402a9e7078c203864ea9e31a5c37354ef85060654a7254ed8376530c17982eb004253ae08b8102a9d306ec3ab92e505d6184417a8760a9cf1aec13786970dc608c4308818b29b953960fb81b50311538e46788c11fe23ea438f86852382)) (q (ReplayFast.packedGroup 6 0x49d41bc93df1c1557c61bc8cdaaa1f52eca8f86e690030994a0f88012a75497e3a887129dbb4adc6a54b91863e024caf883610b161c6c0b9925f1dba543c39d961d06f22e42b09d46f2c253b763ad855102e60c7c76e550f8eb657c4049836124be15440b9831f0b1658bc2be950f24a630fa92fc31f0b161c6c81b8fd72c3658b45158a3d0afa0de42ce925eac5b0c7c81b961b06f21c6c18f858b206e586c39d8173172258762be8ee4ac3705cc2c58c7928de3b92af8d61b01260db43ad817306f258b42a896052be204a4b0e960114b157c6af896058eb615440b99604ac5b05cc67592acac3b024c19a831f2406208c3d387e911b658b42cd9272ac375874b0d812901260cd418f9253167e29c45cc92030afa022441196338fd2570a76eca2b1dba2962b18c6930f3158b65c0857d0112570ab0ed2532589586e0b992532c3957c60b995f09dbb14ac2be8edcac071f041c755e382e62e042be812b1cd555a68618882a4bf28ac5378a710d16497a962c37506f22cfa91ac06500c20ef42ad8dec8be354542f84fe985561c4a6aac40908fd2866a37857d172d024e7e2809289c72e64632835715b5024e7f48a1906a23fa450c831f012655a43ad84e30aa22c9c2958a1915f202246aa928b1d61138e1bc831f246a2a4439d82f70eb2135c57c87832c5a0d5c59a85cf0e62572c3898b3704f6173483b84e311a948d63ac84d715f24ab492385d32c762cd27f4c33b2ad2197c049831f0eb63fa450596391456135c3ac92ad248e174cb1d8a669fd355a432f837701261d6c7f48d07200248d495685511eaa14ac61c962b18694ab626b8759072948d656a962b15a13fa6ab480930d2648d432f831f1fd149560198031058d48d632f831f24aa2a827f4c6bb1fd12b4e359841725890e5639992e081274ab4049831f15f22cf42bd9632812755a4956831f0e360ddc32f809315a61cec9568395145629bc535868b2c350e5639d8b910d1e0e52569c75b0e761c6c2a896032bc50e5639d84d70eb20e543558265264a022cb18924715b10e563d18c7101162184359931b21122f6a049d569255a0ddc39d831f0e36024c5158a6f0af61a2c8bc88612926230453486b31f5205d451e909b07be2962049d569255a1c6c18f873b06ee1d6c5c8868f012615447aa852b187a48d443088c9186e221497295cb0c2243b461a40938e360c7c39d837717221a3c32f84fd09ae1d64569963107623d0ca24934d078a0f0c7a58f5d00ca0fac204840b003a0e5401e862b0c2a024c7a78f5507a6356c29c8837260d58c6631808b10c21acc62ecc5d21122f5a569d2472b962b644308ad297232e5c8ef808b11821abc3598fa917222d8c0ba83df21362e02ab4d56924a658daab4d631063e494c59f8a71067255a456d963509ae1d64b1e556986721c6c9a1881f102255a2b1ecb990e660a0c923871318ca174cb1dc3b107863402b1cc5512c062962b1bc375167d58d63ad85512c0630fab18d62f255a58c42bd831f2c67162c7ac5631a4a631e2b17c31f24a62e623dbc6b50f6d58b659c900104ca4c9459a523d8f9642ccab34fe9a0021a4cb14879b1e861ccc1d88ad08f6f18b491e8fe885030a0413f87b70fe6064ab15c265264958a69a683c52c4f102437056138a563e42b06c35506762cf2afece1b1f2213b47bc52adac1a4ab2a0bc355069a2b6232cc7830cb11be63c28fc70df1445619d834d1521406e85494170ad11f463ab9114863f1f4438d831f2036270c7dbc52b02e61d6c2a88ee093871cec56382f7069a0de41c7882d105221647d4876120ee18449728c36863f57d418f87d106f2270a18fd2530eb61f442a8831f1f6e05ccb008ac7187a0bdc1a795f7a9b656327dbc75b0aa230fc56d852b05ee3cc49f790051dc10c7e7db875b0fa2154438d89c30e7605ccafb960102e630f41aa8ceb1d863ae41af831f293e578a4e1d2530eb6270a7dbc7d1203657dc2188fb70f96584cafe8b38ac27584cb078d089f6f57dc36381732c4e58a480c85cf0e1a3edab14c73b0eb6154438d96012bc5589e46987bb11aa2164363871b0d2a12b48a586e104de18447f99234abef05cc9d88ee6abc730e461e8a590d56022a91acc3d23be296280dd2530eb61f444e1c5512bee30fa4dfc5cf0e621fba3e8c4d708461f442c385628fa326fc26b84230862406caf1837902e615ac09493df0fa248d44e156258d5619fca4947d18fa22cf432f8ad88fa31c6c2bf87d12bdd578e80d89bf09ae108c3ac92471f6e0de40b9871b0ad604a491a8c7118c648cca688eb89f6f05cc21184310e360de42b1856d0fa2578caf78fb71dce33ac2ce931317bd1f464608fa90f961f4459c5623867a538aa42c623265e13a43af49c393862b6294ac2f72529406e4df84230d2a521480d5329a65223029ccc4d7273157be2bf959f86aa1e32a42d09106fa0de4684501b82e6406c1b68fb7246e2cf280dcceb2c413ede0b9836d06763ae24dfd25309ae108c0b989bf0b0e15a4afa8adb27be270e0748dde937f494c0b984d70eb21c6c63c8ceb0afe0d543c688c9118e216c42c95ef18e619fc4df8fb706e6567c93a81f918da521409881bb0d820f7c85549bf98f219fc2bf871b06aa1e3446687c111823fc446481731d7226fc4e18b3f06d60dd409591c1248e56341c883170502) (q (ReplayFast.packedGroup 6 0x586ab43c4bd0dcd2aa62be857f15515a162bf857d17155a0e3999190ace701a4b3956818e6646faa0ec84110b25072b36d66d23e159fe34c9514acfb161c9cc549587625252b3dc1b704ad59e62748e0ea65b18548cf932d21e559b630a966cacef135c2148fd726e216d48f45495891e5252b3acc81150617b4572567380c21322b38d2b70112357ab37c6ad092e1b3ab36d1ab21e559ae3089192ac9f1d54b27566984de52bab33c399077d59962968c06a1031a5c35d9080acc71aac36756618ba21b0480c55eb8d6a57aa7dbc8b1115e1eec7d48fb6a6832d7c7eb8b70a4631ae491853358bda4d0499a543d830650f2b2fc1291fa55976399879ca6d71c649b5565b8ae616b25b2c49709362d92b2cc49b1535446634b84290d7212cc895911908fe09d480856578e321a1c2ee45c98b0a1722b2ac09904b1594e30d88ac916b409445a5651861e0d9ab27c3df0a4946262b285670e064622b26c6b30b2e1eb2b25c1ef04b15926334866f0dc547ae8f588228447551c1f142138426088c33c56478276352a849c68121261b44308861b0bda31fc92d8be6ac8b1b4436794bd0ebd590e25e85c2ac8315b47eb857d16d90ee634d842507720092b1fc2bf25d6147ab1ec7550a3d0ee61dc845aa83b1c6ca0e517386922864095917289c7138c84f563b8b16158a2f8c7350be158e60448d52ac6f4b0ca4956358c0a1492b17c0e3057d58763639244a45b1744916561b8aaa1e62a42c71b2909584e18990c3a1861e429afc71b07624d7a94bc695252d282e35a8a0aa52f00d401795e7252d5446a88860e9be31c6c6f852178b96485c8f8560d87b20e92b05c56d0ad152a635586b317b548b626b922ca2db108c2c3855522d94f0e0ed94a92785581646a87acac03007c09955f98112578e0748d28ab931a4c39887b6ab47135c2b595a301a956be05a8232ab47108c2c5535f8c464d7c9974293a7be03cc149832c9c571e140f484171c55467e38d919eaa77186c2fe54e78e76414aa01c4ad2805537e2c38fd6a9b317443228d1ea83b134cae453f380ea51329ecc6b302560dec2ce93bd0f590c6613e81e903220c649ec82a6a73b02241d88689110a211c40290ed088a54ec308848b29bd13de29584d30e36210442c84f72b5e3fca8eec37b1fbe166c8ee535d89ae4a4a967c08102654b16095837b277a415a954c6230b961cec3c1871b11ae235444288592b4622a28e7cecb05d1466e1a395692335429638d85390ec604240b34a198afe286281bc69704654036388828f085a15aa7dbd2a90f113ec6a6b94d90ac52e467d48ff126b92cd617581a9155d2c9e0da90aa95a31acc9ce4aaf8c2a2292550c6970469180e357860294330d243c64a0b8e7e14ac2698a0f10b214248e78ff28463231c8f84197816e0292049c231032e024c18fc3631f890a965058aa084630c7c2c58a192149065e11881972c0908c60cb8231054a0bdc118cb271f6e2b1a0cbc759164e08c454882f7063e2be426b80930e3607bc9298ad118ba2cf435093e92ad62c245578197167240049998b34955f08c4049871b063e2be492984d7164e2a4417b8ad118ba2cf49f481ef0d4255ac5848759155e2ce42628b9098bb15ec8bc4ad1967e1cec46388c110b23ea43b0861125ca2cdc962907684630cec92992c524a61d6426b8c5d01264fa4350941d164e0c7c0f7956b04622abc2628ad105ee197c6398be1172303a42488e13282a3cb2568cadb15aa282c35587cb0d02235c42d81730da640343674aaf81264fa435081ef2ad62c9c18f875b0d7609bc893924522c610b4217828f0e261e543988fb10dce1b8c568841105ee131c03093ef155d2b462be919915a10a3e14692ce8463024c9f486a103de55aca0e8b27063e539c0cbd3e90d4207bcab586bb04de49148b18231046a065c16493f2832f4fa43508731032e1c4c1478b9098bb2c9c1b592531a0e50745938093063e07bc81b869d2ad63174a73c4c51e9e282c32f8be1092231caa0ecb27063e2e6432f8aa098bb1a740f786bb04de1b9c37182350c724ed261acea1283a15aa593c093246a024c18f8b2706be05cc2c590a32c3a0d545cb4b278eb6494c18f858b29ce583462e85512bf215f47c8852b187a30fc5938c3506ee538c09495e2abf31d6c2a8858b1702584c5cb4c5d863e162c7eb94e724a61c6cafc831f0afa162c962947907863de41d88c5cabf32e645c78b9715f22d8c39d868506ee582aa73c31f0b16024ca3c9544a45f0ddc40e50378e360c7c04994e70eb2135c9628f3d18ba0ec47a19449269a0f14205852105a640da62ec71b18c631942bd868b0e7648bc83e859d18b9539e5cc8b8f172e2be439d88cf0d0a0ddca4988c90d5622145c981ef29cd48d639986a106ca1e6a81bcf551eba1d747914fb1a69a0f1420486e4972319dc216842f280e0092557c0f52469270e9c0909f0642138e3378fb08127024c3ad84e30aa22e4438d81732c02270c61f409381262e448b8836694172b542488aae89c7024c5c8836706e20c7c26b8759137e138c5158a0b14ce15f417b80e9076257e43ca92930ba60f0c68544e381262e441b8836709ae138c3ca90b72525138e5c8809306ce0dc43ac84d7137e0c7c81b84e32c3602242be8d732c5b025495b80790ad1586e0498b9106ce0c7c55080e906fa) (ReplayFast.packedGroup 6 0x2d2c5a39253191a0dec095872f1912307439d89cd13a21c1437f8be70d66167442287ad11ae235446c88db111e21643f887c106764294b5c839102d2059c17a82f9015603dcaaf82ef18fe06a4ac885ff0c3e202a5a5c7330e6a1c0c8968ba116962d34094856b2a6e10bc53c809516a302246ba4b4d8e661cd43978c8924a6323460e8b3711a61f94381912d174215f47d2953f14f12d2e39987350e5e32249298c8d183a2cdc46987e511aa216446b885b0e0644b45d0857d0e2a1c042cd859d188a2f9c7d99677025231fc3578fa514f20d7c43d8c850c8a186cac2909307123d7259bc3790e7649cc56890770b362f9c63f96771889217646b88d5110a216442e4b1d8cfa188c58e4b2b8e764abca734b1d8da2548c44d84e910b24daa586d40927c12a4e6158c2f0c46307250ec61b0c26322235bc6370dd1081610284428bdf16148d844f7852e2d3c27b86930bde2cdc35b8b4d12731cac9a546b7852e2d3c27b86930d6e2d4432989390f321e7c399833520a22a4a49cc5ef166e0a5c2c28b4e90bb1ceca4244f79696217457e84f70bde2cdc14b8b4f163a1614a3c91b116820f0c8cc485d89ee1adc5a885ef166e194c14b8b4f163a52445a6873b29ce2354a528b2b09a614acb3544f78bde2cdc35b8b510ca60a5c5a78b1d0afa2bf434f9491294a2d34595871b0e7614aca7388d711aa221442c875f290a18445a0873109ee03a4ac496ba8bdf0a5c5a7885d0e5645dc2f7485d969a2c742b986b716a21cec58e85330ca61ec61bc91fa8bdf2bf42d086b716a2194c14b8b4f163a24d449c87b10a4e14cc2948b4d16561cac3a5885d251e0de458687ab0d8e1aac5a586932d5617bc3bc91351fba0c1c7cb8ecd205a44f242ecb1d0f6214cc5a6852916561d2c14b8b4f0e5615bc35b8b510ca623643df85af1fda126c5868b4b1f661a4c35c8d1d2c0d1ec658e856f0ca616b443b887310823ea435b8b510ca62c741bc87a90f5649cc37a86ed0d562d3427896ab16951ade35b8b2b163a1ec459b85290ca621742a88f9290bb1ec459b86b716560a5c5a78b1d126a24e4395937f0e8e2bf48538b0d082e123c42e8b410d8a05cc2f78933898a3b6a3d8c29726f22d3a35bc297169e4de48a987510ca60a5c5a78b372cfa2b8c57e84c51696126c9ba4653852e2d3c3298b370d6e2d442cd859d16565a7c58646b78ca64de459b4297ad422cdc14b86538b26163c2ca96c0852f2c74b508b370ae21c843c0931f0d6e0dcc4998b510f622cac2698529126e21dc43a88410f7613c43c4922523e25a941d38653143a2d045a692070e7e0a5c549493386f21ade35b8f6c8f63454c3d88b0d092e2d2a35bd31f2d422cdc4998b5121a22c3424b86b716954346b508b37163a454c8538b2b0e8e4342499cb1d2d422cdc4998afd23ae2d34b5288c11f52421c3d58b0d0d56583c5a5531f963a5a8459b85710e4216bc43a87bb0f125a94328867f169a2d2c98f8b510d6f1adc84f96c71655475e2b887210a661cec8eb56c7ad422cdc58e91f58b1e0d548fa56c5a092567ab50c93315fa5a84595925316a2166c58e85832d8715fc7cc56a192665a82b60cb0d16a2454c595518780f6461ab5fc6ab0b361d0c3d2527b88fe446620283e4926f163c93d4933963a31744608fa906aa24cc586928f24a62d42499cb1d18ba23343e088cb0fd223047d488c9110a15ec21896bf12662cac84d92f716a124ce59b846708622c7449b89331fae3ecc1ea91190252551c1de8149029603a40738089010e2a4c50e954516820ec487692790392454c7668f7516a216e41ff83791ee60e443669108ad7f1e1c58e85a10b163f5c595858f23e95af603d8132ad775adc50e505185ee5ae22f7c6910c6e510c8af85ef0dc241443bb56b986f244ec93956b78d5609941a8933aad6b167484356b38d1616043c7544588225112b58c2f70e3a1d82b57c57d23315ab6074857d1c355aae1d383b1221e2d02829c58d0e86414ab54c4af07c95a9e39d87a4a4b3184492c56a58ae21c8498e91f1244a19fc5a08a1d169618dc90d9588ad4707dcab5566b8e36210442c84f126d61d7c1d3966b1681446688c96a1a94a2bf288cc545169a5a849aa8b510e7616d42db8b1d0e36151c49a8585169e1a2c1aa83791d72524c1b686a70d664f3488c8b0cad4315145a68b1d294a2bf45a5856d0b0a1a0438d8b4f0f1223047d4918116a20de43e555d781d2575ab4fc4d722e9438e0df90e2ad3b0894a56569b8e561e62b4ccf191bd613b478956979d9a3b842768ddea3a7469430a91d29057046c00340f1812a025c95b951f2516006403080f110555a56a528a64ad2718442f941ff812a4adc0ff8330a40307e4900558bab161b3ab48d4dd220a47c2ad7c6bb03de09bcad78258ad0f1a54b4353c384ea4f0aa6cc5cf29b128663908a18a4831c9492054cf8966533a07ec05301f957ae34895eaac9b1d0cb265297a28e4a5aacbc5cf2b2d49e639292788c071d043014c5d8e423172af3c6952bcd43b639290eca4b31a2492c536585164d9214bc71d052d3eb60228faca83700aca0d568f80c6193ab46cee31bba050c6a453798b0a41cc3cc961b0dfe4de2839c6650cd241cc3d744498d7609bc2244f9f8f663e7c37f86650f355a2e25e846108ca4be4210945527115a26211869f0b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x3df415d906711aa283c3a1872f0e6a1c1428680f729e6557a425c6ab0cfa0ec424884172af2210c7d4884b215e11c464a8f7d878e05d2305c6ab02ca1cd439787330e061bfc9b488d711a622143dd8c7d1faa44b42b691f117660ec487686110c26182c64a4c7d82ca1cbc3998fbd17f10c6e15d81650e6a1cbc37f831b1f82232446088851f5242bc6478fdd175a0ec4876861118fa2fcc305c6bf0c16247c7be4c7d9f8223047d48c7c9fbb1c0c8964fc18e5e1ccc64d81651f7b15fc8f84c7da51e0aea18dc1650e5e1ccc64d8685057631bc98e88c11f520c6c5f9908718f70de415d431b8e5e31bc15d87a30e66326c0b28685263a23047d490af063615c460b91e518a1305e35f84290e6a1cbc38186ff07be47a49b8840f23793006308861324b632525f3c6bf0e6a1cbc38186ff26e20f7c2a191bc977b1aac3d54b9b8c2622b25a4c0c709912d1e832957896831ccc38189fe85770aec37f889093ff162c7ea42bb8e5e0aec5ad8c9d13fe1cbc6188733194215fc0b291f11192216c0b983551d720d7c54588070c3e325a4ffc72f18621ccc65082bb16b61c0c4ff857f08461bfc2c194a51fca0d547ac8ee505620c84a40902293ff1cbc6188165176a0ec43998ca10af60aec5ad8c9d0cfa27fc4fd87030dfe31744648885108e43b4abc86110c262fec64b84290d7e182c30683db0ad604c40dc949a965315ec87691050f210aee3978733194230c40b2833d06ea233c464888505762c6c5da966103d62a2a58dd5a121d90aee3978c9d0e6632840b2833d119e232446587e910b62214618867d0e6a1c5464b86450c261aa440386d129ba176c7ae90ed151609840c582bb176a07bc70f86a309de57124e6cfc70f76492c18b41eba4fa04acab441658e5e059439a81eb24a6322a0f5c72f02ca1cd458d8b45139a1c5430f8fc518fa0d7c3a086af03d629da58dc73502ca1cbc60d89cd06ee3f74947909b20ee2f94621908918f9274e1aa949282cb059439a89d324a6307a585c8c710b22324447873d0e2a1c1437f85ff2a9a1d824e9c73b0e6a27340b287150e02274c58d8377067a2c2ca1088612926230460b86b31f5205d45de909b07be3002585c67f0d161a3460c8b752c4229324ebc6bb202d274e39d8735139a059438a861f1f8a305c1af86af149a07ae1bc808a82cb05944e681eb168e024a0f5c9cd03d61c54af7461f86fa3f14158832e83d7187c0b2873b03d61c5438288c710b20df4a744883aada1ea230fc7030e6a27340f581650c3e44b44e68c5d0e6a286457d461fa5ca184439d87150e0a231c46088591f5253a47f9837320ae1974359861f211245cc594461fa2e62c2a0b2c16523c207aa301c4230ad50ca619490b92a4a065483141658c0607ac39a8373139a1c54382857f2b3e0d5446088cd0fda1f041c8958d04c20bd436081bb2abe0df407b8b49025645cc0b281e72ca9180e0f589cd0e6a1c542bf959f119a1f0430182f5065d180e1aa958d07260dd41308b4903f24c42197c7050dfe558a14bc03d0076180a0f5d25303d60a5c39a8c81168227343978c870c8a186c38a87050dfe15fc1aa89d11eba06a415882ea83d727342bf873516820a5c4e989d71902273438a959f11961fa41978b492b3e23343e088cb0fd223047f888c710b2232442d888f06aa0dd4ae1812b2b1a0c5c1c8888305f20bec32b865d03d602bc30f432f8e6a275437f870521ee1ccc38081f920563f041978a7b05620ae409482ed29ca035c7d28ba3084a2d3634a909096831c5439a89cd052e0df41b9838113ae274c5a483490afe567c09591731192231c46588cd0cae19740f481eb111e216c42c87e90f82570c0a4958d0722043417c80af1902187e39e8be71016187c29b875e852f2d041b989cd0e2a0df45a68fbd052d2d362bf96c520ed2d2e2c18fe496831cec4e68b4b01261cd439987150e0a0de47f68b4103f240ac7e0832f066a04a45a688c111963ea43f487cb20ee415c63d8a730d4e15fc0fc94d31f4a2e6a5a6c57f0f192d0638a8701168215fc83e867f0d161a345a18afb0d762d327f6c9cd1f7b3ef47eec8d30f7628627dec73b0e2a415c32e917299131c1425986b90a323ecc1ec807b01ae04cc012832b03fa0ae40c44b4ba4a614cc4e685710e6a1c545a5873d166e322464386bb0a6627342b887351f7a2d241be92751f8a40ac094833514f64acc46388cb10b21efc3f490f30b663e94308848b20f22e8a7dec533139a15c419e92b3118e232c46688590f7e1f0487986110b66122c37482612ac132264e685330e7a15c460ec5950f612e8634a869714592d3680c8a1a96971cd464089cd168f16548eb4b378e7a19fc30d938293a319fcac8937b0f11273639a8733139a494c64649cd8e6a1cbc3998c890e7630744e680930b2a3ef45a3837b0f52235446c88590f7e43cc30892e518fe186c64286bb1912024c2ca873b0a661ec42d8856f091641e45d0450b8e2a1bfc50788590a16577c3b149cd8e062d3421485630ada1ccc39a8b4b168e494c646837b02561cbc6448c1d0e7627344e887150e0a1c0419d8b3711ae235446988db111e216c50788591f8e1f943e08fdf062e05241c78a790cae19740f580e705ea0be4a628c8517ce31fc844955f188a03dc2cd922097cf564430d81ab0f9e59125a6c7330e6a) (ReplayFast.packedGroup 6 0xc6c342872f13fe30c42bf87150f2223244238885057610c41d8927903162a245458b1ba73a02247fd4a8983e62a22252c7ab0f521974252412d86360cf44ff81650d0a1cbc38a8703025a31dc608837710c2538c634812925ca18445948603172904b618d833d02ca04b41bb823b8256538a096c2bb0d7627fc39a872f0e021bfc0968bb50d2a12f4211858327125a1c80b845b03c208ec48f840d0c1e192a096c72f13fe30c415d86bb06360cf40b286850e2a15ec1d88b290f2218444648847025a19840f4843d1516122cb34412d8e2a059439789ff18620c6c342833d165215ec3c888c9110a49e40e488c11fe2231c42083b106ea27f44fc82bb052a584c18b86fb09f2221493c8847273a04b409a903105012a2634b953706be54924ffc98705750c6e399872f05760c6c4c38ca093bb0e9caf349d38e063f52421c64b0dd11b4e26989fe86371cbc399884317f216743698b5906f60aec18d87012c422a247ef87a711b6421a421c72f0e661c0418d931315121b4c5ac8fdf0e5e1ccc15d831b095a0594380931315121a2420f86950da62d6438a8821104622143f488430c22176c1d395e708b602142b6812b068a052a421c7a711b60dec972907719290c6e39787330da62d6418d8c2f0576059439a870117660ec442189d317f227742cd859518ae31d421494cf07aa531405a83c515120d14044836d1aa52776397873302ca30bc18d8bb31086274c5fc86d316b20aec3808429298a2a244ee8c950e821abc42249ff8a5213c24eec72f0e6605946178bb313ba221458d49dd8e5e1ccc38082bb02ca30bc18d8bb31086274c5fc8429298a2a243698b590e06208419c957b025215aa4e9c6870f06172c35984170b3a1ef4331887f11ae43b43d686110e824b9464a48438e661cbc7e086d386f21ccc397831b0f0630bc15d81650b961cd438087e717660ec4343857d13a627fc4ee8bf90d66105c3de88430886022436949dd8e661cbc5d982bb0e061c0443d842915120d4404494cf13ba02d46b049ff976630bc2be89e182e6162c77249dd8852533c2b580b5064235624e9cbb30b3a166c2ca8bf918ae31d443d8fb307aa2a2495b83c506a202246a983211ab91f9e0fc82bb0c4f1aec380901686371ccc3978c2f05760594380831b16b2189c369d5d31511189e93a81290cc2195c0f386bb202e2ecc1a883b10afa02240a5844308ab211c3f3431b8e020aec399872f03d22a24a62842f04de588434b86bb03ce1cd418d82b92b5e08cc04881b103760194060864b295d0c6e399872f0576079c0f48a890e021a5ca628c2f02ca58845d983b104de198432b8455046a062c0429241110e21242be844285770aec397831b18521aac63d862716421b4c3a0861f18451b4e39781650e6630bc342871513a5189e63d82bb0e5e0c6c61486ab02ca1ccc61786850e2a0cf446788612926230461194f51f5242243d5859d1785182e1a4812b29261bdc8e0431b86360aec39787031fda189c896860b0b2a2f72305c2bb0636166c4ee82bb0da61aac0b2860b06361c0c31384230ac615b48f888c910b6223c442912d08623fb4342872f0e2a30ec60b8c690c2641742ed86cf113a02cca2391d92861277615d859506351b4e18d87030c4e44b415d872f0b2a31ba313cfed06360aec39787330c4e16842c686d318a244345f946d38c16189c39787330b4215c47f68b411dae2daa313cfed0e5e1ccc381862713fe2f72313cfed02ca182c342872f0e2a419483c862718fa2dac46483b1110a176c308861325ca2fb2329c49d088a02bc36946278576419483c86ab09fa059430586850e5e1c543818fd52cee15b48f888c9118e2304442884710823ea4329905720fa1bd45d389e113ba0ec487684f109f2189c312810f0a7e127404384448ca7059430587031faa15b48f888c9110a4194b3b842920f213f418d82bb0e5e0dcc36390930ca6184c876837b1ef9194e1bd8652a1271cd4399870103f240ac8e150799fda0594305868505761cbc38a8bf3175a59dc2bd93a1191d419618d82bb0e5e41942cd8c50a0cb182c0b2872f20ca3174464888521da1844309907925ca312a83cc31b0b360aea832c31b05761cbc2cd8b889fdb0aec2ce831a90970ddca71460b86360aec39787331936182c63a884b0b3a2fe2425c72f0e661c0c0b2912d1766212c2cd8c569f830ddc5ac4c01811235a2425c4290d5619f4600967721da325443f883f10ae226c44e86cf078e122caad460b8b2a0aea18dc73310961cbc3058c7506360aec7e08bf9092e15cc858928e9f831ccc425872f0c1631d415d831b1f82315c3a185290f6315cc3d84fc18e5e1ccc0b28735182e30043228f9c973714a462b484b82ca3ef415d831b0d5623047d48c7b0f55182e15d831b0d56059433e872f0e2a182c233884b17362d1c7e088cf0dd623043a08fa90f560dcc7f68ba70e5e0dec30f8f7c9fdb1cbc38286ff294a53b46254fc182ca182c5a38b9b0d561cbc2bf834906ba47c47be88c11f521eac1b9902b146652945304b478cfa15ec1d88b4718b93df659794a516012e6e305816520ce234c3dd8fbc90971cbc3998703109615f48968bb290970aec18d860b02ca1cbc399884b1766529462b906711ae223c7be8b9b19293df615d831b0c161cbc399816510962ecca528c5709a6)) (q (ReplayFast.packedGroup 6 0x1ccc38a87050e061bfc2be88890c2a0f248d28aaf0ebe573417a81a909d21a2417785df25d6062c15f835f06422d2c51a488991aa039418d812d012615f442e86d30e762224468816d86fa05b2468c7330c3e3132444c733294a187c5d4485d8ada1b4c14b873310ba2c0c441c6d3052e1ccc072831b025a024c39d81650e061bfc7ea94a516262cc43598ad10a56134c46888d514162d3a42ec6d3052e1ccc0b280e5025a15b439d87031faa2c4c56887b191ae22148cf90ed0c220aea2fcc85d29cd12a6342873b0c2a42bc46b88d511a6221442c87bb093357348f843c9a15e220c46a429781ca1cec0b2833b0b56039439d812d0e061ccc18d80930f62283c14b8175078e46cc41f816525ca184487681bb10b20ddc38a870524e61d843af88d305ea0be417d85371f8e557c1e48b8b2cc22d2cace8a6287931844b3b94a501fe2db41e4867d20aa12642ee941b1e110f264ad895d12b201142fc8baf0c6a43e480880a70f8e1f243ff8855035e12a4783429791120394096831b01260cec3d888590e2a1cec0b286150ebe149c8228aaf234a070c35785fd1fe620fc8cf829706ee1ea44698fc70791265eabd9203132e0c521e4c3c702ca039430a8733052a1c543818993171626ac5a5955d02522f4cabd9203062a0f244cbc65703da0a042ee49938e061bfc28d488981ca1cec39983770f52234c7e38703025a0cec3d88859107e05944c98ba91112197435983172cbe2fba4c9c73301ca1cec1bb87a911a63f1c381831b025a024c3d8885902ca1cd438094a516963134094852b1fe6480c29d952f2c422a02444c9e313ce43b4ab386290c561cec3d488d90fe2234c3f28fc7267604ac7ef857d029602bc852880a9107216482280e502ca1c1437f8aaf2a9a46923d8c37711aa49ca285c5270916171a13fc429299d05b6072852b09a6142a096c0e50e7605940b6812d0b5605b419e812d82da04b418d8b1906aa09fa2d5c8cf11823ea42d5427f81ca0594342873b0e2a1c1446786eb118e230435788591f52220cb50416d825a1ccc591816d0e6603941bd8a550e761ea44698fc71fbd05b6399812d16460dec0728993132e1cec0b287350e5e0a5438a820102da30ac54994e70cfa14ec99294cb20aa235c469811107f6072c05988851f8e1f1c2ee87f911120e24440827f062505b639980e5025a2c8c1bd873b02ca05b40dd87b1184a4114357960482db07bc39980e5025a2c8c1378701298a1aec34b837b0e761c5438286ff04b202648b586e524e6184446a88d910b21fc43b082f505de03dc095816c8f6306a40dd8aaf184904b6369812d11ae223c07281650e661c1437f8fc50c3e0df41588b3518491b4e09688d30f764cfc0b2431b9f7e0c6a29dc73b29ce4a7c9b5431b82ca04b418d88d30f7615e48f8431b863604b446c87f111aa216446b873316460dec399888f01ca059438286ff0a76309455791a503520bd417780f70256059a29dc7331326265c072873b0e2a1c142fc92e5037618443b0875f05f60bd417c853b0a5a557c60380f7211205ac7848bc501364ecc0d7431b81ca1cec29987b085774b9427b412da71e0396096831b01ca3f2c15d45ab86ee1ea215dc0e5025a165418d812d01ca05942bc91f111823ea4857872f0da60aec27b85ab165d0aee18d812d0af2168415d87330e021aec0fc81731dca405c2c546d38e8647ca2d5d089251e2c4227cc59509ab0ddc252420fa0921eaa072c9ff0e5e0c6c09681650d0a30c410788c9108e15c426a8bfb292a2ed415d80e515161c04b1044d5841e232444282bb13fe1cbc0728a8b0636059434287150e021354a4f84ad0d721a5c370914b0c22085c4ee85da89ab0aec35c89ff0e5e03945458697025a0c6c61885710b42059439a8733176a0ec4b14858b1ef1083e4ff872f025a0c6c61881650d0a4c72072c12d06361cbc4ff8c3102ca1a1498e820f13fe1cbc0728bb50e06180a107c20f074e232c3f487bf057627fc39780e5176a1a54096831b186215c4094842306ba05240a584ed010a579c22f8bfb0916164c2d5420f8e5e27fc38a8c31025a0c6c2b888c9110a059434285db0c22232c3df80e5176a0aec34a86bb0dc2122c25685af0b262fea072c72f13fe30c40b283b1086204b418d85710b421a14399871518ba23244638847108252543698bfb221a3162005c445041e0ff405984a72212215400584d501ca13e2102c66104092c6e05f92d0948704a42b447e787be593c8f49289020241d2096c31b168204b439787150fce2c8459d95ef11823ea41bc928f213641dc5888b2f2cee13da3f3c7e706362d040b286850e5e1c541aa8581119e23047d48a4318220de4947909b20fa2f0c60296771845290e18d816506aa233c4648847110a1f9c2c084310d0a0aec3978715076249e40c58a8914862c6c5364a4385761f9c218831b02ca2d041aa88cf1192221493c818b15121c5434283b111961fa44608fa9108e160439787031486022422184150ad629fe094814a94870de4947909b20fa290c530967714fd1f9e18d8b4102ca1a1439787150fce2e545bd857f2bde23047d48379251e426c83e8b6b171259dc5d34b41825a27fc0b2831b0d0a0aec39787150e0630c463b8b5b06aa15fc3c888cb0fd22d045da8695097a108c2c18b4b08c204a4ae34b4182ca) (q (ReplayFast.packedGroup 6 0x101c0dd86b501fe0404036951104e6027c0fd8258825b0594002873300162edc34280e50c3e2c1419e9421119222144af89610e6a1cbc38287031762188ca6e818b0d824224a79817525ca06eca72955f07ba101c08080250c9e07ec217806303c215ac8c5825880171bfc35e400586f20014072800b02ca1a14096870304761654049912d0b361cec38a81e5063610a47ea8fd30d8e15b48f8907d118225445c289531f521f2c82b8ba50cba533c259917300f611fc57e83d92936539415c8fc48637079400280e5025a1c0c11d8595012644b42ce859b16c2177c5b341e583ca0014072800b025a1c0c11d8595012644b42ce873b02ca1c542bf91f111823ea482b865d22e6187c57941e5800a0394005812d0e0608ec2ca8093225a166c39d81650e5e1ccc38a89dd2d0a47c44608fa920ae19748b9861f15ed001638a80e50e7608ec0058165076215ec62e88c71082216418d88c9110a49e4876862b0c5223047d4884710ba1a1409685950b3a0a540f2802b088610f405884a710aa1fdc88480050112064a18dc5390ec6043427d41e58cb64db20cdc53901ce13ea005c12d0b3a08ec07281650e6627fc005831b03ca10a40cd41e596262fd41bd923c833704b43818563100a039411d859501261bfc36391ef0d8e1c0c397812d100a277418d800b13fe16742cd823b01ca059439983c7008a066c28c848b03ca278c9f584f683cb467c438889c83371ccc18d812d0e06039411d8595012644b439a86330d4a1cbc40289dd0c8a0f54005856b0e021bfc98a807b014204cc00780d70a3e151c036826b033608bc15881e48c671c0c09688050d8e039411d85950126158c005856b0e0a1c0437f8679010204cc06b851f0b6a1464125824d05e50c6e0b280e504760de44ff831b0d9220141d8812d0e061654049912d0b3a1cec39a87330e2a1c14468897512ee25cc4bc8bef25ca06ec308934d0c6618d487692ab110a0bd417d82f9116e557c3af80ff0a6e43e403680a722121f1c9668f0291a30594072823b06f227fc18d880500160ec409687030b2a024c89687350e5e1ccc380842913ba0f54a6794c509ee0f1498a833b06da58e45404805801608ec0b289ff076204b438180e50b2a024c896859b0e6a1ccc382870122c22cc42148fd306f6551c91e83c318a6533c03d813301ae0cec18d8c4d298a0284aaf836d202a3ab222ac1150a3d002e09689ff01ca08ec2ce81650e660de418d88d101ca1cec1bc800b20ae196c38187330e5e04b42ce8165047627fc18d859b0e2a279c4f186870e023f547e9887b0ada04a440289dd1502282c22a909c900b1a1c531909d08aa3e92005c7030e661cbc096859d02ca039411d89ff06f20c6c2cd871513ce278c2ca8093225a235c46a88d3110a211c40288410fca43b493c862b03162a240058fd51fa615b40948a0b13ba3e945314a0b9f4a2a02005c02b07621a1c8b08977148a5904044909d040a0d4400549ff825a1c0c072823b0b2a024c896859d0b361cbc3998b6d171627745d483790bbd279e1d8873b0d56188c997954110fe22147d488b720ae0e1c3b049e398a62fd44ee8c9086370c6c83b489d8c2a22724eed67724b6593cb0893708bbf03940b286150e761c5438186ff0bbd26ae295895892bb1c0c5f384b30fcd25661d88c5d238a47fa468c61f17dd2226342873b0d56188c44191f1119e2c741c294d091071aac39d88c9118e230442d88591f521b443b083870f952176ab387b1a20a3172369c7030dfe4bac07785470a3d16ae2b691f08837188caaa423b86f2106c11d80e50e761ccc60981f1025a059438a87030b562c6419e949329c61acc0948fd3177516ae0b983550b3616745ff8bbb1d723b0c1908fb288371654096423b8da608ec2d5841b06f205943428fdd025a1c542cd859d26822c1c2c0907d0c3e2efa369c23b0b56106c1bc81650d0a039439d87150ada47c483e88c11f52415c3598bbf0c3e2c1a11dc41b06f2059419e823a8b57106c1bc81650e063f4c2d581292c45177e9519077078e235428d8859239516ae20d837902ca1a147ee80e5025a1c5438187011faa3f4c214856d025247c483e88c111963ea43f487cb0bbe16aca6287b123d2187c36947b1949e3e945bb46d38b362c5a2efc0e508360de40b287031faa15b48f888c11f521f2c342871520fa12cc2d5cb1f0c3e308220dc0e5025a059439987030dfe166c2ce8379180e2f147ea84292cee1b1c612861525460f1c8f7441990b60e2436843c98c56071ca6e431ba166467a14bc73b067a16aa0c6c533012505b644290ec825b05b4369829701ca0c6c096809302ca1ccc38a818d0832187c1e4441996aa539c311853b25522cac46b88d50a561bec442884116624d4ca528b0287931cd40c6872f0c8a1b4c14b80e502ca1ccc1e48b550c463e721e4c18d0da603940b2873306fa0f248158c9106f258ac540418d831a0de47e6418d8da60a5c072812d0e760594399818d06f22c0c3d887a8831b039418d812d0126160c441400b883610640c6800a82db1b4c14b80e5063604b4049873b02ca1ccc381856d0bf2177c5aa857d1faa2ebc5fa94a515a2314c0b688d48bbf15b436980e50e7621742ef90af0f4a1acc39987030c3e3f545f745df91aa216446b888f110a217436980e5063604b4049873b02ca) (ReplayFast.packedGroup 6 0x1ccc3808bd5189e4c4c30f836c80030394464885b025a059434280012cde024c442800b0e2a176c1d388c710b23fcc0b28685025a1b3c24580050462064c3519694832704b4837417d838a080c0be8192800303940d686f5037e002c09688c710b23fcc42088c910b62214460808f000a059414a871506360eac00089eb136225f41318be70319000634286d10d9e02cca6e81c50bb60ebc01581e50f922154250853300021d921d5c5392b4e1d9218dc00501ca1c0c2b68571012652947ea8bd484c7001439a872f0dfe00f44f589b112fa0f7c92d86bf0c7a46f2000c6850da21b3c05994dd038a176c1d583af005607943c085cb0f8e1f143fc906f032600040be841d0f7906b64648885119a1f040b28685025a1c542ed83af037e039446388590ec21d7c29c87812b9a138490b81ad05ea13b40c6800b1fe6001438294a5189e557c0dd94271bd107fe00281fe835b059409694dd02fe03941e482f500560a5438286ff007606a40d687fd0f9e1fd43dc929d06a6098c11dd0eb072106fe0058165025a039446388591fe6023c002831b012606fc35481fe837f1c540b280e5118e216409688c9110a1a1439e95cd0bb61d7c29c831b0126002c1d78ff310b6023c00281bf0d9e07fea528c54837f039439e812d1192223c2fe83c70bfe231c42c87150ebe149c0b28885234a0f24a6e80050e061bfca0d80b320ba146c62a400b82ca1a140968715119222142ed83af29ba231c42c885b111e0794047800501ca2ec40058bab0e7a1aa481d875f0da21b3c0df85390166506a047c12d02ca07fc0f2816503fe1a14047812d000a039438a800b17561cf418d8093047621fc45788c109310c6e39e85712cd908ee42b80e5000a023c0058bab0e7a25844af816503fe04b439987150e061c0437f823b171a15fc8f888c9118e221442c94dd0ebe062c29389930a3e0f1c2fe86010d6206a45b78c8908520df422994c506d908ee7f988ad11622dbc3dd85ab1fa907fe399800502ca04b40478bb721da221c3f481ff0afa49d4ae981291f4a2a320ffc08f0e660014072812d02ca2edc8768885116e3fcc62d821b0d7607fa10dc735123e57744c941ff82ca0014399808f176e07fc1d887030e02086c33c856b0d2e2a3495b8c00843705940028733011e2edc1d88b5d0afa04ac7bc85611d0907fe399800501ca1c540b2812d011e2edc10b809321da221445b8ff318b60ec439a87050e061bfc33586710cee58a481e856b00fe07fc09980d70476147a0ffcbb7064a07cc0ff8c011519085e8768885116e14cc2b790f30dea45f2047c00501ca1ccc3138217074e0ad4049831b011e12b45fe857301ca024c2c9848b031a04b438a85a910f221dc43a8885108221647e390f30eca1bd437b82f509ea038c002873303ce04b40b2871503de2a3434485dd03160afc19a95e903f22d72047c0050e660c6c0728217074e0ad40c680930c4e19dc34a812d02ca1c54380845b08be15b498a808f0ebe22e43df85ad0b2645545fe408f812615b40c686f50e7a1cfc64c8c5b27362ff42c985ad10f221dc442884110b213d43b280e305ea023c15f818b043617743448a8c8637039410b83a7056a063404981650c4e19dc34a812d0e2a1a142218571263a232c3df831b0b65085e09680e502ca1c5410b8093087a1a14953931c887b039410b818d0126189c096800502ca1ccc38a81ef151a55d4443888510be22dc87986f50ae613c210bc6270cee19c434a812d000a03940b287330e2a12f4a52858308c210f462d96871fe6085c45b8a8d110a55d221ec12d02ca1c5421e45b388b6023c22f445381ca1c5438186ff0ebe1d8429382f52c7d110e0c680930d0a4c742b888c9118e2214420885929ba43cc3b2818b0dea0bd4b1784f4887b1a142ed883f118e3ef215ac695097a08c6211858308b5023e338869500ee023c22941e58f6243b2096c0e502ca188c00282b503ca08c45d88615192630b430889ab18aa496c0968bf6856b08c40b281e50d0a039430a80050e6656845d58c270af60ad4636818d263a25644648c4f108e52548868bf0856b07940b280e50c2a001411895a11756309c39a87150e0610f45f886b91faa10a4259847f123e0d54af788c9110a0ad221ec1e502ca039430a8005046256845d5812d184d0ca6194902a8637122c2d9423181ca059431180050c2a56846498c2703ca1a14308823118da06342b8931d11961efc2d685b309161a54380859317e21ae4a4b86e4846303940b28623000a1854ad08c930d2a309c21181e50e2a529425e8583189e116c29584d3074e15fc278884104610ae639f91b283cb0594002873301ca184430a92e5193104b62bd8165076210c4342800501ca1cd438191f1266626ac4648885108e43b48cf95b5292a1844049812d06aa0ad448f8ea107860f148ac81e4856b059407290ed07623d0c1588f2b0eba3dd411dc5b71d99079637f899318aa51ac627412d88ce3de448f8ea1078a3e1c2b4806508d6462c6db400b801600140968b8d16fe039430f8b0502ca1ccc5db868525ca184419e8ff323565082096c00500162dfc072861f160a05943998bb70d0a257c4b0833d28422324463888510b204b40b2868501ca1c5438286ff25ca18442ed94dd0316539404f955f05ea0ac415a96170ec9027e972863502ea)))) (q (q (ReplayFast.packedGroup 6 0x31d41d4923515ad0ea61188b3b0d760e2463a832f248a09bc0f7827d06764fa434b881521021b9c208842920324ed460882330e52575a1c4c2311676232c1c4439f84622cec1c4ca1918210cbe536882304622cec9298fdf18ed0ca6307860d073e52c218dd1c9210e1ea48578bdd0e8631a48448c3a85f71ac482042b1885a0e92131c72901d20a9a118cfcf04370de410bd25318ed080e2c0868b236907fe1af9537050a48fc9fd919c800b0d7c00241d1831649e20dfc37b0b3a1eb20d7c6fb0dea1bbc19e81ad86ee4b0cb1b8fbb0f15066e1b990bf06f631da0bec18d18ee14a462c417b86760d545ae4165800200cc01882c4800b00041429255000904b60e881d481cb1a44a0e409f9bf613bc79f409b8ae624da047c3af0c52176a023c355284100069298000800b0ca4a9b4001800200143998c3302ca0d5446788cd0f82026c52b809f164a011c61683752a91011e399809b013e0db40028001008e2dfc0968715186605941aa88cf0d0a232444285db074e023a04fc0050002026c52b812d01ca1ccc619816506aa233c464888529ba062c42d804716fe267c4cd87050e021bfc7e2861f24ea53941be81f90562309c17688071616035c61686a7084a527204dc20102ca04b40028733000230cc0728355119e232444294dd118e216442d888f008e2dfc342899d13320a5438093132c424064b308bc7185a1a9c61386d10d9e4694ac88267092a0bec871408f856a428a023c0050e6600046198715008e066c458404781ca04b438a80050002011c604873f0ec205f40b2873318660a540d782f91192230446588851fe21fa42c083550d0a176c1d4899d1332023c59292752ba604a47d28a56811f0dd40958996808f05f40b280050002267c4cd812d01ca1c540d788c9110a595c0c580470ebe1d9439e82f5184e1c1437f94e5013e557a023c005000206b40d788c9111e03940968165110a595c3998c330d0a1c542ed83ad011e2f1c20b818b109e011c2d0817d133e266c38186ff0a4e026c8d28c2702f6147a04dc52709fa0014000899d1332039417c82fb05ce026c0028001133e266c38186ff0a36147c1e384730d62309c0bdd4e5013d023e096871501ca13f42d08001000a059438186ff011e309c39e91a50ebe0be417d85270a7a146c43683c70ffe05ea023c4fd035a16840be86c9000204b400280e502ca1c5438186ff037e2f1c0478c270e7a46943af852707f6044428d853d078e21b443587ff107a129c02381af11922214447965702f705ec30041bf8002001427e81ad0b4226744cc812d01ca1c542468493037e1d7c3b0811105f20b9a0dfc165000a1ccc0008c330d0a04b438a81af1192232c44287e90bb610d421b81bf164a0cf4ae141bf80020014072873d0c3e309a0d7c0050e6600046198715032506b621880050e660004619812d01ca1c5460a917b118e21640d6848f178e06bc8868c08835f1cfc86a41ad82ca1c540028733000230cc60a917b1192211c2ba84310d0a1c0c0d68441082a58ea0d6c0050e660004619812d182a15d40be8431035a162c78d8f9b0dbe3e2a0d6c08501ca04b40b28715000a1ccc0008c33182a45ec46488852cae062c0be82610412295c0bfc697224905f62188165000a1ccc0008c330d0a04b4072872f0e2a30b40be8c1522f615d424d88c9110a211c42d96570daa562c0c58261010a082452b81ef0466162c7cd8f8b1dca4854a2e417d800a1ccc0008c33185a0594342812d035a15b48f888c9108e216c0be849d0daa02bcac5417d82ca03940028733000230cc61681ad0ada47c44648885118e216409687150d0a216c0df8bc702fa1aa4613808f18121cfc3b083c903fe19742ed83ad2cae062c423899d13320a543e287f5035e1b54ac58261010a082452b8881045e05fc1c4838706be584c59241af82ca0014399800118661a14096871501ca30b40d6856d23e2232444285db075a2674463885910b606fc5e3817d0d52309c0478c090e7e1d841e4899903fe1ee43e787350e5e1b2c0d7817525ca06ec1eb94bf1df505f6002800102ca03943998c330d0a216c0df8bc7025a1c5444285db075a595c4478781133a26642e582950da21b3c05981c50866198c0be87f30fea20dc3e281ff1812511c0479573184d07fe39f852f0ebd06fe356841a835b001439980011866039461681650d0a1c544e98bc70d5a106c44c819b8f76064e2c09178811f0014000899f13362572005c69720c1000e2c184230462118c25f947280030394001818d0126023c3998165000a000464f867d025a15cc0058c5b03262ff4b3784972bb5064e39a872f0405002e2b98ff3242224da001cfdd02ca1ccc04780050002327c33e812d01ca1cd439787150e062edc87683b1042e4ccc43f8887107e22140498bfd10ae212442f889b116e3f547f9856d18b6066c10d96770c8a32647bd873d0d52474c81d85fd0b3e194c36781c307de000c437400182ca3ef4047812d000a039446388cb10b21efc7f9800b037e000462a8c9303fe31cc0c685710b5a164c60b8bf6800303940d686f7037e002c0b2812d0e2a231c42c8ff3011e0004356831b1fba0634221833505620cbc1318192865f1ab432e81650d0a001438a8bf10c3e0cbc58a83732c25098e397812d0e6a080e60b86451f2a05dc7744193800a) (q (ReplayFast.packedGroup 6 0x3ecc56a835b0e4626e409889b7025e41ac9ae872d2282317a278d1e726b90f46000935c80931234249814b0092022e2cd85951871012624684930296166c2499275025e300c2bf856f009203cc56480e906b637f41908e0702c236fc9c38dda80931234249814b0aaa10a42b785630e121c443819275025e14bc278813129ae00949d48c030e4215fc2d084670b3e15d45c384ab0b520124190835f14be0de4045868d20fa56dc3538c492a0659ea024cb87004a300c390857f267211cc7a6818b0306066452f80491dfe4a6c620922510aa232441888850bba178430883a707a251b47a38065285116a62aa84290ac61c24388812f0a5e13c409894d7004a1cec3a0844318920c0c9b281b905de0c84a1391968aeb124c246814b09e214bc93a8555085215bc2b187110e12167c097813129ae15d4012459f826204bc19a835d08e6297a2bacc030e4215fc094868b0f22232c3f491231f4a3124a6a8a5e8adf1234249814b24ea13c4098852f025e41ac09485830abe2e1c3458c0305161c842bf83552246567c62488cb0eae1fa4389814900024a022aac59b0b3a2f3a297c59b134d13c62cd89a8829730b4390927502520d542bf814b15d603a40a487eb2005052e4fa9275025e27cc098906b00024d741428001185a49d42bf835513ea04bc4f9813120d604a43908c550b1e134c2cc8c7317ee14bc222852b0e7e57bc46388cb108221643f484f509e21d8c0a580e3074e0bd404282c306be2a1c7d28bb10a73160c25584648a5f0a14000874d06064934a12854f2646408419082c2897f02245d8449989ae1d2c1e4449585ee5632249c48d16ae124c24a8b55091a2d5c24c85830b3616745968b0f2cee13dc1aa8aff0d162c7c3909122895b03a410184a791961fa40a44499891a2d5c24c848d16ae3f5c2534495891a2d5c24a84a78b362cb224ac4950b0a12345ab8fd7093316745874495891a2d5c249c595167112368b892f7161e16648c08b2c88e741ac000871309ba4dcc01244538122025c34b9024888b110c10b85a12105110e10b85950b1e164c64e8c5122a62fca220c345011247ac901443f822e499a10dcf411bfa13b47a8421780ee086c2c28c9b0b062eb434592190ada085c5a983490f2223047d48ff1087e494c64e443f869204ac1bd94e10629085e10d85851936160c5d6868b243215b41aa879111823ea410b8379213621849478c51191e59dc5f94217993a0dfc10b8c9c86371a8485a42318256587a10dc31b1936086c64e82312d8630a218dc21b193a08c4a6b91b12d1230a41e18c83175a0a9e1d8857d1eed08c62cd859d18a23f5c5f9421b843619bc842421b8ac61c2444842178ea61ecc64e407784360c6c63a807722ee01dc211831b18ea161c2aa407788822b5c608872904622cec13e834100ee0c4c3d388db087e31bc5ca925318ee0c6c63a9077075e31a461d875709ae2774ae48bdd18c21a1c569407798220c6c63a821704622cec0f3843f18de1a4c137844115ae0d0413e8b950e5203a403b823303160a9c4068ff12afd01de35d831b18ea4fa43498077116a122c9e64441863631d491a8217972a30442be8a6d011208c459d83452c66085a0b6c16d11ad10fe9298c770d562e541188b3b067610fc53681e9100110fe92986c918ee08c459d833b172a1a0418d8c75042e21249f486a1246a2b5c608827d0afa1ca407483af187607bcab58bdd098a55e42488f4f074e0ec47098f8b0f2a318407a80d323264eb403487550c9910f620183e488671d0c2cd87ac883b1bc43c542fb8e8a0bea18dd2530635106e0008673085e56ea1e4d5c10ad50ebe26987430cb1066e3a087ac829b1c243d74077842e21244dd8085005e10c42be83c9074e0ec463085cf029a162c3988699200217dc20d82290882025c04a841700ca006c00c807717ba48c495c94fc829b085c42480850afa0f241d88c61074e08c459d8431029a26441d78c75240e1a2c390834915ae110413e8661082e584c0cd8bdc829b085c42480850afa0f241d88c61074e1fa421883350836110420a841d0d3a481c1148ad70bee03a43818a43029910761188b3b29764adc0958e88883719ec345868f18ea29b439882290bed0f262228655087d0ebe1188b3b14da4a2ca5d83451d5d0e7e2e885cf0c950c6e63b823116760c6c32b8651067a0ddc86488c1073d0e2639095ee863708c459d834906350cbe62e910524f10c6e63b823116760ddc63b83890d662f743578c69065e31bcae5908918c230ec38f859b06350e261978c6f18ee08c459d838903ce19840f48a6d0d2e09bc1cf88c118ee3ea482b8743187641dc63486bb042e2144373848b02ea06ec84483c704b256045ee43ad83d20d1c1bb8389a0660e2437892c08713415c3769032865f31dc355823116760e7c4608fa91fe20cf41bb90570dee483210bc217071231d210bc217104608c459d832f18ee0ddc19d920c875345dc21185871fc10cbe1978ad7104608c4abf8b3a865f085c411823116760cbc53681e9067257a2197c23116760dd410b882304622cec197865706760c4a197c365042e0cbc63788a1104608c459d83a90626079c32e8381266a43046308c690c8a184c79d43a984620cec59d421784622cec1ba83a9042d0eae33f878a87531bdc1978c6f11b24162197c32f0712) (ReplayFast.packedGroup 6 0x127415187f90ba2173c31987fd06e11ffe3d087f30c2a1274151818b0ff2062c2e885cf0c66064454587fd84ee3ff49f38cd48ff3127438787012a191fde3d087f3093a1fdc08a8cea8fef40b467547f38fe60a8a3fac9e90c2a27ea3f9c6110f63199c33686e28f431844151866d0cce1b8c2a087a105461844333866d0dc21ec43dec3551a0d1ec635e8cf30bb24f7468547a185461844333866d0dc2173c2e88c810f42344c2fd8cf505a20b5c1208d091992057465947a18b9e27644ea80c703be1c1c38785d10e02100c86e90d927ae0e823b2c261119a1f041aa83928a83184415187070cda173c33385d10e0232345018a011932185465086e10dc645443bb90e7018e43fa24ec7070e1e0bb411f92c6890f32340c88a8c85470a8c2e785d10f7a1d942d087a10c8a36cc8d387730eb60c0ca0583eb0822101c2068cef0f6233cc68d8d171a26342c01e80f51982043c2768541158a219c435818f0ff6425424e84868f631e843de85cf0ba2469c206864506061dcc6d985cf183e346c68584ed1a311e863de87a10eca0a8c38387010f621dd43fa8d1e8f630c14383866d0ce61c3c2e785d10e0227544ec8c8122d215342a291010742311c68983cd17d212d405084828f431ec415147658f7a1d943e487f28ecb0a8c2e785d10eca31949e28c6c8ecb1ef41518d1f0eca0c148b487f70f42099467b8279018633aa3fbc2a30ba2173c3fa8c810eca0c0c56f89d913aa502c679852727d232349748723118e21043fb8f970a92311c9df84d32a9e15c414c84f48fef367467547f58eca502c67985d92772342a3f9d00519d51ef63de8db30f9245142e885cf0c8a1c1c38087790fca1fae2db8cea8fcb19cc38685628f93173c2e887c780ca018c32447bd85461c1c38087770f6353643b2c5d10ec91e862e785d12b551d963b286230c26325a3b2c5cf0ba23ca464547358d9a33da399c0bd04b91b4e3878701058a173c2e88d1f19e633f4660829f0c651af62e785d5043e07640d142a385461af457585cf190e174464983030da51af614a82a3243e1af46758d9d20291cbe2db81728d7b173c6438a87032233ca151c5cf0e0e174438086bd0c8a36cc15187788d7b173c64385d119261c1c38086bc8547104c3248ceb00c605ba106c27d0e4e07a40c8820d229a0a8a36ac6730b9e199c2e9840908c20f0a369c4450c2a5362365c0d7281d1af63bb84450c2a347a353c4130c911a3ea17865b881e1332329d50118591946208839e8c7b2bbc0748c308c672bbc56f861515c918ae2a292708c532bc40748c328c4f19ac33886e28c3f1aec8b2460f9cde04f46a545df8bbe377a300c40f21f2156a2ffc40f21b517c674e8d4b04123a8a2f0c09300ed177e0a18d4a8bbb1a34a1045b38fca0522196d5bd065916ae33294b28b530dc47e2459f81d2379a297c093130913c639290ed0f22256a24cc28f1fcd124e320864300d91236022804107b1110e6d8846f1efd106638b8b36880b3e347c4846b1b710f6626b907087ab1d4426b856e87a335ac74681351c250e1635996a687071cac8c84211880a103c23f41998e2e19fc355873b033208441c1838526b508460cc87170cfe1aac39d87cb2992106446b41998cfe1c5c4419420829718c4ad4408b806650ea024c48d092601240a581990116166c629408b842245b42aa808b07a245d42c283d50e0613744c887a107861a842cd857d1882297c1d883511e810846045858506c25a248c493df04220f44b5683d58b36300a1e8c59b170d08462cd8ac88333052c64f8c550b1e16646398bf7185a16148ba8703237e2ec42e491b124de0cd41b08c87150e2bac0c882108297052c64f89f313ea135c0cc872b05164dbcb04849883331d644f989f509ae0a2c4df84f1190e00045758c2d01d2066463994a50b0a2ec4a6b80d50afa0ec41e193df1c190666616844509ae164c5fb8fd713ba161c6498bb10e7a4cb20a5c4d7029606647d9812f026216544db89b918e2303c835809308860756395936e8333052c2ca859d17b5052e26b83790b3a052c1e88bf506fa3ecc0cc94c703a906661ea8fd71f6659dc21494a509ae06641ec83a5078a0754363904a83ab52945d78a85256e02246b1419986460c94098812f294a2ebc4f884d729360ef42d48a85256e167c04486a50a5e0004acb81990e9606242fa81d50c9914be2978c2a8b5330ac5d7902b27be2ba40748e031ba216e4a268e05086e34a22cfc131025e30ac5d789f1150a4adc0448d5d076232142f8852fa7be578c57443d1a94a135c8ba858517822da4a6b80d5207a15f4097866907a20c841b1967114810f465b48bc10f42264400086d317c60f0c55983b101d20d346fc414b93da45d44b74049892612340a5804907a20de426b87590ade0a2ca52852f000247dc91683c90ba61754333866d025e04c40128005131a276c90e87210aeb0d54891456f808201142924523931a1c84291452fa94a16742b7852f2cee2f045b48ab301d20d6c10188cb0fd2052409492748a5f1674297856f8ada15fc7eb8bc08a5f52942978aa5174a41ec90d452fa4461a2c8bc907d119630845708beb0fd20d6c07495931f65148e4aa852313b513c69ae960907910f460a585950b3a26dc4dc8bdb1f6604bc098906b07a2303c049844309e24c6c2ca859d17b6))) (q (ReplayFast.packedGroup 6 0x32ec41ec46b1079215e42493b90e0e1c3428d4851994e04d465b48498b9e247a0b8cd0b0daa0ce46678099199a11ac0b893ca907b14042d3821682e333343398d0b067219b424193b919a21c1c386806500d205c428d8cd30a02085a40ac8151a1520de03493ca902b02f46e593ca890f048c0b743bf877e121c68588150fc9121e68584870dab1b549e544878132342c33686730ba20ce4242902f090e20164028d1508d63442243cd0b27721744817870d0e0e146c4068831042e16842e78d0b0ba6422c1e042179a160ce49dc856d1792121c10b48319062331a10bcbd306aa085a418c8310a02140c66148319a1e141c662480d822a499a10bc66d0b9e199c2e88bcb179a2f4c342871f0f22232444285db0c22184c30a86e122d2085a1dfc80d0132342c383866d0ce61c342e88ce7196a0efc2428ce1205e11b466f93b919c64fc428d85010b8a2f2240ac5cf0ba601d422b921328a10efe2e785d308120ce41df8ce5089e050c65146198b9e17445f68be50c26186486f480d9a1603449e5806901dd2016236846f1a192006383870d0fff010402285208ffb00fc91347f984660dc23fbc0cf20d51fd605b90148f7b20bc83b47b18d561abc53e47a18c2a184c22247658da2416c1d5465182ca24922fdc06702dd150605b825c897705cc66d44878b9e174c38091bf07850ce62e785d3278d08861108d1e85470a8c60a857f18f10a8e2bc85731865088667a85fb1a25083615793c084171c943fa406f80de199c380934b216d01be105806f1a3d082e110820d041615042e785d103c6192c3b2841305461fcc61942a3940636ec24f870f0cea0cc40bd8d0684430834501820b0a820a8c336866704421e8405f93c8844308342a0830315e2502c105806f054619b43338221197e19446824221841a15041818af1060e0c14501820b00de0a8c33686671b760ce48d1822100321b9424380c12869121e03284bb01210ce633a870f1a0a0cc419b8b5c841b1504151806f04160834a0885cf0ba20ce40f1864b093e015c2438d06867319b4333833903be1b8a19cc49f0671121e33a870f1b760cc40bd420d8a820a8c10684870eca1ec433686672c4d1ec69e5820c8ecb173c2e881e30ff1121e106820b0a820a8c2e785d3060a0c0c18390e50eca0884a2a84868ecb19b433386e68ca31b8c110c2252d3a49d41b4420d841a121c10582a30f620894b4e927506d908361068fc5041a150410582a30cda199c11086410ee61944373969d24e919462a0820b005e03047cb87f3133d0886106854103c6082c2e785d127b6192c1af806528e649d2106c54103c6082c151866d0cce0834110865121ae1b9a110c20d0a820c0c1b5420d8a82078c105802f05ea0a8c2e7822106060c1c320876504c202fc7cb90dd04de249c48389430ffe08323b2c541041600bc151866d0cea199c37380c122c63e5a110c1e30cda1c3c2e786670baa1c049ed8651058e0884373448780de0ce61aa8d04841717542e785410eca1ef424382ff0416068c156800b0545082e2a087650f7a121c17f806f0ce6173c33385d10fee1ff424f820b0c961944206845f10022a345ae8bb70672329468084371a05200668387ff867a0d4c511420b995e33c4682820b151a0cf451147fd8fee1d943de84870e1e1c0489447f9881a192a3fbc2a30cea199c13782328feb1a1459447f3a7a23302243c54100de19d4333921f27b644741b487f3090d1ef63b2854100de0a8c2e7866728160c1418183070f7a1fd41008369090e0d4c6828ced0c821e8486e8191124d1fd63b285410606199c33a940b05461ef488e8541060601bc1518667120e0da454687a10fe74a6468247bd8cea199c3de87f304660da454692991a0d1fce061827706d22a3494c8cd88f7b08041b4848706a6341a3b2c54105461c1c387837d24ea3f1487b901d0eca40542a0806f054619cc2e786670ba233a46518cb503c61e84325840d0826104466e845f279e338421b8b7e8f430c1c1a547658cda199c139861f01761b9a369c121266115062a08cea8c67450c65a44878b9e2a345788b5d0672121c67645418a82127408a93308c2f01940b74541a1d20a8c383866d0e1e199c37380c50a824f9c17745418cce19b437186e708221c1c2e785d10e0215040eb81230ef2192a2a0c66d0b9e199c2e886e70dc6104406281d70696192a11dcceb022716ec995406f8e0e1c0430887a10eee184415187b104761ef42e7806f0f42322c2a085d5034618cc1b885410f42173c0378c8b0baa1ef40d186d30e2e29ec8ef8617093a1c3c38082c50eca044c3ae816f19c51ef613782a28da709cc15146178b9e01bc15186110f42127408c823b0c2e09cc86e46178cda199c20786e0847709c4151406f8f421504383870f0ba21a143f9826100de325c30b8633066a508446687c10da6074c11d46d38ba201bc64b82a30c221e843fa87f30a8243a424e86170cda199c37086d327a6031c08994648c671c3c2e785d10e020b0431982f7069e33e230bc6bd0f7901be3d087f3093a17443fa85410e3e1a1487482a30d921c3c2e785d50e02185c3fb85a10ffe1fe495d86bd0442076416181a3019e044c100906b21f201bc1aa8ca51a06233c935843728fd1fe63ff85d10a821e8438785cf0e021fe41608ced069e18ca3fcc7a10fe6) (q (ReplayFast.packedGroup 6 0x12b6396920487b31a8c119400f801e266c49280e900b60164018805d00be004470e400fa242016c02c805d00be0f64929806f133627ec0088851066a215c14a865105ea003c500885f0ada12b492b485fad86266a007c99b006200bc007800d006a20f44ea885f2d0216144af81331d01217e4fd899b00b6016402f885d8ab606340bc8ee090af017402d805900be494c00889fb124a0c3417b8f3490a3494c1ec88151282249419b899b006256cc7004651924a0a0c328480f86da20523e6d2e51315178e17a82f7121e0a0c0b243d9a2e20f6229cc363091913d645784e70f990f667e2828b13f6266c03783d906be0d840b2890314020bd493e84ad918e216440784a7135d0f664fd899b00b60174492830d2b660bdc02d8059006205bc6e642038e4a45f2009c3e30a4900461ec806d24a6004ca1a885110ae004405284ad294a080c4a2859d12bd12b6256859d0b3226ba256c97b0b362592101c4d70406167427a89750a7204cc495856b06f604ac33984ad094e243229cc2030b3a13d44ba868b0e4215f426b875924ea3f1419183350f22232446588850fd2564c074890d00024484923922d12e225ac8cf896c89eb080c2ce88570afa00d42c2883d01aa25ac09983b106fa36ac0b18f5e895b09f4394857b0d16219a101d25300de129c42b8031006a494cad9857d040628042c2883d1c1a0ec44ea44a78eb20004141956e8407494c49295b304060d6c46587e92b2649d44a0812b02910046a1a801307b201b4428885724a614e4008875909ae3ecc7eb84a722ea04a4099856d00de28047e287ef066a00042568924802314e421486c7286a004c1ec806d10a2215c00892530206217403789af09a6217c2b6858514021c8434588610ad604cc0fc8fc506fa0c8c33c833524da1e441f289e91192231c23f8745110a223c42084b313e61aa42f1886b0dfe000445f95b30352565427a486b80de00cc01a936f10d5178e32485e326de1932430d2530b0a280434587210ada50d408184290e061c44384855f24ea250409583490f222324442886d25ca49b4aaf861106e6513c876886102de437448185c529125174a8a486d8d8e00cc01a9253074227a423f848b096616d4436877510d717d44fd919f13a9217e92989af085200cc01a85670ac61c0c388870910d6122c25989f310be0e844f4886d0bea27541d886131ee2141c725486d93e627a43548649107a5454500869d0e4251c4481485f90be49b2435c6c7002211fc1f292e52abe513c2de453987b201b4a1a801310a2215c29c925312be166c25389488a7300bc01a853890c315ec8cd485d8b3610a4363857d06f2217447781ef224e49144d389ad0d5619fc390878920fa182c46489a3125e216ca8d485d8afa215c017808910ba26b42c285671abe217e1be813290bb49f41ae81eb119624bc3f48a7f24e9129e21486c7286a004c1ec806d10a2215c3ac94a509ae3ecc7eb9175025215b4099837d094e21741bc8759006200bc42f83b1139e565c82589232bf223fa42fc16f1d7521761ec806d10a250d400988571f6604cc7e283350e423f5c2b68759294a135c8ba8fb30252129c345879111961fa40a48759294a135c84491751f6604a47eb856d094e0df47e280e910be217448c485f866a1c843459122894f3f1419a837d12b6495c25380e91216217600087ef02de57c242bc02f006a494c42b885f0b3616542f089a122423ecc7eb8913025215b443089bd10ba2534af389b70cfe21a6074835b094e46d2433c34321860c52430c4290b0e20f4b0e894d136a0d5c479485fa4a6215c21486c700de27042c789af1f663f5c42f8587255a20f4b0e895f124a27541ab890290bf15b4094925300de280442e895f2032240c099927d06ba4d7446580010fd256cc0a4485d8862162a428c3d900da494c4cd83d900da21442ca898490af215c2ce859512d1215e4bd8593138121461ec806d24a621444cd859d12c5214692983d900da214400994351336166c4c094a509ae42244a39175131604cc4ca8fc50d160cd442b898f0e2e448a42bd4a5128e1a2c890890f0e46448a428c99b0b3616744c08fb312c5212633f907c907b1cc4b3f481580020a0c92a448d83de1a84a0343d9a4a600fc022848d07b220544bf43d9a4a612341ec4837808600fc33b866f04bd123641b848d0b3616744b34837808a00fc40ac4291fe90f6602280410b320f644d943cf872e013441992db079d18260eb84070c1219223fec4012ccd1fde94880012865180e301858a8ef705c41d387f28dab00bc2ea85d30ff918ce2dc8cea8c3317442e9948a8673104419c4487872e0f3a241c0410fed11ae1fd84a110d214f20b8c17119d6342c6598837261d0efe062816e8673173c2e886df21f5083605e848682e3342c339870d077e05c410693f90ad1085e342871f10c10836665803701321c1c33686730b9e174c3808ca3004e18cc09e80a902764ee46728cd919c60ce4424820d1d9e33842418cdf0786515466b877b08d610c467481110eba18620b8c3bf0132342c3368673102a1b549dc83391092120c42b817127964bac41e85a11062201410b483d80ca500239acd1f0e6a345a0b8cd0b01321b54424817110ae19cc19c866d0906214468583392772217409a8cab195220f4656485d9a160ce49dc8cb9197a) (ReplayFast.packedGroup 6 0x1c5c02d8059005e00d402e805f00220a6425488c9118222147d494e7070a059430892e513b625b4af38951076226ac0b88fc31346129c48c4165801e000c2c4805d00b6016402f80110e760a644608fa90f520dcc46388591192221414b87170952172c00682010f0e1e0caba87610ebe0bd427084e9115209eca74816510f10a66001800d0d1a162438b878b066a3f1440a8882852f0034100800f0006162438b873b00b60164018803500ba017c8ef88c7118221647d4801129ce42bc939838506e60ddc14b86110ec21d7c17b83870bc6149c407829904f25a6214cc6910531203e49889c510ee25aa14cc033006a572c9818918852f00cc01a92e513b6271434885f2801b000c2c4800f053200340cc86110c3613d2006c299001e000c2c487170e76016c02c8033006a017402f88fb101e003447a85f32606184431688dd11f20bdc3b088af00224d8a006c80f053223ec430800f0006162438b805b00b2003402e805f00220a5c25488f90376237c2e88de103f255ac052480f853223ec43080030b121a4434a876311c20794308861509eb4b9447c429990c2000c2c4805d00be449c40782990d461a744aa87630c9e079430a92e513b50a66893880f001e000c0f788610b121c5c39d878300b6016402e805f280e0cd414c87630c9e233c4608fa900224b9485789da8533016c0188033006a01742f992070c220c3448d82f71bea1d8467d8f2b1dda0a6427a480f83de003c001858900b6016402e805f0d5619fc4369407066a203a436d12710c2003c00185890e2e017402f869d0c9e222400780030b1221bc0cc48618b12000c0078033006a23a4893898d03321844311958f1311203e00893488ec7218447a45898006263c390800f00b6016402e805f0b1223f41a991df11823ea47f880110ec607e426a893c8ec71d8c22286bb001e000c4c787210b1223f48ef88c11f520d4c34690af13be174480b8957273e25c4ab58691139256845944763801e000c4c787210b1223f48ef88c11f52016c02c805d00be1aac9c2861125ca004485789de8b13000c4c78721005e00cc0f79127088a19fc2c48c5d0f16255c19a93aa8b13000c89384450cfe003c35581ef00b6016402e805f1192230442d8fa9002242bc5de89df06af0dcc860400386ae203c3b183570006203c2c4853911c214bc4074589901e20f41ab80030b1221b445082f700ba016c186803100be24c446f892d224e24ec327862301d237ca450c00f0cbe22844c4486d907a003c0178033122a237448581ef224e1a8c11985391236098442e89088b13203c41e800306ae20541b0836511be23a4470858911e9203e0018357001e00bc019803513ee256c47f81ef224e4eac351823313da09844078923240e0d7c4e7893f10bb0ddc992480f93ee016c02c805d00be0a5417b830d00223cd2001c00f000627dc4ca820110ba24fc32f880f12452176007800313ee265402d8059006a017402f885d12460a14008837d02ca0bd445b886d06f23d8245bc03106f2382a436c73b0e3613b49b3485d8006080414a85a880070d5c468885d00ba016c0018295061a064401982f71dd921760018191006200cc2cf898e8007000c3b1c9570a5f1a7c01780351171000e0018815121614bc7e289088a5f003c39d805b00b2017402f837700221ea44698fc7240604a47f140038e32003c39d805b00b2017402f800312160d84494837700220a0c3d4816511aa0bd442c8761234a22da001c05b00b2017c483890d0a5e242493a885d0d3e080401a80028a5f0d840008719001e1cec02d8059005e00d402e805f00220a0c48181650a760bd449d87632bce46fc457892b0a5e3ea4436490d921e0d8449649078402594445085898506059417a800f06ee1622481d6810319162602e805b00b2017c0088719001e1cec3d494cb11aa21643b08763234a18440c692e50b12451c4ed48d1907a003c02d805900ba017c4e4873b11a2245440a833506c224c4008828306ee05943d482f52275234641e89c91312016c02e829505ee0c3401880e91be922e6211858708c522de3088887a5ca25421abc357110d22d60f786a10465178649d853911f50d5e1ab898f107a26242f088a11259224638c800f0e762242450c719001e1cec02e805b00b2017c00885e306ee1ea446a885911231d848d286110f99178602e805b00b2017c008800f1f8a0cd42f196b886af0d5c2be889086af016c02c805f107a10c401780330b0a17842ad88a1116a272448e835711fa07bc89384450d4208cc267849b205a3b6a45ac031031a385441e803501d224541d88f749143016c02f85850ab6016401880350506059480296969123017402d805900be00447cc4887932a221c293805d00b6016402f8011006200d48dc4887910e017402d805900be00444ca89f70e362244007873b006600d489389ed29ce14ec46a89cf10b21a74b49875e9123022447f488780ba016c02c805f002200bc6ba488386b21e2c1a38908910300e48ca487993ca23e448c81912d2121de93a828b211206ec3ab88be90df186c4374871802221c243ad0af138921c6857886fa5ca2712436c591070921ae97289e490cf172c87a4861a24e271a42fc26107b1215e6ec8d45026a39a2428c67f0f1d19466cb8e3302a239ba150ce9905423a92007d253001d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c0088279112e3ea414c42798cfa003c35580030e9a017402d805900be00440f78165005e00cc13c84e1095a598c2548261137a08cc351895b21da124443f89751f520e14857874313ca59dc4d6434b8cfa07bc0b2800f005e00cc27084ad10be13c213cc1ef0006003c01780330d4208cc88382610c2212b20b6c04f0ada05e400691f111823ea40b6827911823ea40b2800f00b6016402e805f002242bc1a589db25ca18440f2966112a90d2e007805d00b6016402f801105330de45de4279801a05e4027856d23e223047d4816d001e016c02c805d00be09e447d8011215e2ef447c8377040a237a0b6d1270006003c02d805900ba017c1a5404f82f20594001800f00b6016402e805f02da013c893829918ba23047d4834b802244e485788f8809f00340bc816d0696013c1ac88fb0c2613d21acc00d02da05e4017803508c60ebc1ac446382da00340b28035076215ec7bc43598696013c4aa8613110d0d2e027868502ca1c94007805b00b2017402f81e508c60d3c3c588c91182216c7d4829906960d64351801125ca42bc4a8434b805e00d447088fb08ca122cb314299a24e23842119296809f1a143c381650e4a175c001800f00b60164027802f006a18440f28463069e1e2c46488c110b63ea414c88e108ca122cb3188fb0d2a0d2a14cc611001e016c02c805d00be07bc893864906b21a8c4aa86ab00220a621acd12703de003c0178033006a08cc13084ad06b22552256c6ab0da1118e017803511ba242c1d7c6a306b3108c231416d82f2000c27384ad02f20d640068165001e016c02c805d00be05b44f686ab00224b9430883af11ae4da21d7c67d005e00d4442885b21da1b3ca85895a82db000c27285230c2212b40bc835902ca00343928003001e016c02c805d00be09e447d867d002208141d788df11e60ddca488bbd02da23821d7c165001e016c02c805d00be004410288df06ee0cdc13e8bbd075e235c477885b211259bc4724523a5ca12b60bc8359001a175c001805d00be192425688f909ca2792256c179000612b4273c8dd12461396350969a895b0d34256800f0e8205e41ac8165001a1c94018852313da24fc33e861306ee09f432c86fd107e176c27384e51c31148e00786af02f200340b2805b00b200bc019803500ba017c00890af11ae234c442885b0a4619f430990ed0d9e1b44245826108ca22d447045239f8e05940078031005e00d42f0837724ee04a4740852f12a912b60bc835903f2003c3578741001a059402d8059005e00d402e805f00220df485788d7110a223c42d84ad13da19f4309903b0da21b3c87681a904c2122c4ad930b04ad12b6007805d00b6016402f8011215e235c447837d24ea07e4187874102f2003429c85e104f2542481d43598006449c47f83578d265a6a0bcc179001a05940c880310066167a102c1f906fa4c420bcc201001a000c02d8059005e00cc02e83571246081413c891b04ca0d64485949102f217c21acc165006a0ec4789420580060d5c491872b001a1a240b287250d265a6c3cd856d066a0d6446b8885108e14bc48583b124f208149ce4357801a059439291df11823ea41ab891b06b3000c007805b00b2017402f8011227242bc48c435782ca1c948ef88c910b6003c3558807270a568448c400d82ca000c0078033006a003448a883d221e1cb42fa84ad1246246c30888dd0e421aac9c2400d801e016c02c805d00be00341ac88f50ec607bc3558357139e14e4498837700221eac4698fc72afd0d5e00786ab00b6016402e805f25d219fc46488c110b63ea400890af0f560d5c4e2435982ca1ca4001800f00b60164019803500ba017c41e910f0e5a17d42fb862f095a19ec47c88ff0f621d041a78588801b000c0078033006a0d6400688971f52148c41e872d0bea18bc4f287410709148e1ac8522801b0d640068523939e148c297894e8a470594018802f01d20224696400d8006003c0198035107a1cb42fa800d0c22172a1acc003006600d41ac88c9111e216c2f186a50e5a17dc34d85228d4b178c1ac88c11f52232442d800f00b6016402e805f138e172c30888708a471e1c10081650006003c01980350d4a148c39685f50af618442e589548bc70d644608fa90006003c02d8059006a017402f910f002244e443a45238cd619943c382010006003c02c8033006a017413c86a50e5a17d431786110b96148c4ed8373100622922e5c6ab20dd162600886ea895b00cc01a84ac89c31844309886a895300bc01986cf0da2126c13083d912b50e1602e805b00b2017c0088003001e42bc3d289e50d5644e44f642978006448449183351f8a0cdc49f416582ca000c890805d00b6016402f8011001e243c4ca829711d20d6446488c1110a3ea4857898b29124b9492c8988852f05944ca829700064484487872300ba016c02c805f0022003c0f79127131a1aac33f878b0dd62324460874110b63ea44c5829986ae1eaa14bc0032242243c19a83431f8a24b20b2c05d00b6016402f8011001e00bc01981650a5e251c343829711d207bc89386a10a7208cc4c6892d04c21aac1bb87ab11ae216c36886110c261f3214bc1650006448448781910a5e251c0178033011235320b2c83d1311003601a89cf221e27b2001c003052e162414c88c710b2178c4484003852e003400780030b12) (ReplayFast.packedGroup 6 0x3ea4a748944929b53a45394949a5ce3b2c2fe48fda4a629ec19e83770136296c4a488d31f8e1eec47e892e9293494c53d9077127a29cc2c89089147d251e14381a2928b41dc53949438b0a3daa4a0c4d724bd24be3dd892e927f00041818776927b421c83b9273177a28fc5398a77219a29d204dc7430b1a0de43d488d90f7e026c526493b84fa0cdc189493186ae16145338a4d0ada0dd44988a5b222647f453d4931a6aa16140b98a7b14ce24b62ca8ee6925710b420d478f8c22186c9728a728be317c42ca85730b5e21cc7d48bbd06f624ac50d45f18936125c51694df147d064e53988d30f76235442c893114ce136c52d8193145a160c2f88a750c363fcc52641938e2e064a2f8c8f70be213962118b4c89b70a2c3ac892d11a61eec47b94a5145a160434591790f1e1c5419a84e509b524d62ca859b0b3a299c52d8a3f294a5a7c5168a4d18ba29e2496c75905161e1c47b892d14ce24ac2ce8a3f1f66139439b87872136296c2a292b1249a3ff4506835b149a03a41b88e00926324b446987bb0e2e15e4acf492f8af21e32496c595125742bc48f8a72925329342b991fc924f4ca41c445fd85060c0c16244ff8e7e411442c924f0bfa13fc3af49259bfe0a7c7774923828234f248fc6c103f20df40dd9275107a42ac03d825e923b01a4907491b83ba078c162486784fa219a48cc37720ae3f2493b4915873a0f02178d02505e11bae1a186ea8f6b1ed4081467d83f249d41be88370cf9244e2e7872d0e25243e0ec82c090ff3d7c77985d91ed11f46395863121964e4cacd91070eea103c092817883371abc0cd46358d6a1a4c33c41b3836618d43e847e7a4b641a40eb81b907be1d5c35f959b0fce146cb278101023221fc2ff8488921b025404b801924b9242e3a5854522bd242631b85ec920f0304264490380ea04ca47fc33d06ee415c4698fc70f761e3447ec6f11f4d23ee350893891f34bac16248f5915a41b483344838e964bb218cc12b0631000e00184828bff000c2ff46cb80061b2a300c0030c01124e001849288e7000c239441b8006106a24cc003093123ce00194f88fcf000c3f343b980060ee2477c0032a650a3e001828e91d3000c7d848e580064032470c0032035237e00194f691bb000c84b48d1800643e21fcc00307f123160018b729173000ca4d48b78006436245ac003285522be0018fac9153000c9d248a580063ffa450c003208d136e00184da912b000c573489180063e5a446c0032201222e00190ee9113000c44a488780062312441c0031f4521fe001907490f3000c83144258006109243bc00320d521d60018fa090e3000c808402580060092036c00300d90fb697a83ed018a465c1908173249a1aec2db93cd06ae0db21f6c17302de153c92643cf87da0f3a437c32106d521b617d906d2c99083e10783aa9037000c207881a90d7365c0ae8e3285031c848b9402b80560a02430c6872b69217e34b95ae825b0004096458980fe1622270c49109c10ca63378328837f1acc0df408f8e36023a41fc71713a10c6619f8318890f02eca2d442b87da121a1c6c42b071917761a985dc907b0df443b48158d222e82409c0012415203e00091f68583000416042c780020b1a161c00105851cde0008736900f047408f877c90070d14aa4428184fa0a023fbc0011fd51f3634a968a8f731a7444547b78eae53b2393c0011f710c6639383188f631d0c8ee47a58d221eda3bfc33b2b850786001841303c243ba3b1c39d28a9179e00085e68e9f3b0c77381631b2d1bbe3f795768dd71eec7e3827d2642195c18941ad8e8606b2356c2f305d6036ca7546a586c23f1233ec003026219bc21495d48beb000c38494f68be3000cb0490a88bc7539c859932e8bc305747164521808a010426b874b0a41176e022804109ae528a2cfc4ab230a1204a5c92f88b13000c0fe94988adf0b7438942c580020b1229cc003288914be01380a90f71148e03280630c9913ee2fe888d08e113e600187090eea523c0f191ec89eb1c5c391903889e74e9c05a44f18052009c69244e7823e1fda272c0032c1255ba270c4170d5a11c2256c07b0efd12a6062825c891b3b0c1c38ea883eb1a8c0fa808d0465118e001870b0e2215bcb068024875f5294968438d83f6028c04143858936124458443599e36547c6b9434b89f61bbc27942978642035c1794279800601b486c81e10eed05e600180c71ffe43643bb416d85da08fc177416580060104881414b8e9e2b8a02fd34303223fc47ec405d8f321a841b3405b8d2624e202cc001268d013e35c84b326c100d634980338e561e6a018c0e91bb500be9648390802303a46f8400f8d6a052a006cff11f5213e2001c0032242017402d805900be00440bc800d11ba0594018802e801b05b40278165001a016c02c803100ba017c8938011001e246c017c0e91c39003e02e805b00b2017c00881ef0ada003c01780330d5609e417a82970d4214e424680350466242419a826106ee0e1214bc00f00ba016c02c805f00220a6414b88d711a6221442d87bb069500d633e800f0d56017402d805900be00440f781650e4a00c40178033006a1a8429c848d04660cd4130838506b21e9407488d71bce383c42d85d909590e161c687aa86b3003c3a086f70d5605941b98377126a4a0c40990c084f3003c02e805b00b2)) (q (ReplayFast.packedGroup 6 0x25cc69281471bb525ce0a28e311a8d25c669f8e311b9d08ae10c822a92df04d46a1496d85060b124b5c6692b3125264a4807685430a846e48dcd0536373a4b4ca1d2a5a31fa43bc029005a009c69547d38d920a9424b96588bb3392472a85d91c6914be0708876884f120421383e4840f1764103805a813b14bc3e9809c83a7010c0e9806c85430a8414e829f1d3521ae4358ec292cf19ac0fb81ef2455258e4b18dc292cb04340878f3092c736f40a88d788153363c0548d3a8bc317846c9493f8e9a24fa2f0c5e11d7925860ec81df05891d9633f87170ec9257e0aa8f1c92bb4a3475c495b83f645bc12c444f889e508a055c0ab015e34824acc0cd01f1255e08781071c5d255617f816492a701fc12c49518d425134119494f8a0a26924a6cefd03823c324a4c4450936125c5b5413b826e04ec6924945a236373a2b7c5110add10ee3329130886b10ec4a28d73086a35a24a2c43708723de221dcf731ad610ec7c54943880a11b42348dae927b0b141b342b18562009249acee5028e352a20ecee50272377a1a3c34703d21a3420e8312926345d42c28de4925f15142e247d1944e14a451447b5800217443ab92e08bff1d243e845398242031429c45e983de154e2e7869d0cf1115e0008fe8884b1b04922440d807e17fa179c10f02223732121c45725a1084e06386df082213220c1c1830486010c20685e91d96084c212942c852f4c5c9c3425f8246154a12bcfc524ea0a2c0fc83810ea61b1417582f304ae097c14b811701721ed48c541ad84fa0cdc39181ac925310b4217828e8de71bcc36688f4924f433c1c7420389a6080a48ccd991f9210ca47fcef31e4a0a7c70348458e86166c42242038afa080a47ec585231123de2478a408e37126c38d48e18aee04ac22047fd9f922ef20ebc04303ae01b219fc7fd1aaa0f1202fc27d067e017a416c1411bb9205625a84af00d91c96392872915bd1e3e6a08eab0282374238dc49114791a063a486488c570e149318b38870b0e1457c849715e517d67388e8d0d9a3a5a2f8c5930b1e2f52270c595276112ee1d88dd2849b02245044193849a45ac33c405b80b6286c1be819284631d0c2cd87a88137234c3dd838880b7494c53d805b14ce08c453a809b14b612ec53c85f1149912ee02d84bb14cd08c602d8a67046229dc4988a79097715e447e423183260dcc9298a7b00b6299c2ca809b14b624f4469823114f21c5c19e892e84630cec0c9837324a629ec02d8a670b2a026c52d893d11b61f043ac838f05ee135c506839524a629ec02d8a670b2a05cc673405b8462064c1b9925314f6016c50684bb14f21bac45888d320ee29cc89c92e514ee184439d96b08977016c506925314f6293425d872b0cbe29da25dd3590461016e118800100b64d6453c405b8462064c929805b14ee0a0c35d800106e629ec47b833d097628b440a94a50b06108c52d88e10b364cf225dc71724a629ec3458faf224623045398fa9245a426c52d405b8d7600049298a7b11ee016c89c9151249a29e4539888d0e821abc526827311fe15ecb438a2c8463494c53d823114ee29d425d8a5b0b361d0c2fa88db0f8223643f888d31f8e235442c86ab03260dcc0958d99141a0a0c19d878f258a059c1c786f101ee0bd43af955f0a0a4a8c5394231a4a629ec25d8a5b0b36064c1b984e1046229e2270ca7524a629ec25d8a5b0b3617d446c87f111a63f1c0c9837302563664506874d249a0c0c14181670a9a441c07b955f105a0bba25dca750bea235442c925314f612ec293854514ee293439d871b0f1e1d7a25dca7524a629ec355819306e618ac53b84bb14f21c5c921860a89771d6453a85f511a61eec25d88d7109e5294976969f145a0f1c2708a3e8c5729d42fa88d710b6494c53d874b123229e4a48862b145a1844340966309225a7c51f491994ea17d446987bb1f8e064c1b99243264e22cc2b695648beb494c53d86ab03260dcc2198a5b123216742fa8a3e9233064c1b99253177a29ea25dd253126a29ea0c9d25314f6064c50d837b067612ec1b68f3c897712ec395819314360cec9298a7b06f61d3452684db141a0d9c0748cff01a637da416c1d70c9112ee0c98a1b24a629ec53b873b097629e438b8349035e0ddc32c8a4d04f615fc4938fb70d5e25322fad677128912ee53b84bb14b6064c50d833b24a629ec1bb873b0256166c93996b911aa234c46c88db05ea0bdc42c8fc70fe21f0450683152af6059c0b4839105061bc40f380f701320984a74902305d2096c5398707035255ac4368a3e897712ec533925314f61cec0c98a1b11ee1d64095858509ae5a7c81e9479147e106c3598919141912ee0c98a1b0676494c53d85a10bea296c25d800d105112ee0c98a1b0676494c53d8377071e0bdc50684bb094d17d69298a7b0326286c1bb89288327064c2fa8a770e2e1c7453c86a5141917d647b874d03261c542fa4193929e064a2fad275025e04c42fa88770ddd064e0c98a77105a29e452689430ae615f44a449438e56494c53d894314ce47f452d84bb26b92526516949114cd20b60c98a7706aa1e1c26d8a0d06e22934149951889b74c8c97589488327494c53d882d14f2253c8e884db14b6247c0c9909a929f494c1bc8a7a905b494c53d83791f8a0d8450682f7066a494c53d873b05160e3c416882910b2) (q (ReplayFast.packedGroup 6 0x9b41b343dd848e1e548bb4279807e09e2123c24700e64e8c0bc8fb32d3a50dc36383dd08fe089c287847487bb107c2c5898e848f568c039969d27460f7403995a3231a4e8c123874e88eb01cc364837106da11bc3a5880e848f2604123901888df191ca1790bb0ab5117e0ac8d96872f0e5c505849716dd112e253836a87bb162ca1b898e83a73b9476d85a51dcd05e63648073081e272c1ee81d32602107c225803f08f211ec4fb81790ab61b24113864688974cac43541798e96152c0bc43dd822601cc0e982451391074e1ee8073081e046402080c703a6229445b855b0a2a44444f643dd8a261b24039840f2602272c20f82451fe908ee38282ea80e701cc1ee823b0e690f7603986c91b661f248a243978936282a121c16102c63612039c17300e505de14589f080e701cc237839702ee1b241ee8413285e5304aac92d10486402ca39806702321a6c2fb821d0c9a1bfc381963508950f760bb807308de0e5c20986c92982019c08c864d0eaa0f742c587950f2e135c1e985250c0a02021eec1770d920e5c23784132982019c326811900a65564a1794050b0e1a6c3aa903509ae108c844860507ba4b4c22f852f131617944bd4073872e104c23a846f280a530408c807288eb0e5c209846f280a44ca237c3970eda1dcc3a5846f07a601ec4e4856f091911be1cb876d0e96276402085112ade11462b5842f11c90fce2fe836680e701cc32843d3a5c604cc191956e876b1d443d9439782ee0ed4364840f072e50bc2ad8119024a019c3478239280a272420784cf089a114420f8fb314461c2c23a93132402259c49e43cf826a17d21dac397285e456c4c4439782e6152c3a5854902ee13f450e85110a260f3c4cc86c913124bfc218844d076a02a41f984f11bbe3ba47518ee71daa3b346cb81cd08de0e5c07389fe876b262420681bd0d92196c23384f11a96377c7518ed51d9a27fc05780e707690f3e2c5872b05b2441a1cbc03d0f8a01343fd8833072d0ed601e83ce872f0e5c1da83d2943b05dc3a586c913b2262450e89c91447114432d847b00f611d424383250a4a1c0cb034a1d8e9613142c584d70e561e5c29292e3247211dc967499993324a421b7c4a706dd26468c589c8841b4bac4c74177841a264408c8a1d02ee288a516c3210e9d26464c88a1d02e6083408f8a23a98226224c8c20d27322642510c7dd12b126460b9942f13224b444c749919fae264250ec20d0d923f5c34747518ea215ba107c6ab041d1ab638886ac8be316542f845ff8d2617fa425c33d1095286e083930c936b03744da4959820e256250cc773287118d62e88634890715142414a0d8e12139a365c03f0d9505e620781788c170dec30548df86fa237a27dc6b109f5282e5f084911731280e7888e7102b63c724d4cd7504123be23fec37b0ff9106e4d48f62841b1d2c10694372152139a106c74b1406083406a94d727324adc9fb80b5045a5a6c26b856308362816437874e931b25144c64a0382e6263a500c06d118a246a4bcd02512f11ff63fe831493ff3b5441c8ecc87b307cc1ec463f8e5a18fc3bb49fba3c6512429249f78dfe5852246c48d1d45196e05d865a93e719cc336848493e3408c1b349ed8eee441c000836a8857383c7088e1d1b82141c21549ebaafa459c2b349e988261d9c2ab497992f2401a4f3cf8d25de3c724cbc997133a050c4cf49e59c3a050c6ba4945a59602d49a2841f2c3910862e985d10ce619b493d426d84da09ac036413f93ca10846ed813f1b8510864f28421128927966e784211d65278e7718e6d027237724efc1d913b52776a56897093b70afc0d349af827226ba4ecce6f1c660554773460f8c1e3b924eac1190206250e06d85648887104c86344059286110c20249d38e0a0bba4e8c36d06d608a416249bb9376377a4e7cdb71cae057c7cc40ad815a02cc6cf49c99c663b9c0af8d96938f367c78e81631e2115662078558938b048c4be816e815702bc0588f1680bb01741b540a9815602a24e0c5b5098926fe6ca8d2f028654e24dece931c3604d46b9496f9cce25bc6eb49bb828a3ae24dbc291004926d603a8323026510860a281391cbd0f06232869f2362118421083c093673ae44d8ce6f026e377a4bcc6a3043a19e2297c97906e1107620e8e6e80e700fc98a80730a5d26be0a181451a6926b609a81371ab508d635182348d9b396c71b86cd1c9d26a63668f6e934f0cec1a6835114092696395879c92bb257475149a3812e04ea4d0ce6f1c66054c761499f9a9e35dc3668d6a933b26746f54559923a15624cece1f0d9a384a4cdc091045a40924ccc001055e1dda4cbcf8b1e361b347cd44ef9e3637ac2778f12932b0894a8f4993881e133a353c6c90ba2173c35387349323263c965865084f302e413c498f8bbe3b924c6ce2d1b260544733498b8d920dc41b69597101e0a142e88735123619224c4d00f1d450aae0cf85fc849f0aac8e340c983ae093c0644985a2ce15aa4a3c33b06aa0d4451042bf8586251c15f498186420db24bfc283058514be387870d0a5d251609b8e6a8817102ca53406b80d625124bec06500c2155a4a2c0670aad089e11391368277251409d8d331b8525ee389822b03ea23124bcc36b112a413211bc6670cea08da4bbc079012125d65b28bd716ca12445c749738cce19d411a497192e2) (ReplayFast.packedGroup 6 0x11644bc43cf933a0f3c4cf46898cd219bc21195268cb7255c6ec46398386072c77d45338c7214cc5cd4639acca30ba0d0c1db034114b62968b710a662e222fac52f1dc1055e0ab85e502a6360a2f4c63b0c7201b2213d16b0dba08f20abc1570bc9086e213821b2969109e35c8485296a18c421345e59b4e39f40a88e448bb70a349c545b18e9a110a2d2c74d13a61de22d1c487003a51822a5c76f0ed21c4a2a4c66b0ce21b92297cee70b4e3b6a296c52d0a522dea287ce6f1b2e055c76144e98fa2126c528852914bd086e2038480813f027c10d44e189c230fc2cc8be089cb28ac38d8a6a89c71df43bc872d26990a76a378b970afa304a14dc29d0536378a04fc09f09d213ac6fc448f93763b9223ac6ff28ed11be36385e888af0304968439780ca5a3a0fac39703e9112e0dd82e888870004970440d8cd60962205c59b07e70d3482843dd84fa0cdc37c43d58f0a219a1dac3b50f3e1a7c35083d38f3a1c0c75c962d126905f60be8c090a5a14a461843b5854648dc61e8c79075b166c7734395872e31ca1b7c68d07590c2e7e387bb068d0a8e1518ee486130c2c184431383b248aa151c2a31dcd0b7e3a682ee8547168c77042759212302a139d345012a52ec03c848484e35a34a3989e284db3a546ba81351c39091e5cc808914e108966ee8d49026a39b20facbb1091e2fda018c0311085074672995a51d2105de7b683871e6900c6209840f0dd1004e85b854b0a9200c40bb872b002607449ae847483a3176c0bc40138e9605dc395956f09ae004c03989b903a248e445041d182ee004c03989b90e961cacab7827b0062152c2a4826d03a2494c63941d1967229ac0f48261066a0ddcaa8831282ef00c41ee826f02ee00c41ee826f06d9004e00981f503a2004c018854b0e96152426b880f0bb6087e0bc837083eb1cac9ae41d180260c3c018807300924e8c77341778e96135c4078370802705dc3a5854903a2454c395801283a305dc1b584d700b105de018817704de00c4225874b0e56139cab7821f07e50616138827300d905e613a827700d905de018826100e60cd40bc803102ee4e8c3a5872b0a96152403984d72ade24b413d89f516ae0dd422182250ae62ec42c38ebe82ef00c41308073066a05dc0bccc2d163e0de40c24177866a01cc018826102f2149c0bb4179993e2d540bc8185801a423a0bbc571072a4acc123800d118100c60bb89c3006105de3a5803102ee1cac8a985490027135c27191e1076a551c009417780621d2c26b83d503ea0dbc495836a806300c43a5872b09ae1fbc3a5846f00621a4c395956f0a9605da018c03109ae11bc3a583350a4e112c4078185182a304c0f88abd0e461e2c89188c1181a3ea4866928f177506163a584d7101e0dc443d81d10b2a0de40c285790a5d08562bc85ac830b58840c241d198662b145e382a30b26143c2d641858b2a2f145be928f091e3f6a018c4d700621cac9b7874b0a9611bc01886930e5655bc0bbc1850d761b8c37387730c861034869825505be05da0c2c74b0e5655bc8bb82db094e454435d83672886061442f403189ae11bc3a584e507a644340e8880f042a00c41bc838911823ea4947907717b218c4b24836e80632e5c56c858b02e6139c2be8030842b0f4c88684e508de0cd463c8be117321c8410a868b0f22232442385a506df135cb1d41d187a64434272846f066a0dbc1bc81d10e42115c5b1868b224644e45ec41d18a922e5c59e8bdf0d66167489c8c6b0b9a066c46b88851c5629bc34b94c503de102c2b7910f276a318c0e8823286df0f4c88684e508de0cd463c8be117321c8410a868b0f22232442385a5298a0dba2d2cb99081615bc887848b10c2319222bc09b251d0f4e2378423169a1d2c0fac42309ae15ac1b5836d0002115c0fa83d289cb11bc29384e50b4a44342ca855b0b6221cc7d4928f215e44e45f745b18a4e596a2d2c4e509ae11bc29384230d2a452c2ad8b4d06f2165419a85a50b61156e1bc85950ab516c621183350a4e20a4439838f0b5a16c417a856d09163f942309437136a27422d2cfa9001a4a3c58944e589ca0a8c4f044e588de1394225456f8cd219bc373455b8ae214be2d687bf24c914963918abc8a1f230c90d44f18cde10bc4b593fd0dcd11d6253836686130c24036446f87ba1cac9ae874b07ba1cacab7827b22ee11bc039833502e624b459c8c0f17260ddc095857d08824f8c53580e906ca2b52237c74b07ba1cac0398c7309ae45dcab78bb104f6110c3f78b56888730b42b9833506ea23840958315150e208c1b287e923990f76039817308960c3c0248ee6872b01cc2938c73193e30b4151838911961efc2d68049061e112a13cc01b2c01093e9458d72848f2c7c59c92b311961efc2ca85ac80bf1a2402f42158af615c45cc417986f62d52039c07302f24e8c675417982f23f5c0bc824700e61b243cb827908de0854ab54225872a11d210fc1d9049d05e612380730d924e8c0bc821f08de08941b28385a522263a10fc74b09ce05e403993a3043e26544c7421f8706091a0bcd18104f2091c364807308de087c1b187970f2a4e8c0bc826107ba110c8278edb0d9225241cb838510ba25d2221c4132982110ca5f81190eaa27ec2fb447fa2ce08f213cc74b048e1e54ab785db00e6152c2a482792746129c3a78475863a)))) (q (q (ReplayFast.packedGroup 6 0x49fc92b926916f51886ae985a885f31cf417c86210ec1186600184a7156d118e05a84628c2f1fa47d245d5a722230223fc4190a021cf42e740b9800602e423f45d3864221aa2e8d2eb01ea03cc9ef80610032137c7e980a50ca1173e354953a8023111462a8aeb185a2acc8e280108b5710a4ad845a5931226cc4ca913289232ed42488bfa8aa7243453344858d82154a1cfc4291fa612142d584dd0ce20e7a2aacca11e4e30ca156d1331d8602d41564463812a025c00c806102061942148c4291fde0a44231451b8b560e7a27cc003287d127e001935c893b21dc7568eb11d3e27fc0e195ac88e7000c9b744218006157c91c43c98e0a217a1cfca7b12790ce6001936f0ede1692156c3730a1d08fe19b89ec82af04a40ab417d8b4205f202ac70900a908de5398a6e84430cf491741718e121ab208ec28508e5032611f80c881c319dc4a840c78e0613e202ac4df11bd01164ee813e80870dec48c400380061f9200acb75042e2dda001c00300a633ac028945f0006200400a8055008a010c02085d11a363324110894f1a2501be063840f116d000e67581730c661fac2c287070e1a17442e98ceb00de047408a80e100061b2c40689f30a36185c1f14003800604543398675261e020a08ecceb01c24bd403780e1023a19d43878331084208dc08ec01507920472070c06f19d619cc386856b073e0384210870f12e65034061901505850386387836d06d6038406186bd202a0b12070c6750cce0ab419c406f80de0384675406f99d601bc2c193f280df33ac399806e81c30454804406f8e1a1c1c28f866d0f5e01bc38785d10ba6038436a89f307d220c44028171074e1fcc5dc423792e608dc9fa849c8843251c68343c9893a077c24f411d86720abc08e4339802a19b42e786670ba21b9c322873527aa11120b2c40f0b6a4c02009c5450025047633a8667243e1fe200acceb02e61c1c386870f0e02059400a94370791005619c81650e0e173c2e887010eea1de487381e3023a469c00a88d086730ce42e241658ce61c342b187eb02c90e7e33985d50ba604c445c416582ca16e419cc7010e0e1de41cf877482cb17142108a890e0e173c33385d10e021dd43bc90e70672078c8d3912b0986523430c81651062161438387010eea1de40f1855506121dec4c14555912a0dc2156c2ad04651086339870d0ac61c348968ac50a8a1f24383866d0f5e01bc2da842125a22c6c95b8063279a1a9c2aa8d1c900b20142ce8cb0958b1f943838701158a02f480a8778958b1f24a5585c48f931c04383870f0e1a0f221cfc1210cda199c998816f0dce1f2200ac01500a603ba02bc6930f35015602b8055073d27866b789e11c292ace222927f193d2abe00f80ee952f191c246494d889a162a171c2e32c9518e631c894c95274fbc4ae4a8da7de1232544cca319b2050465a4a85a7be263a2fbc5230c8a02442fb801d2a852a067f08798935f26bc693813d1b8929fe37386e914fb1ad4325483989da20e253dc5d108524a1a533ca671d7129e63ac82ee94ef189c81b4a7586420d9a539c74b0a8a4942537c74b0e5600cc009877894db3ff49ef929101ea01a45114a67ac8e39ba4b3cf331bea050c6a8414592ce299c0a381451a59299e6ad81431c01296e25985bc94ab21bc2464881a9561ca2084c1091101293634887368cd719ac88f4a458d7216ac3734187830e5742521c0f501e60184a2b4a419c2e05046b842f181820bc251fc74b01f9288e26b851d0a3e1d54455492392463a922d3c5a710ad1a263398688943b0d3415249f7843a08b433c49579aae27dc73b465b8c560ddc0fa410b92ae196c0858dbc94231d74adf4137826e3aba179c2f31d4e04346ec4a0b86aa28424ffc03b006e366a491c9231b990e569e080f525224eec06941f583ea0e5209bce67026e375a4f8c34d13e10b9e1fd82e681fb03d4079929101f90a963e982a48a0b3d4c2828e3e8fa716843e9923a93ef04d46fe49f59bea39cc09a8d5093e30cec1aa8a9693db1cec17b827d06ee2e4497845778aee15cc5b849e1826a3a3a2ffc6b50bfd274e9f289bc939714042838e3c82ef05dc78e49c38e2e1c8c56549bb86aa49fa4dcc3552d6526d613786bb2d0d266e1a68af0933307e4860498b8162209a4bdd3df12f34b4439443dd8e860ddcb2683dd11a5210e395884292eb14ac9af47299bbe1ca475c4929800224a24b3cd731eb2050470d49499ac63dac0a18e0a927b514c240493592d254c219fcea1067d24a61848778924b0f3415c44498892289a105c20b17d12396aa29207003a008c1cd887491c31cb464648a19e923d142818e3a90e71d3492684e7232d219e9ef91b690c3140c2808e4c90bf1c2c3bc435984ca0d6241bc42f085a20dc012485d9eaa39042818f5a87bb134c1ee44fb879a13ea423c61111e9210e02e89a4905b233c3c5868d00b51d9630d8764904703dc28645258e4214923fdc6030ac9116e03c845a8e5305046a543dd8e520f723e2c6bb04de53c23d9c741186d1e7600c80910c1d1e461bb93bd0f551e164928f20850f0dac1b68287032a0b123bbc0e9133907f675a882d1a9106260fe82910311027601b809c8ea30a2c9c5471b8cd219bc37046f980020b0c372c70b0eed1b762b5892907911a3e38187090eed106e20d8f1088b311644cd809688b3) (ReplayFast.packedGroup 6 0x7401180ff0dde234439b863b0d2217cc0ce81d903420dc44ae422f89ae59cc06094ab14de4b643a78729094e21ba060c0c108b102a67d994ab1f6608bc97587290eb2129c976886f08f21d3a008c08b04a200442e2849d091612cc21480a90e763b9c2cd8c5306f24154b5b8c4508de298a054c3ad18ad022e128801108ee493451f8583090651240458ee70b3a5a5c5e2408ba56203fc2c1848328921714201924d147e1d2c27e875b0b4212cc25a8fb308f2205444894ab07921df431f82f30c12022c45280a888ef09440088477093b458477344778b8a1d342c184af096a22441e4948f09c6244c773859b1716301c62283b11d9909460088251094e29b43148dde84a30944008855484a300442c18bb71866171412884c3098212cc5fe847712164ac439995e5191a4bac31484ba88ef316c2cc924d0ba218a46ee42518022160c5db8c3304a2135c24192b128924bac2538af10c520d346e78dd306d60ec447087e484a300442c18bb71866171462d924d15e21744314834d1bba37646e785990a020dac1b88bfd1baa12d42149449203e374c825957081f71d1427d401184a2171400880fb0552114eaa3867481f709442e28011097a130426184d701f6129c3ac849f05524d4428f87370cea03fc34888d10bd217cc0ce837112f50ce6390871f18350ab62ce8b6a8553135c25984c10eb24bb428f83e301fe1c3a128c0fb0b8a004425e84b30982130c19c8675077a0f841288ee70b3616745dc89d925d65a5a128c2a904a2468415680b50ca20b4c28742ada2664bac48c89a084a31b7c36d86d724ea0ab4052825112b50ab6328850f25d60b84b2586bc85530aa493a82ac867300442e284b314de157ca5589c90e9e4bac1728729088621ba158c1f90db10ab662c8bfb16b604ac74383cd290d0aa662c859917f503ee92680110b8a12f426084c30e9a22441e4877d0db61b5c249845305520dac07d8a6685531df436b86db0dbe523c3a68779055223bc2b5837109e2179c060833885531584453897a81834bac06040fba7be27fc07d8ab68177094c0c940118b0600442e284d701760aa42538a6d018252ac394875925da100c2648b4910de2a32154c0bb0022135c2e284b508523f4c253897b0eb24bb423b836b06e21f948258736845f147423c89c8817702ec00840a985d602a4437822f1246282c24e40bb8b8a120c958840325d60ab4264890701761ca48998a050e9600043bc82a912e50ab624185c50806135c25a8fd308f21ccc502897a818344cc2b580c112ed00462c18010845b0de482c40118b8a17dc41e80110b8a15b425a82b109ea17443538ee7226626cc156859b29764afc116833506d60dcc53d870d061e23040248fa910921f2c62546a792f621bc35342b18b8a12d4257828305622764975895515110ac600094ab0abe2a5c15884f90d4f0de476142b18e5210a4178832113021a9c1584a97a5d64fec96c80d1139201ec099837d2a7e2a5a41ec5c5107a17da544d13313660b1411494ba8023171400885f7ace62a244ec92eb156511662b5916b0ca100462e284b5095e15b441e8429158a19d47e989d9077a1c0c38884df25d6040c4d99133022e0cd4a5d8459045208b44e8835f0d7e17dc90280111dd25a5c5864ac5885252ac2af8ac52a8e0ef415892eb01ae1ca4099836b00f6000427c874e8563551c13c89c90b4601ec23d82b1051e034439482f106d60db4000822b05960b12562c12f158a4bac081843f0e523b9c03383210e9e168c0ba8ee11daa193428091a118b12b161be82f0907b171425a84af249a1d3444885d107921df4a478fd329562adc41e836b0e5120f6a478fd30efa1d343bc872d025e040c41e8dac956f0bbc09381d685e33b9c1788e329567040c899801925792a265379267139129be05d918a85e30584761400380060bc2453c003114d27de00189f688b3000c22c4873800621ca2a5c0030a95109e0018426941b000cb5149d78006275a3e1c0030f85110e001844283ab000c0ea49ff80064b3a4f9c003247127b6001944093bb000ca9342278006089a115c0030455256e001895a8327000c0c9429780060a5a4a0c0031281060e00181829347000c90042d980060b62377c0030ddd260e0018a0c894f000c25344e78006139a229c00308a508f6001823c8933000c24c4973800655ba4a8c00320bd034e00180d2929f000c84840818006020249ec003203124a600195fe9233000caab48dd80062372486c00326252396001956a91bf000ca62487b800621ea128c00304a122f60019414916f000ca4f48958006525a407c003101d217e00190249063000c9714805800650ca165c0030595200600194628db3000c36c47f980064c5a3f7c0030fdd1fce00193148fd7000c76240598006016206cc00301b1136600184d88fcb000c94947c9800622f233cc0030cf11c4e00187128f5f19fcb31477ba2661cd697589d88e671d2c494470f83662342386d27f266e1112305c37b05021c8432b865d0c151c1e9c7904913751c061aa837929b60e422aac5551dc11b56824909a8d971aac3578c908d7b0db44d146ad809242ba353c6a72a8e55141e146a791ca30d22d8c0030b6119d600e8023085a21d2339c0d723764bb408146718852556a336c3490ccf182c37686f12589118e95b84628c67)) (q (ReplayFast.packedGroup 6 0x1b4c14e4505953a0d3c00a429d8a8a02fc3be86e90982130c14e889087c71ba426084c311210b3e619819b184902fe32080bf0c62151424192b11156035c16783e3003a535c099808b022a51ec998861e859f4ac405f84b3125e09fc08a80b709250ad6167851e817f1514290405d866a0afc5054017802e141431b85830f99005e29284bd002e160c2e3401780ba005c2828637276e0ad202ec505097a149432185770b8a1db42a280bf2d0e1d3431b944f0b0654743b184430fde01744ae4577911a1712292c0bd136a1f22282c4bd0d2a1aec37044e98d8605347ea44c981161702049c09300ed0f7e30d86131689024e04981f086df455c4f6429d8082457213ac7110e0a427c9c08665059608da118c59d07e507c613a8b1903e208c455e9253182a0a74609852506b6247c8918c0c853b0a74607869304ea2c6433e894e853b09d458c829d06c6292c9298c152d6e1d0448f8c0c853b09d47e28b1884630dbc1ef829d182601dc0f88355284223047d4837904610f7e13a86a516310a7613a8b190d4a132460a82751632304c1ef8a4b050a00040fc844b17fe1d0c84d96b711a6303c3dd89d7053a21f2264c2750bd62c621efc2752a7e2c621eac4e7058509d62648abd24a630541ea837b04ea303c1ef8bbd1826236c91a87c11006292a1eac59b09d109d613a873886df494c60a42758a0a07c41a4827500ee1c5c3c583d5118109d6282834909922af41bb9139181a1abc1b7821704ea292a2aac01324991416609873909922af40b9833b094e2ffc2cd87b11d6a0d9452544e9894e2ffa264d253182a0ddcabf87a711b608c2225c74b12e508c683b96b5181a2eec844823117fd0f7e1bd81f107aa2304993856d07be1e9c46d928f21362eec7eb8bfe87bf04ac45943d586f63ea483b928f213630340ba8bff07be2eea1d0c33d0755078e36081bb0c1a4a9422581e3080e22240908871016e09521a2c6a90ec908b6132822d24a628da116c265068a284c11681ff094e0cec3558a0704fa04ac96287910e82167426b8a2f0fce28921a2c22d03fe0d1425385a8868b09941be92750d4a289c9ef8a0706f203a4705422d868a09945098265045a289483388d306760ddc46d87c111b21fc47e385970d5604ac1c7957b0f22059c17a866104f603dcaaf86f3145d0d161328379045a289483388db0f8223643f888d7111e165c132837d24ea247c7e2828b025228bc19a81672ca60e3c07b8a3305ea4e2a116c265068a1d0c13083a111a608b21d0ca2b144e10a436384fd0f760e2451a91750b0a1c0c388870909be55f41ea813300f607ec2d582591fea12bc0dd83a087ab238c02a439d813245921a2c2650b1a414c46c87bf068a16b42b98a26868b0d1427e82650d9213a21a2c58d0e8613f413287d128f907fe26481ff171616140ff8b8b07aa2a7c91a8a2900020e745c6834516c21accb2e9631066a0d845c3850515ee00be13281e9005d0f561ea85770aaa2e222bbc3d515ee0e745c6865f16e10f561a28b61073a2e341ea8b891f8a0cd417b859d2d710f560ff8b8b03aa252c02a434583fe2e2c4a5834507aa2e24280c05503a90f561a281ff17160f543528a9e87ab0d140ff8b8b099214045c183d514521a841b189308a030d140fc81ff17161a6447243d5873a2e3439d8345123e3cbc5c2434583fe2e2c264858515ee0e745c684c906f60d145c4873b03fe2e2c8d88b830a022a7c6cc881f07aa13448ba4501873a2e340ff8b8b000248d4b188a292d6e2e1a1a2caf7073a2e340ff8b8b06ee155454f923514520d147ef8ff1105214040ff8b8b0b0a13222aac1ff17160a5426485498b0a210a1cec4c903fe4de45c541ff83fe494c5c642218e2e1cecb1241ff84422bdc14583550a920de42aa8b83073a2e2438b94db092a2a7c0ff8a290d1a247c8918b84873b1d34887891322be0e746f7455586f2088457b8355042e15522a4cb8704422bdc2a487410aab247c5c2454996e21c841bc962484430d241108b870cfe1aac333422182560c3c264894b0442212c2ce8b8308a62d8434895cb096609fc027842911ca514c11e85488687022c2df400d8b2a0dec1a1800d0dd623044698fb48a030d5c2aa44c989922e24280918317191556aa48b868a0b0ddc3528af68a032e0427dc595210513269298b8d170215dc5c0873b0eb614b460e4147828e34ba1a9c35323be099480940a38f0e032404585b509f625f422980a313b21324a1389b089f749d41be84f1a84a0bc2051d4251392462c0518671051e244488c81252abd13264be89d9122e541475c86710032137c1b580a508860b9428744bb8cd6096224ec4130e360842240c51909021afc88c44798e3615aa23bc86f0ea10326045854f0a9a15142da858301920df402a927508e6499c3b8875081931d34273878701921dc4181836b13661ca42af80750ddd03263c380c906d626cc1cac72916362572064c74d00020a0c49f839510e627b44e880c888b313644c443ad8d161a145ce43958e9a00044f693228193032417742f38f8a237c8b590d28117161404542938e621d5c3d2425184fa03a49f1422f86ea11020d0c74d0729067680087f72509030644089b281530a4c394408ba4a60042011c8a113961412008c0110b8a022c2c180a909ae08bc26080c10eb2129c154851f26a2) (q (ReplayFast.packedGroup 6 0xa0c38c873b06ee21643b082f505262df400a872725d6557a149cb7b005e2dd438c873b10b21d8417a8a0f06ee08fc54e82930df60a0c2248b770f6a05d4aaf83c70a2e03dc5b8859b0a1911265bd8859047e2a742538b7b0d2600bc5ba87190e761d7c5b8852d11ea07c42358b5e85271c6439d87830dfa196426884430f6a1d645bb8b710d5e185427f41af80022a740d7872b047e2dea0d7c001005e0ddc5be873722721412017c377005e234c0d7844916f906be1bb833d035e41dc5bb87570f4a1c54000872d153a2dec13e873b0cb100be1bb8fc70f7600bc5be833d11661bac1a38129153a289c23e9545121210b4b058632805f00bcabf8a9c805f0a4c5bb837720ee234c7e3802e88930a4c83b8b76805f0cec1bb844916f21aac91a802f144d1a9e1b287b888933f7c22446a5953a0d0613e8341258908be095822e8d330bdc1ba92f32afd1a56ac189e08d0b137c7e94675850625ca250c69f13fe0ea201fc03f09410c4601f831083c700fc0f14501807e14021a1c03f0685148601f8520837b00fc0de44c9807e1322229c03f08a50aa601f82a8802300fc00840a3807e028a045c03f0115032601f80c88ccf00fc36e4451807e1142331c03f0ce901be01f806e8a7300fc29c4309807e0c220c2c03f030905e601f8178843f00fc10f4661807e280231fc03f1029031e01f80c68b1300fc2c4463b807e206a30fc03f28b1078601f81e08c0300fc3004493807e124a08ec03f0239183601f892a893300fc24c45f7807e23ca002c03f00090ee601f83b88bd700fc477428f807e0a3a2f4c03f11d1015601f80548bcf00fc46e45cf807e23422e6c03f1171171e01f90f08b8b00fc45a45bf807e22a229fc03f1149145601f88908a2700fc44544ef807e221a20cc03f1105105601f887887eb00fc43a41ab807e3b4a012c03f004901b601f806c83031c5c33f8789118e2164464885b111e1734354861b107e106439e95352b0a13bc1fa86cf02221054a5e86630f9e06040d544ef8d52186c2e7937d0d9d0f7e30885ed07bd132e9bb94208183030424744bb93ca3e62252c15d1c4d0b7e35d84ba80a7507c44b85ca80a31a6cae7404186060b7a01fc05100a605bc01f80411391128606e89b7026511f6aa59206862300044628712829b159c2b2866f02990a9e252831115da13bc03b937915de11f426594791582128456e9689154e0f0c15344ef89961294a3c831115da2b042508add0ae65a2455383c30762494c7bb859515dd1296250831115da161c26589210b0a114c1e18add15822a9c1d8807724a62bbc2ca81731d9112861888aed2362161403b8173125a494c577447d8b3616745658fd715690c4692984cb152a04ac1ba831115de587c2ce8ab511ca079c1408ac088d710a413f823d225511a641088d70949117621b898a8873056c0aa8e3888030de41ba8b0487eb072c0e786d087df04ac3fe43b7845a4cea1d9c85f071909ee13d844a84eb1cac13a8940874f229c4ff42e78ca24bac88b41bd8e561d2c26b86dc831f0ddc40140cf87f64c1a056d42f00263fe2004c0091d4502ae08f9427019e3ff48148511088500260048172805b033c9844009815a002478c810f005a37aa004c0ab140602b40048e3705ba06f4a13818e837b02b40048e370a2a144438980011ffa063e6f5810d05a63c32055c0ad0156002471b818f1d464bd46f5810f021a3c64786851105a63f54a3d89c6831f002471b880d1d4502b675182e71e3216ec78b8f1d001238dc0c785131e2a11a41f7803d0a2202ac78d85a1074e39c497a8deb00523f54a3d80ad138e0b4c1708639037a209a173c5271d4602ac2de80c500124f9c71b41bd886210e42f340ab81563c642db8ea28157002471b80410a4e022c05584fd031f002471b880d1ce23c749c3801901b606f4052c0b71fa60292055c0091c6e0104293808b0b723c5c08a83b325ea20348dd818f1a9e02ac9878deb021e00a41fd8f1d0a4e002471b85a1057a367c23689c705a60b8431c853f05ce209c78f9699086257621d9c0091c6e0104293808b1ce20e9e78e80091c6e04540ac930f1b3d06f60ac8d9e831f4fcca52880c805b171c004cea30012257c738400980124bd46f54009805a3c6c2f585c528f619c43f9947b08fa002478984010b8a00b422e9448805b002478985c50b4216dc78e8f19005a057c6cf402d9e3a4bd46f58f17016e1fcca3d8d4f0d8e119c055802d0862372ca34402d87f6140c06681070fc21282004c3a725ea0024b4c85b709dd002697a8deb020e171478b85e90b4217dc00487f31a9e02ac0a18f1b0b6e3c742358f188013171478b92f51bd6041c2fb85e907ea00b401c85a1015a1284413885510a606f43ec883514360edc1d98295031e002477593050b7d17de233947b1b3e11b478e45eb828616fe6a785bf201117a621884370bcf4fcc6a745c5818a3c742dc8f1b0b8a09746f545c582be050c2e28d9e8b8f4bac71b45c58fe6353a2dfc1151c6e367c0af8f1c88d7140c23545a98aa217d2285c8d711aa216c42c86cf0a161d7a02bc98700ad15de349894e8a4b15cc1bb91fc8a431aec46881850dcd0f8e2bd8792853b130c9e640bf8a8a1d2c05f903f0e061ffc3be83e3053a15143a580bf207e1c0c3ff877d03be4ac408b88d10b890a762a280bf0efa) (ReplayFast.packedGroup 6 0xa0c0009683088e59748d8874d060624fc92684e700a6246c2fe81a31d96006c00f82ef012a4e1c4c7433782e600043cc86932d06129c04982a30ab2074a165c001059625fa16bc4ef0dd100f626e83a4807700f401d8f04847b1c14372423b866e1a620d8c7590361078e7d9839e832f10540cb41e181020eca0e7c75703c5070e33f83ac83271c4422841838b6a0d1a088c1111421054e0f0853f0b79043e37f823a821326bc4ab4107820e38fc73c81531e71041e21c8e7502c2388207cc691047a57aa058c7f30162183a067c47b032503363ee80ce816315044de40538e96004c3bc404b80c617ea016ceb9009600b4af6404b8fe6012c6ad80b11e9e014c0e7817280970d64087802d10ba012c75c802d0fea57b2025c04b005a39040298e01019a00a47918109021e3d540168e4100a6380408381832c3214f451088648097043c7aa802d1c82014c70080cd020e012c1fd83f707fe0e647a78f431eba030429c8f2301f21f8c3ef88190fae070c8a48a1b0a6e0bf20e1d423089e11340a2410f9d72428c01680530b6e57b43f98144814b260c2b24053805a390402981c31cf5014e97a8eb8805b3ae401680531e9e3d6c0528da308da043a052ce010fe602944d68e7a821f0ebc7aa8e01021e014c7a783fb022a05bc99880b7017a00246d18d5b013a072c0e082d71e4502967e2918680a7014c05281150b72107c73d92f507e1107e2dc9565014b203473d8f5b014a05646d140a5a70e036c00c880d01490ebe0b985b7075e20344a19386875f05cc2db8f59022a02ac0a283af1cf602ac09c8e0088171dc416c43f1828a0ebe05e83af27fd071e08a930e83073c8c0e381831de1073e2dc8144838705547ad41839e46070c0e581cf1e023c3c7ae92d703050b5e16b8f0085130a24160439987e20fdc7a583991e85097e20785bb04bd0efe2f283b7876e05640aa8d7e876f361c0af8e2284af095c0da875306fa3f140fc828b06e200042f343a18baa1772038c7d500e10e76b3983be873713144e0834686b31684851434f89be009208ed08d02390a662ca8298868f16e4045417f84de05fa1a0c35513350cf6b2185c32d1a115c4f1431f883e268a149ca411ead09ee70e81411ae908fe94893e5011506c628f871114f106be0448358833316747b64197826217320c7c831120503b657d865f154501f60d8964a80bf1d642214053822a44ba017d689000900561bc87cb1f564a52002c14b16fa00149298b7f0d92014c00a865729421a0c5ba8a2703de017c57a819906ee00bc3178b7720ee234c7e3893b0d4e2a7202fc00500a600543418a2702960c7c5be405382962df4002925316fe228c0d787c115ea3f1419a8363045a0de41c8401580a6236c3e0814b16fa00149298b7f00be2bd40cc8015031e598c51386a103de23ec0f8849711ca2d7a029c05315ea017e7e28335047d014e002925316fe1aac0a58b7d03320ddc00a8bbd20ae41dc02986d10e862ddc513826103fe42240dd84250d42017c076807d2d3615140cb808a847f052c5be800524a62dfc35581f905160df48fc90c1076e1d045bb414b800a494c5bf86ab0cfe08fc57a814b153a4ba41a787231192216c0fc837d2182448c5bb414b894e0d549298b7f047e2bd45b88743000a494c5bf86ab2a7e0eda002c293067a2df413d8a9d02962dc40028b7716f21abc0218af50cfa15da19ec27b0f0e2de419e8b7f047e188457a433da6ae2de213dc27b15ea0cf45be823f05250cf613d8af502962dc40028b7716f2494c5bf86af033200d41b28845144d09ee5bc833d16fe052c5b88379000a2ddc357843311b21fc42cd86bb04f50cf602a80588297129c0a58293a4a62dfa0a5ca9d06f200145bb86af0e822de435d814b017e07c42ca907711b21fc413d834115e909ee1bc8fc524ea0cd409487bd02d209841ce414b86f22dec0cc82f715ea41dc7e288db066a580a002cb79227200140a58b7f0332247c57a414b82961d54571414b84f6052c5bf427b953a2dc489c840b16f500165bc9139000a2df40a58b7f03324e3457a4005800200143aa8674800b44e45bd86b516e2052c5bf819915ea426c46987bb0bba289c34b8004836f1ad40db826f275e25aa11fc19906ee09ec469907716ee08fc1bb827b11a641dc5bb9059177a1d0c0ff90890b3a2d7a13dc33d03320ddc7e387bb0dd622cc1a388cf153a04a45138b7508fa5514484920707362de4b058850835f00540298a270d5606641bb8899112e1eec7d4907720ae2ef45bb86ed0e8607fc02f88fb07422df202fc1f1211216445af40538d56014a017c1990d4224e45bc86ab002a00bc5b8874306761a941b281731d6d00be0f88b7903321cac19d86ab0b2a04ac13d8790802b0ddc30895a116ee1d04357801516f2184c82c8b7511b61f044018a270bda1a9200ad5a116ee1abc3a08199005e00545be803500be289c1b286a480bf06640178b75035e18441bb874d127e017c54e401586ee0cf400a423fa2722de20ccc23f0332184414992e516ed0a4e11f819916f6185430d8b75005e2de211fc33b052506665bd873b06ee2164b588a9d047e2dec39d8b7920b2066446b8b7d10b6172c91a8a26847f0cec11f429396f61cec1bb881f11aa135483b905716ee1acc0dd8b5f20d2166c5b8423f805e2dd45bd823f153a))))) (q (q (q (ReplayFast.packedGroup 6 0x167415383770e76415c46c87f111a63f1c19a8367267604ac13081692af602640f386bb0f8a420446f807d04b2000c26081b70c9501760768b9e808b0114090816f008a030c05b805d0b720b7c022805d0b72030c05f80bd00dd02965e3820b16dd01be37482cd0a961dbc3b4836f0d6e19ac18182d1059240dc2af833306ce269c083405d80ba130c2de405da02a01160378342804744e4011856d06ae01740229113186501162b680450ada0d5c011805d184a02fc6038bc5108e05e405286e90efa153c2a6818482f302942b68357017e008c02e8c07184a005c002848b09662f1420b83cd0d62444c619859701f611c4308884d109e08f482288d705f60b3c0d48373256902962b683570046017405f8c07184a444c61986af06062b0c0218621164501be26184c10a29017600b8264808b02fc25986b9009e296ca6b849d07c9008e011805d014a15342a781792662005c2b68357043e01140e9876d0ece190c40282bf13b601ba0e9c0170ada0d5c2a79331008a15340bc823d0d1e074c27781d90aca0b0496c806e83a71a3c99880170ada0d5c10f871b0ad24b6437c89df00df0a8455440458a9e15340bc856d0ed622f4022405d8046017403781d312ba4f0c3b982d683a70294011406f80ba15b41ab802303a62574246806f06da26042b780550ad1074e2a687730dd2130c28a405d802e15b41ab9113017e087c011854d0a9e149c2dd804b02de074c374856f0cd6187c05b8611289e1d9c2b1821b0e2202941ea8aa115524d3c2bf805d040645843c2424d89d659e2011d24d0e9a087c2b68357002e02fc2de85c114b6130c26095e50a2a031c3be83c90ef218c432192fb09260fe408d9685155211d41778ded0aca21bc164829b0045087e00b910f0ada535c055cdef077a10242de406f843a15342a780bf0986173c249806f0a9e124cb24821d06ae153400b85670ac64b44347830903b629dc1b8406f84be0d5c0bc806f084e08f4126821f0156194210fc961043d0936a1b942512c2174c1b440a5843a15342a78017049a4cc40bc951f049e02944c7424d843a153c12682710986124cb24856684e308742b78566849b0934127854f02de02dc10e94d70b761ba431880bf28a6184400b8def221e509488983570a4e013c4e7826522c2080a132c5810afe0012127c21d017e5094a1b80170b8612cc5378457137d0936126854f049d093610e854d0a9e061412684930c861484261856f06ae170c2b380b71302096a126c21d0a9e02fc3749649049a4b642b3424f8d76420414e8492849b130c12f8270843b16142a6854f030a005c05f85b70192444c2da854d0a4e1adc37486110eda513c3b3863104063b9c06480bf22c2013c1f2866308a610844ae4203976e30cc62d82031919074e27392d913061d9c23c40978306158a048c0a30b8500be01780798862025c350824d03a64fcc05e809100f22a020e9c0970d425a6c10e824f03a6024a127c5c3043b025c350879f049a08742188457000619bc540424d8862025c350879923621e7c1b1801b2312551c1e18279049a1c1438186ff2d36263c21a804b1cba54f41fc94130ac605b44b5424d8862006c9f293df01ea03cc030879c845f0a8c049411380ce01a40894095a3620d5c349809482271a044034097812e10c40898089045e093476e841c849b006c5218d4a845f006c9f28089231210c494591b10036051472e83c5009629d421a894907f227940b08d308227025c2be84310036462495b811302e620ac504834d26f2295c1bc802d14ea2522089d18900364f7c2189189256e177c04bc22f010a3b9404b801b13a5025e772822f049e099419183212362006c08983570d2658c404b953d0dfe4f9c1764113810a02241328323064210c48d8801b1cba0f1402581a702e6016c126872b053e19243a48713086a031408980c6853f40fc77b880d0bb2058443f424d803602241328321086246c472e83c50096069c0b9882b00b654f4b57824d11fe4de41bc8a5684cb17240b9424f9dca006c0b983670b9108be218824f1dc906be14f82a6812f019403180c5018629fa04ad4bb2a3e025ca8786e900ca018c53e401b80021e64349965d06c2025400d8447143e5a0c57f808923622d0ca3c83c3163e0ec42be8ec72516359204ac01b012a00043cc8693088e06bc1179379150d08be0d7801b00021e64349968320e62ec4616857d045d06be00d80010f321a4c3349683088e06bc518903d0f6207fa0d7c0010f3219a481e801b00021e64349965d06c25a0c22391b1035e016ca3c83c32d5e29420d7c01b00021e64349837702561ec4220857d1805006e1ac80010f321a4cb4184472cba06bcb41965d06c20254a3c91b1078600043cc8669207a099435583590cf6111c02d801b2d5e294c50a94f50c461c641bb905920aa142c245928b0869099600087990d26111c8d88337088e46c4132805b06b200043cc866920e640f45458a650e7e25d452b426586b200043cc86932cba5a0c22381af84ca0d1c0d78009256e191c99892d90bbd0d66b4180010f3219a41ac903d03fd0d661ac9683088e08b4b2e833506c20e7c5829553146d0e7e35583998e864cea19bc33709b50d669bc8094868f002432389952662183a19bc2830e9a0c0c49f924d09ce46b406c891b2abe192204ac3370037) (ReplayFast.packedGroup 6 0x1e411f8b0081c31614b44802f0b0a1a843cc87031faa1e7c1b1969b046211142c286a10f321e7c1b187031faa08c419a969b003601e458082ad16d609f4abf83dd103e07fc408903d14da098c19e842f04de062c07042318cbe01e41188af285ff0ddc412927684e3161400d85ef00f200bc39282710d425a6c3cf833506c65a245558401160a57cc5da42718b0a17bc017807900365a245558a3717460bfc1388b0485ff161405c42bba72e4d3c34741e3822a078a146c637043a029a12ec28d05690926355822d073207fa11fc27d07de16741568bc30afa081a07ac6110c360aea05cc0550cfa158a00fc74d05a60dbc44f84f8800f0d8c003804b1cba030ca8181730a2609742bb94a70b0a01bc017400786c6547c1b080070b0a007c4c74007800e1a4c1b1951f06c202e43bd856106420c9433c82490e9d02e61c28357045d007ea8f823f020d001e1b083632a3e191c003879703f2239407a80b9145a44ca003c98f000e183a00cc01f003220c41fa408d8846160c351808d09710bae72e804b0c990a36388828d01ba17a216fc0d50b6e288a16bc0b728f62612168d4d71fae135cb1e851d291616f2167c1a3155e276a166c5a1058305cc2fa42bf8abe16c215ec01b10850ad63ac89728113009c044880a856719fc265415782ae0efc2528d8a85630a1447c42a182aa05646c0429fa52208fc9f285c080bf144402f407380e6154214ed34f22161b8a104c5a5256e082214dd3e50ba10a5e506838d07e909c6074831884a3126c47b424f885e0092119d1cf12d9081e095825083bf15e48ed88c3137507362fa8092824b0a14092823320fe0a5c0e681f905620cc40ef81830535073614b938d20fe08cc09282850002257413886270662093c15994cd28ce073401680091dd23a741038ecc839b10240e6894d0769093e4ae824f11020ed2138c29712ba09c415980c0839b130c0e642718db609c414b8233050a0b1ca1389c8853717041da4297818a4054254881284e345ac4a7424f898613040e6423d811640f2119c001093d077e2b083b4824b077c8cb828503be0b0c09282c703b618020efc11f04361804142931900c6047c0ef840f039a25720efc1df0c75086e3a684e683bf077c4874203823e0ed20e6c2ff060201b20e0c36d128e00b20d3c1cd03823c2a0bbc1fb0cf1051602a8472817b048405e4141901e114c18840dfa94a10a42c1869b274e44b484c859f09561184a6b807501be0eec3f581f70771029e022877c80e30b0c40982bf01ba1a444ff4029822a34c40aa8d74800b02f49988e5d02e6012c0b785c7021203d401480710b0a031472e83c1236201e41cb8005132e080c55282f712cd01c6014810902de031472e804b02e64cc42b786e90cd618d42f7864a805303d4084816f1cba012c2e380bd2662031405b80090052259c6fa81a71e5a36846a8872f12ca0dc479a8f31040211b41fd8071013a10dc31c81cd038a3cac79b943d1dd900a601480a7028a21bc0bb40a7816e0504004814506d621bc19280a7070e36a2053c14506e2002406280a7070e3d8a053c009039602dc15e80c502e6168423683871c160434053894907f61cbc7b240a7804e029c884845d0d92106c10d8f60828300240a08145828a00b20a0c86f070e358a014c0b713ea00a409ec14102b209b209cc13d027234b20a0cd7b026a348a014c009039603141e880b7057a029c0b985a11b8e363469c8029028204340a1802d137a0dac1b8872f03e609b4747846d07f6442422e86c9079e3a1410dc39725be1a74119420b876e05840b1815b1af9078e3ac92a105d9064e0b181611b01061e6c4815f1c4905167e289f0821305cc05e874d02121cac5398779052e1cbc4d288430ea20c8447e410981ea1d340b780c5016e02f49988109028a1cbc1e4877d291e244c0c387c7032619cc06b86050c120bac4378fc512a604ca0c9c3c92abd061e0b980bf101a064c3e2820a828b05cc05e8e5d0096171c08481870a8a50940a2819388ee08f20c3c16f018a16f40b9410982de397402585c7017a4cc43a681930212035414585eb06e2198c2b385650cd210bc38184df052e00940c382ee83271d343ad80c5016e029c0b985a10e5e160c0c9877d291e138c0f1856b122621dc2b787c7043617ac1b8896b05920ca427e82bd0c7227d434a83d0817b02f40b988fd24ea086a126c7110569087e332840c84370dac10d410986d627c408441a59ece057c6d240bd80960c340b9821f047a0c841918325266205bc062874d016e39742e380bd06e209342f3872d034a096c119424d843e4cc4025830d02de02dc0b9823d064253fa05ec173272a0754a48858509ba02ac05e423d8a920daa10fc04b061a3f140b98549043727c4016420b941600b2104c99d133e05040164203888a1ddc15341d9a04e279c22241d3959a166c57841b786aa00b20d3c02d1aa205046fa41479b2a051c6c841798ac20e9a076c1ff0b322dba05ec079000a006c9f2806f024603b2037c0bd00dd041e00d8a850c1d03b6076843508ca006c8d8804b266205bc0d38009016e041c0748e1d1c26383c6968de71af60824236822d0945041e1168aa50d26224a076d28b28961a7c22d40bd849a57f2037cf911c2a050c09c8d6f28ea3a3a001c5d706ae1a4cb18801b0dfe1c0c8ba8a9b0d66)) (q (ReplayFast.packedGroup 6 0x136349800106ae4e3435d874d009a008202bc5f109c101362ae860c8043006433c89ff03f607dc1fa401b8036008400181730036013401a809300ae001c0bf818b094e15442f8837900a705f476f404d800605cc0268007003645b4029865b1265014e00d83731f3d013600d80218bd60dcc195800302e645b4af0819d256e02a200dc373000e013438187090036000c0b983730042013426b8003012615440b884dd09be001c029856707521e5c2fa839b036a1aec0bb802480a7135c00180930aa2157c151404d80420dcc929804d000e000c2fb8323017219f42bb81730126161c3ca84c5056a16a2026c021000e000c0bf818b0f6a129c0b9845301260fa42f883791da20dd458a84f7079a2cca010c373000e000c39592290a021d3400d80190042158c2b581730dde161c3cb817900f61aec262865b0bc20dbc16c805280430dcc003871109ae05c43db81a906f200841ba8b148043000c1ba8b2509ee2cfc59983cd0e8a0bec2f888631fed006e33b866f085e10b4593828f106e137c38940078852006c02e8795000e01342af8020809b006c02e8fd3000e3ecc3ca870906de000c01dc17313b1009e08c806e804316c423980ee800f000c00d80071f661544049805d0f2a1e5c0b9858708523f4c2fa8709004219e435c891d13da2762010c5f5257e10a414b40078036000c02e87950f2e157c00385510d8e02040bc80210931001e3638003003605cc02e80930bea52ac0038d4b0852161c03c879701e219e40bc88a70042032c06b92d501e60d9485e8009019e009c26780a10e9d009e057810b004e119c1f5841108061224125803b034e425402687db106610acb4b80ea819f006c02e8797085205e406e87950032035c01082d5019e557c253843d091103ce02e842901df58741b34007803601740018173012617d4214858700f21e5c35c84b1096e02040bc88a70042037407780f306ce08ac00340f380da19844b0913e81df006c02e879508521e5c0bc801901ae229c2c38003012601e40b992f7024e0b547618301031901e63cb800302e650dc96c80d10bea0e9c35c891c80bb000c00d81730b0e017403c809301de4f7ca1b92d90002000c3cd85f50d262472077c0ef0006006c02e81730b0e48d42a940ef80ba1a14079407980ba1cac01a81a1060601e401a872b00ba047c077900102261de208fc4df0b6101e602e8003283250dc08f8801051248d48008fb325fa0b3a02ec141232e059400d894502821d3401a872b00f2161c21480030032017422989031f663fe44c9848082cb05043a680350e5601e4001801b02e64bdc2c380f10276157c37784730e2601ec0c586c70b5607843c7816505b6087a0a0c0790006006c0b985870aa250bc4bc8fb280f301e40018173018101e60018173039a01e47d984d70036161c214872b0e96112ca94801925da512414891870b5501e6001817325ee03c42d58945035607f403c814115b6166c56341418006006c0b98945027601ec2af81fd006a161c0a0870b058e0b0c91a900129f6076c3b481a3041209e418780488357000c049807980060b0202ec1d50abe17aa00dcfd70852000c00d947900ba159c2b1827909be009403f807b2c3a1b1c2d58ff5094242f420190ad0959017600d84290d261ae42b3856309be27fa00dc05d0636006a02ec4290d261ae433c841929ae162200dc00302e63f5c0d584e91fae03c400d8383134a0cd403c805d155506ae0018551045d066e001908281e310a4b0e829503360d9c078419b8a02494c001802f00ee05cc14a892d0ba218f46ef419183362ef498d418d82fe062e1bc8375153105fe017815386f20dd45ad410781d207c204ac98d12dd01ce12e9504805f1d6c0018093000605cc3ad8295005e0bdc75493ed27de46a43a982cd15c6429c266402f80e615cc2b6802e80e7000c0b98ee500060a543ad817305ee0d3475493ef27da02548d485f500060c3c0398587098e10a42bb40958476062c0bf80950d42000c3ad829527de4fb40b981070e6220ec82181ab02a62c920c5c00302e60bdc7544095852a02520bfc59507e5041e11d810682a703a40c68dd8820f0bdc929800302e6024c22990831d525a241e193c123525a5c2ca8b2480e7000c0b98093210600b4754968900924fb49f784cf00e617d2078c34d005903862a18e5d0115000e9bc8002812b0d9c4d3802c80df1d344f6400786ce05fc35d89dc800709c4003858500065a2403788fd0d261614b0d80950986535c2dd901505524284b1887050dfe203400d8a7505d902562e185bd0ade1c6c091815280df0254083400784e217bcb448003000e161400d806f053e161400d83d306ce0c3c01780e900f203845188b9d00920fcc0c8898f088a372415d962c81c3161403c801b045a03c44c7406f8bde5a240018585003639749f283c5003600bc002812300dd001e00196890b0a006c00382a729060d5cb4d83350cd240f403c805d84922a92003c0032d1217bc39d8585003601e450383512d6e00b455283670d2611ac04a86bb000e2a6c14e80090b3a26a2001d6890b0a006c2f786a10f325a6c3cf8703066a0d8c7ea802f01c20a9c03c873b00ba2a3c54d812b000616740df8aa50bc614ec2fc88d309da16ca070c5852d121a843cc87031faa00bc3cf8363066a5a6c070823106f2) (q (ReplayFast.packedGroup 6 0x22dc18f84450d361aac040871f188507f636381c303f245c462c81fb14c207fc1398b5083f705c44a8902b03fe0a9c4e1868b06b61f0c22286ab0101070e59781c324a631620e1c12b0d8e05c41bd8429180a15fc8cd8a61127a237c23781c3088a1aac33641f586aa05c20dac5bd03ea13041f340ad8d761a5c46f81ef04de1f14179842d085e45ac12c80ad036a074a0fbc73b118e23548ea9420837b06f4065802c83eb07d472888611ca507d60fa8f8f0a0e3e020fac8611f09054674a8e5902a236e20f0ce2902be363201ac0351379076e3bc85390ee90476142811c83ab25bc2d3822483a70d3c18840038006074a0e6c00304ad07060019416837f000c31041bd800627c20dcc00322c106ce00186ca8363000c1a041ab8006282a0d3c0031269068e00182868343000c3fd419d800614ca0cdc00313a1065600189688323000c4c0418f80060cb20c6c00310dd062e0018602830b000c314417b800605ea0bfc0032b4505f600190fc82f3000c1b6417780062fe20b8c00318ad05960018b588287000c638414180062cc209fc00315d104e60018c32826f000c65041278006316a08fc0031931046e0018c528227000c642410b80062fd2083c00317f904060018bb681ff000c64f40f380062d52078c003192103be00189ee81d7000c57840e180062b3206ec003175d03560018c2a81a7000c60340cf80061cda065c00306d502ee09f818f12e102d6001858a81633b0c773815b1cdd02b605d82e2812b02540ca85b111be0e8c26f824e8153046c1014095a49a0c0c141821b058902063c588c11f525afc464885b041e42bc1b98999189501be001837080db02c48a7405385160df417640358272371c0a18d3880231d6425384d700ba00447eb81831f66129c3ac80fd294a0de449780031d8621bc39492d116362a4a008c011094e1d6407e94a509ae0de402e8035125e120c1cd8403120e263a01ac00309ae129c3ac805d01fa529402980351d862724169886f07290176002854708a9014e25394a501aa03840298005022a0b7a029cee70ef639bc05a845e806b000c8c5918d27de29544ae4011800602fc3ac84d700de0de401a80530022150c2a384a7017e13d43ac94a509ae0994002959f118223347d487c120ee017404081b30d6a01b404a904313f602a433386ef00f601fc0c290ac8153000c382873705de1a44af5862d037209dc18985f2812b040496e817481032fb424a8ab080bb060c772401180061d6425384d70f46147c07f800500220d0ca6b82a8806b00d43ac84d70a3e03fc2538005099100d6359859d094e1d6407e94a509ae0de42a280350a8a129ca5284f50f56234c3dd82652b3d014e0018759094e02fc26b805d0b3a014c037c27f1f6601ec2358a4d0ddd01762538a6d294a02fc26b8035806a000c2538a6d0eb2529426b837915862aa402e80e11dce001411c845480bb000c06a8ee31ece4fcc4378292806b000c1bc83f3176630bc2be80e91c2e377470480e1047254f40028035022a06c2029c0030c322fe45e2865f0c422c4a026c003009a31e42c78c5a809b000c2ca859b187900d63ac82e10a3d00ce00181c0805f1fe4a824027905e1ea200fc58f1dcd006e294965a800f12fc54340038066000c0b9804d0036001c00f80270e56112c51f819b0b26165413a8ab9178e0d342b9951701d2081c6e8831d1629009e00190830066001c2c98595004e494c5fd4027806616542c9801f000605cc0268007005e2ae4b3e9355098a1f4c76d401f80660134003801f0336163c2c98aad005e2f4200fc00302e60134003805d003e45b401a8eb5098a287476c401f800e017400d800302e6014c02680270ba20894395800302e6251400f8650804f001c00d800302e6014c190802680bb000c929805680a7000c91480571d81009e39591770066000c0b9804d000e0d9c15e856111be13142fa8027015a2642019c00302e6013400d800701261cac0198357006a17fc88980530ac2017402b8ec111be29d202ec44b0e96004c97683230eea101c11140538006024c01981f106ae161c0269113006a05cc00381bd0ba2015c1128ddd1cda118c074812b06c62a42019c00302e60134003805d098a01bc019805300ae0a942e881071bb900ce019806f0006001c02e84c501261cac0b9804d0e8e0dbc0f880d3012a0a940748963128a44ca019c06f0006024c003801b009a017401991830252000c262817300a6015c15281f51d8252a419095470c56530c17f80430f6500ce0378003000e01742628173009a00cc0298057054a01e61a68eb48067000c049843b006501be001800700ba1314049872b02e6013400d874b00de01e404080d303e204dca8b82a48103000c049874b0e56112c26b8173009a0b7419386ef222a01ec6c84079898a3aac50e8ebc80df000c049874b0e56112c009806f0f2e093411b406f8006024c39584d700de159c217842d093101be395844b0e96135c06e89f304f217a202ec00326fe024a029c0571db1013692984a70006001c026805d06c245b4262817300ae3ad476c8351246a014a02ec00302e6013400d800708a6129ca6180572bea000c2628ed90c5607d419d812b03223ad446983651f8e480c029c4e504a2289424b8a30809b0134001817301264d5c001892d000e129c2a885f100a5) (ReplayFast.packedGroup 6 0x41f4460837b1f521ab200dd25301fe006c00884fb0285006e00d80410236166c97b80fe80370104015801b218a03fa00dc04301e60cec00d80d5004e04fc0658866804f00ac3a6801b0086551c13c81d3003601ec03f8041010e050c021954701e60ddc08d874308520cec01382610d8e16ac7fa90ad2d51021e02180f3034a046a015c11b088a1cfc02180f30676010407784290056429c07f837724e611a4016803311aa236c44280cb121a11bc50787c10d8e110c06e811313ee089c11584d10d0e35d40048ef9124e03540478087038a0222015c0410852046c222804301e60cec00d812901de1d4c3ab80ff01e206cc1bb927308d200cc3c888d511a622144478201121a11bc37888591f8e037408981a705f20c5cb2b889d03da0f2c0154043861e0124020837d24c203fc1bc8f6c8083046c085804301fe165c020801b02520de4b2688d911b6247c1be8fc50fe21f04078833502d2059c436809901ee06a4174825505ea09841c54043a2e20106079810b0036046c2cc83752a8e0cec0c594c324a603c407f87450d6259349ec886d0086235c46a86fb035204fc4478a0f033e22b428484450eba5ae200dc01b24a603fa00dc11b0e8601042c6816b0f5223643df801b01a9010608d859b02860104abe81830b06037493a86710b5603cca2484f302563a0c69b84371d150106020810a834b149406a416b86ee05aa020c11b06f201040d481bb10da03c2020d27501e61acc08d8041008604fa020c11b0d66165c3a183790f5a2354507818b0081067e141874d0b620c0c268882305dd010614180d509a60ae4286844501ee01020c5c11b078e0f340ba80f08303151411e417f8e9a4c8c926805f06dd016e2a2805b099105ae93a80f282b71664093402183161fcc05a843109be05fc01089a1284e54141128e6110ae056c6e1816b03aa164c2c7844d0b46398c41c8e6482d71c24381836f0125008605a818b08461c243818021016a1a8c0bc402184a60082068c7f3066a03442a08a6681a30cd403d80d11f8a04ca0a9c6e90efa07620a5cf6d1b72057472c4101820215f409c411183ba0622084c1b9020d03e607c81730a8a129ca9e40f9938a0c0c05e40e782c2279a061c0c50185039655d8c09177216743c240c3818602dc52240af98620c3c0a9813706aa00b44fe89f90066032c072812b071215fc14a84451196233414187e90f821dfc0a4958d072202bc07180e705ea072c4b682fd033e205c64590950c4a1c9a072c13706aa00b406580ad0065037e26b827f08d63ecc3ac807b0d22033c37740b3894e06e202dc0bd03c6042201bc1a51c85005e1aa80f901ca005c0598379006e0d5426b81f11492165484d88d911b61efc3e0838f05ea016ca4785270429016e059803709ae292400b81f10b2a077c529401781f20d540728017016600441bc803706aa13445248a5329ea166c84d8717044257dc38081f70e0e234c5288261141e09943dd84bd105a57ac06f8a4f147223d41e6918e802f02cc00885a106f200dc1aa875b0222134447388eb14921d0c2cd909b004e235446988db141e1eec3e088cf13720e3c493805b0296072c06f8017147229441339489149e23d41e6861d21c21422088c0f906aa039207cc355005a03e4384912d0166004401b8a492136234c3dd89b9029503e60bc80b306f205cc07c8129246503e6037801f02f103960fd802c816700dc0e88a56806f0e240e888cb0f7e00dc0598571126e29941aa81f5005902ce1aa802d03ea00dc0e88a7103a200dc53280b3148e16641aa802d00de15fc7738f990b6e3e4c295924d151502ce0e8803714ca0d540168901120a1e0403781790afe000402a891f028a1b1c8968a83151628dc0c080e5150d00de4608fa906f25ad483b909b006e05ac0088a3b14ba10a435f811114be02cc259827f01f2016ca01833f235e07fa088c8c11f52426c1bc90770022297433f86ab0cda247c50b40b391823ea484d83792d6a41dc01b816b002228ec52e86bf0916146421488ed11e2297c07c805b280607fc1d8857b03ca0cbc0e483fd119a1f04463884106aa56341c880b322120444073834a82d7080c52c403786f223343e088cb0f7e23043f68fa9118e210439083550ae2156c14c859502d60e3c1c885350a621ea405981cb0dea09a4ac38809006e202a101ca3d211229a20b5c5710b2a16ba01bd4b7006e05aa0fec8cd11b63ed20fdc179101e01ba0fac4a700dd07468b88032833b01bc01640e598ba26ac46380e500b5061e0e882a1030d007e0b9817f003e024c0d08709000207d200fc17f02e6007c0fd8551033a17dc76f837f0099007e27d817f02e615e400f80b51dc9007e2fb83730b7e54dc1bf801f14ca3024390835313ae31520fdc00102fe0684384817303eb0dbc4ec41c388a6514c338417182e63aca040c1370afe30c203bc07717a205c40408c5882e345fc1bf81c3088a07d4016807717a205c40bc80cb0d8a24f40f78c052a4207fc5a38c4283874d5c62c807717a202060b8928f11a61eec1c48c0480ef05c40e181f903f602048b88c590b2a23942fb80770cf604a460287210afe080c81581fd14c21c24acf912d1196185c0ff42038afe21a415341fd80aa203a0fdc37d038502060e1837d038645c462c81f90d8e05c40fd8a6106ba1a340fe81f902e2)))) (q (q (ReplayFast.packedGroup 6 0x53a010c7350fe6007c010808b131d0086010802f037a017c4ec402f93b2007c010803b0a8a0044017403b8076007c0c185c08077008400f892f002227641a1802f80be0a2c03781f9066100860108025a4ea06f2010c021003e159c8b585c28043276400f808b000200bc17280b0803f02042b584df09ae00ec081801f007602042b584df09ae040c08b92eb02e61c4433181bd12fe25b401081790346066c10c80830049007e2b587090e0617ac00f806f22ae0042040c1730101036e25381bc8103276406d92eb084603ac0de84a702064e1c0308689010103ae331842f004a108c2fb82e10312007c0b985eb25d601bc114808081b7036c0d04081816a263a036c20b02ad00461be801080c700b40e0892d03610056a1284c88023018c0f98fd1066a54fc48f801109ea00540858065875623047d4867f06f215d4947822117d90056a9f801109ea0a2c0f9833302523f4419a86c7023619f405c83ab045615b446588cd0fd21f041bc8149044256340d78ef480230044363891f03e63f44065867d11ca11bc113825b032a01b47b78f9d02c23ba40e38e5a802345c4a9f810b002205dc1bc819880230de400a91d11eda0044001406383e63f4419a828b066645c4a9f891f023619f404080eb023e04dc17b861b0e3a56147c188bb03521f041c982612a0e01949f780631e6d0206a9f811b22e20a2c0f9833302523f4419a84f50cfe1e2c46587e901de020431e814881df54fc0f9917109ea3f4419a811b0cfe1e2c46587e91192223c02a867d123e0a2c19985630ada05a41a295910c36059c13081a91f3a03bca83416982522b949048c2682cf231c42c88c9111e1aa430d8b0b08fe561424f82f7159d03c644c88971f8e1eec7d490590dda1bdc3a183ab062a0502031c06301321214078415d8d52186c1594153892e126c5ea890d03fd0496190812481af1b340a981610836012201bc037032636d40ae8e5281771c0c384855f017500aeb5e916b005501ce06b87030abe01cc1174005822a001209dc123000900863f9898f004204ea080c2650201053e0d5819c81bf1b241ce40418d920102003c0df000d030e0618006815b02b40034145836a001a0a1d357000d025604a8006827f1b24175412d851a001a011c023000d04960928006808b0114003407180e2001a053c0a7000d04ae10e8006823b1b24a81411b837e001a089c46b000d02fe05f800682170bcc00340ff8f8a001a07ecaa1000d002e005800681e7109c00340f18d920e5a018c031000d013e027800681df1b2429140dd87da001a007c00f000d035613f8006819721ec00340a3912a001a04dd10f000d0266364864c812f18c4003408f8d72001a046c697000d02263488006810f190400340858d92191a03fc4bd000d01f6364864e80db1b24322405d8966001a024c6e9000d010e3ac84a709ae01740c0403d8516063a00ec01d011900ae26f8096804f16ec0ed401b86be047200bc26b00f90036216803c800f001c00d8017094e2afc1aa9253185a0de400881f10b2a00340fe8b1f0f82127c1c782f7088a1cb460c88cf042e23046108fa921124a3c5e04017802e001c9298c2c802f001c6018027000e294400b80070036426c1bc88d30f760c2c8ef8b1f0e2a0512013c00700360d5460180172136234c3dd88cf18321cb40a280071806005c00d8b1f035a010455f4017800e006c1aa8445005a0de42cd8017163e04ac40e4017800e006c1d08a5106be0fcc55f40078036001c2b885a106aa00ac0b8802b002e009c00d80070ae21c841aa878d119a1f0446587e90b4202d4024837507221dfc140826103a202140f38234805700ac00385a102e6005c013801b0ae201241ba83811d7d00ae00b8027000e168405a8049061e24a40bc4017800e009c2c9859500360d5400b85a118aa2fdc01680491fae0c3c05a890d02f1009e00385a102e6006c2b8872106aa1e3446587bf0b5e122c29785ac802f006c8fa8007a4a600ac00b830f0092001c00d802706aa0de41c481fd11821f047d48391215e09841028c48804f494c003801b0136426a00bc01b06aa005c00d857f24ae494c003802b165a1b5400d4017a4a6001c305801a800f006c013806d008615fc015830f00920d5403f80a30b6e160c72e8bb107c6232c3f4953f002e4a2c0038fa5029e35b409484ed0cc60ef46b3407f80da010c00d835500fe0d7c016407f8036005c93e88c7141e010c000802b00da0c3c0248c5500aa247c0a28fd5192611144928bf680872bac074801b0afe00ac036830f0092009c02180a327ca3872021c04327ca386a036c02b18aa006c5ab8349025615fc390837503d62734103801711622bac02084450a561cfc3af86110bda321c97287a119250106141800102fe24fc3a685b10606493406c82ef09be104c273955f025a0aac324402b804e006c8c083550056129ca528aeb17620f8c4608ff1008255fc5ab40418eb2135c253830f0092194c07e805d1bb900ae00880278082009c015801b02e6182c1ba8c7312520e0405a8ebe8083009c59c804902e601041af8ad501d20a6c6ee40439bb64f7c7fe806c8083006c1aa8eb4804f00ac00d872114d61a3493e88c11fe201046398fdf167231cc48f802718cd010600d8a6b06ba01040e68b38808307a4afd402b8afe006a013c01b0f12) (q (ReplayFast.packedGroup 6 0x4f7c003810f059206f43a7814f0fe609041ec400785e21d3400f812f0262102c21f85f525da07c44579696800b0afc00f4003802a000c00280070b6e003c05f8045291e002416b880d0016037400e400b801e001400a80070b6e029c04380bf0006025c1f38045001220342c193f3025a4d340068183037a065c2ed80170016053a007c019002a001400480070abe4bd4001947b0306129c406801d002e0b2a003d4d7000a050c00a80030012012c72e947b25ea001c06285bb00fe115c1fc901501560b441f0801b0136008c053800f018e051401b82130ac6037433b818d01fa276c0d5809f01c9006e004801d003606f44bf80ad02f1006e0088125029d001e0038015027616f2003c003002a0024a3d8e5d000a129c40685bd0246155c01180dd006d00160028007037a01040194005802a0014004880d000651ec8b8801b27e64bd400e8321005a09ec0db80248037002409780151cba00144068007225a160c3818709004e00bc01c9475003600d200ec14b048636a40af8e46800f001c929801d0065001e00380552259001e002801500122034001801901be0df4008811d001202e42af87b5027e001a002c015094e006425380052561005600a802b0a8a1322015c021002b00ac00a80030012462c53783430b8604ac4be402b802a000c0048a6f068600ac7e280032316018403d8a6f231a00c2015c003002a002453783432316018403d918d005600c613c9547037a074c4f48988805f44b42c18051122a1192015c0090646000c00a8a6f0686462c8c680b90abe11644be401781fe064200ac9c9002a0022001c6c7005610a40018069095e08442d5930f0685001e36680e70835000e3638003000e002401794d71faa02e426f81bd2d7a04cc2568017006500be00180070012060c2d58671014200bc1be81bd2a8e00cc01d83e4805f060c01785b7101a405402581cf05d2026412080d6805f13c4045402b800600862538019805e06f2003c05d00320d0c061816f0042053c004808f0006008402e801906864bd403381210056001c4068113011201c41908232805706f40bc80708033000c003804f00ba006448881230b85006606a80090006001c02e804f00f6157c089808900d6033c00c82450b6e245c1784019809200c430383db007e1c4a001c009000600ac49f40038086014c095855f00320324023854f085206040de926700561d3414584730ee2000c0b686cc80a7011c00c85c2808f00ac02181830b8a3f54182868e8057010c2a6854f008e06f402981830056535c0cb4053885200640c080430eda1d9c2a78047037a27b42e1855f09b20c9c1784047808650dc00c8047057e170a023c043030617147ea87111235010e00c84c8805712d431f81d7022100660158019037900ae2148043001200ac2af880d0b62011a015c4291faa3f5ca4087030e12009c01c805280330024253880d00124bd400092b108521d342d89323232e009c00c84dd06420644b5e802b2b7207bc28d403981f216f201ac0350379000e07b81bd008e00240de80f725621d34145800300ca01bc0c680cb10d622fc1768241060a0c1c264863f14322622001c0f70072000a032d0c501ee4ac4032813901a6166c03c4065aa560022001d0c500124f7c958800300ca377201cd0c501ee4ac40c280390b363b9c032c1bd008f1d3405e80528073034c07480e0806b1d34029402b84be048c987848080430234089401d8022036c0de94ef050600240949547015a00ac01d8039012200d472e813f07ca17b4338947b080a0074384912d06aa008403284912a26029200ec011037a036c048813f0bda39741aa80092a8e0004389883103a6157c48a890326120074010843509760194076403ba9de1d5c00b807b03a500e600881bd001202b4aa3803b00723ba47ce8e5d004a0f943384039827e070c0128ee6805700440de8009015a551c09480db03de122c0158017006a00ec01c8137024e047c35480470d9e226c42c8ff30271011e093867b0caa239401280fb020d00e6004812901b60de40be803920b20cec46980f11f8e598c32b957a807718442f68194807305940a080f50b363e7409f8ee6806b0a54008820106aa19fc01a86ab06f219b407884f707be1eba01ac029015e2d6a00bc1ef0d825984a61817525ca0f5c00b952100f900a633f804711823fc4464885b06aa057427b957b0cba1b3c30886232ce9008638b83388013002401a8155004200e43f981c70a8202dc0b78029026a370201cc009006a05540ac8d850042045472e804b0b8e4bac09e8008806b008401a811525d6397402585c704d900d60a880210fe61504136400980123a52012c1090372056a004c0211cba012c00481150b8e4cc41fc81c725d6007c6c68e8d1b8e34e40b1846d1cfe0b4c1708e730c72043404e83fb1d1e16dc01a400983c2008400f80250b6e060c01d87f3016e15043fa824502de041474780091c5234e47398e8d1b8e140c01c895903960332012c021004a02dc4f54025804a061c00f93a704ca0534abe80b3020100ee01d803d807a06f201dc02100da1fd481187091fa60b5a010c01f0992007c010850f0ca202040de803b004219444ea80210a1e194404081bd0bd6007c2c1818305ce038c037801101b2169409540818232000402f82e513d900ee2a2802f8022) (ReplayFast.packedGroup 3 0x551c13c805903a6157c001807500f605cc0a392eb017500060038011037a02b40018007002206f414a820102e6024c004892d0252129c773858f00ee00043a98757009a054c0144001801206f4000883108865af403989c8800f001c001800b051600243a68321117e00240b9874f05e2090421f848c801706f40208094800f15540de800700120c8402d40078aaa06f4009837d037a135c005813102e61d343a782f125da1fcc243800f000e02d2007c1730419003602f9424801716c401e400582e6122c00280930bea00842a84005a4a6007c0b9848b000a06f4003832100c5001e3a6801f0abe06f4145891308e6))) (q (ReplayFast.packedGroup 2 0x12341bc808501e6028c2fa8246800f0004003806f055e05e415b82b1000605cc004819105e1001e975800302e600b406889c88003000c005800102e6001c031400b801e002c2d8400f82e6001c0008011005a024c496817a801754fc0b980070012000405d84a70abe02a496c4007801200043a99249037a) (q (ReplayFast.packedGroup 1 0x26cc0048007000605cc0008729091e030495b80051db500260018173000201bc0bc8009032245c4178874f001a4d142538ee71d86499c21f80571a96) (ReplayFast.packedGroup 0 0x24003800302e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35945 : (runProg 6 (evenMask 217) (s35945,get4 s35945 0) p35945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h32 h64 h78 h79 h87 h91 h96 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s35945 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3527,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,Z4730,Z1076,Z1076⟩,⟨(R u68 Z1848 68),(R Z5755 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2637,(R (R Z7136 u64 64) u128 128),Z2637,Z2637⟩⟩,⟨⟨(R u65 Z219 65),Z3776,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1254 57),Z5185,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2025 u111 111),Z5856,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2756 53),Z7373,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u91 Z535 91),Z4185,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1423 91),Z5529,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2194,Z6538,Z2194,Z2194⟩,⟨(R u121 Z2932 121),(R (R Z7596 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4554 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u91 (R u87 Z1597 87) 91),Z5673,(R u91 (R u87 Z1597 87) 91),(R u91 (R u87 Z1597 87) 91)⟩,⟨(R u14 Z2368 14),Z6913,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7823,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z5113,Z1114,Z1114⟩,⟨(R u117 Z1903 117),(R Z5779 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2675,Z7178,Z2675,Z2675⟩⟩,⟨⟨(R u87 Z317 87),Z3831,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1305,Z5356,Z1305,Z1305⟩,⟨Z2052,Z5872,Z2052,Z2052⟩,⟨(R u117 Z2788 117),(R Z7430 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4304,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1476,(R Z5548 u106 106),Z1476,Z1476⟩,⟨Z2239,(R Z6716 u16 16),Z2239,Z2239⟩,⟨(R u57 Z2952 57),(R Z7694 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z911,Z4594,Z911,Z911⟩,⟨(R u65 Z1700 65),Z5696,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,(R (R Z6991 u64 64) u128 128),Z2454,Z2454⟩,(R Z3209 u125 125)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3663,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1161 87),Z5144,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1948,Z5803,Z1948,Z1948⟩,⟨Z2709,(R (R Z7256 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u68 Z373 68),Z3873,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1336,(R Z5379 u106 106),Z1336,Z1336⟩,⟨Z2073,(R (R Z6166 u64 64) u128 128),Z2073,Z2073⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R Z7458 u16 16) u111 111),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u14 Z669 14),Z4418,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u14 Z1506 14),Z5572,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2268,(R Z6784 u16 16),Z2268,Z2268⟩,⟨(R u57 Z3010 57),Z7744,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z976 4),Z4670,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1762 u106 106),(R Z5713 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z7052 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3339⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3719,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1182,Z5162,Z1182,Z1182⟩,⟨Z1974,Z5840,Z1974,Z1974⟩,⟨(R u53 Z2735 53),(R Z7298 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z436,Z4142,Z436,Z436⟩,⟨(R u91 Z1384 91),Z5408,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2138,(R Z6326 u16 16),Z2138,Z2138⟩,⟨(R Z2906 u128 128),(R (R (R Z7482 u16 16) u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 Z724 15),Z4512,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1533,Z5654,Z1533,Z1533⟩,⟨(R u109 Z2330 109),(R Z6853 u111 111),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3074 u64 64),(R (R Z7775 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z1015 68),Z4699,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1813,Z5737,Z1813,Z1813⟩,⟨Z2585,Z7085,Z2585,Z2585⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1088,(R Z5078 u106 106),Z1088,Z1088⟩,⟨(R u68 Z1857 68),(R Z5760 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2649,(R Z7142 u111 111),Z2649,Z2649⟩⟩,⟨⟨(R u14 Z248 14),Z3784,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u121 Z1271 121),Z5190,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2029 u111 111),Z5860,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2760 53),Z7384,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4258,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1435,Z5535,Z1435,Z1435⟩,⟨Z2210,(R (R Z6598 u64 64) u128 128),Z2210,Z2210⟩,⟨(R u121 Z2937 121),(R (R (R Z7631 u64 64) u111 111) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z859,(R Z4566 u106 106),Z859,Z859⟩,⟨(R u32 Z1617 32),Z5677,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2388,Z6928,Z2388,Z2388⟩,⟨(R Z3179 u64 64),(R (R (R Z7831 u64 64) u111 111) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3614,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1119,Z5129,Z1119,Z1119⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5783 u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2680,(R (R Z7187 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z335 4),Z3837,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1315,Z5361,Z1315,Z1315⟩,⟨Z2056,Z6006,Z2056,Z2056⟩,⟨(R u53 Z2807 53),(R (R (R Z7443 u16 16) u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z599,Z4374,Z599,Z599⟩,⟨Z1487,Z5553,Z1487,Z1487⟩,⟨Z2243,Z6739,Z2243,Z2243⟩,⟨(R u57 Z2956 57),Z7708,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z917,Z4608,Z917,Z917⟩,⟨Z1718,Z5700,Z1718,Z1718⟩,⟨(R Z2475 u64 64),(R (R Z7008 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3677,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1165 87),(R Z5148 u106 106),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1957,Z5807,Z1957,Z1957⟩,⟨Z2715,Z7268,Z2715,Z2715⟩⟩,⟨⟨Z384,Z3877,Z384,Z384⟩,⟨Z1340,Z5386,Z1340,Z1340⟩,⟨Z2079,(R (R Z6230 u64 64) u128 128),Z2079,Z2079⟩,⟨Z2859,(R (R Z7465 u16 16) u111 111),Z2859,Z2859⟩⟩,⟨⟨(R (R u14 Z675 14) u16 16),Z4478,(R (R u14 Z675 14) u16 16),(R (R u14 Z675 14) u16 16)⟩,⟨(R u14 Z1510 14),Z5576,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2276,(R (R Z6790 u16 16) u111 111),Z2276,Z2276⟩,⟨(R u121 Z3027 121),(R Z7751 u111 111),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z986 4),Z4682,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1777,Z5718,Z1777,Z1777⟩,⟨Z2507,(R Z7068 u16 16),Z2507,Z2507⟩,Z3353⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3727,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1205 u23 23),Z5173,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z1982,Z5844,Z1982,Z1982⟩,⟨(R u117 Z2740 117),(R Z7302 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4150 u106 106),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u91 Z1388 91),Z5413,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2147,(R Z6342 u16 16),Z2147,Z2147⟩,⟨(R Z2910 u128 128),(R (R (R Z7488 u16 16) u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R u15 Z729 15) u16 16),Z4526,(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨(R Z1548 u96 96),Z5659,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z6862 u64 64) u128 128),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3087,Z7792,Z3087,Z3087⟩⟩,⟨⟨(R u53 Z1032 53),Z4706,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1817,Z5742,Z1817,Z1817⟩,⟨Z2602,(R (R Z7106 u64 64) u128 128),Z2602,Z2602⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,Z5086,Z1101,Z1101⟩,⟨(R u68 Z1863 68),(R Z5771 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2666,(R (R Z7157 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R Z276 u78 78),Z3801,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1279 121),Z5333,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2033,Z5864,Z2033,Z2033⟩,⟨(R u117 Z2780 117),(R Z7392 u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4275 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1459,Z5539,Z1459,Z1459⟩,⟨Z2219,(R Z6642 u111 111),Z2219,Z2219⟩,⟨(R u121 Z2944 121),(R (R Z7659 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z882,(R Z4579 u106 106),Z882,Z882⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5688,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2409,(R Z6936 u16 16),Z2409,Z2409⟩,⟨Z3183,(R (R Z7845 u64 64) u128 128),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3620,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1124,Z5134,Z1124,Z1124⟩,⟨Z1924,(R Z5787 u106 106),Z1924,Z1924⟩,⟨Z2697,(R Z7198 u16 16),Z2697,Z2697⟩⟩,⟨⟨(R u4 Z347 4),Z3859,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1327,Z5368,Z1327,Z1327⟩,⟨Z2062,(R Z6090 u111 111),Z2062,Z2062⟩,⟨(R u53 Z2818 53),(R Z7448 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u109 Z645 109),Z4398,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1498 u125 125),Z5557,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2253,(R (R Z6763 u64 64) u128 128),Z2253,Z2253⟩,⟨(R u121 Z2977 121),(R (R Z7726 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 (R u87 Z948 87) 91),Z4619,(R u91 (R u87 Z948 87) 91),(R u91 (R u87 Z948 87) 91)⟩,⟨Z1729,Z5704,Z1729,Z1729⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z7026 u64 64) u128 128),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3686,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1174 87),(R Z5153 u106 106),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1964,Z5811,Z1964,Z1964⟩,⟨(R u53 Z2721 53),Z7283,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3881,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1372 91),Z5397,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2083,Z6274,Z2083,Z2083⟩,⟨(R Z2881 u64 64),(R (R Z7471 u16 16) u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4494,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 (R u14 Z1514 14) 32),Z5580,(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R Z2289 u106 106),(R (R Z6838 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3037 121),Z7759,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z999 68),Z4687,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1788,Z5722,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7073 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3756,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1215 87),Z5177,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z1998,Z5848,Z1998,Z1998⟩,⟨(R u117 Z2745 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4155,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1392 91),Z5417,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2157,Z6394,Z2157,Z2157⟩,⟨(R u57 Z2918 57),(R (R Z7530 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4542,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5663 u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2360,(R Z6878 u111 111),Z2360,Z2360⟩,⟨Z3094,Z7801,Z3094,Z3094⟩⟩,⟨⟨(R u117 Z1056 117),Z4716,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1827 4),Z5746,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2608,Z7124,Z2608,Z2608⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3586,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,Z5108,Z1107,Z1107⟩,⟨(R u53 Z1877 53),(R Z5775 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2670,Z7168,Z2670,Z2670⟩⟩,⟨⟨Z281,Z3827,Z281,Z281⟩,⟨Z1296,Z5339,Z1296,Z1296⟩,⟨Z2040,Z5868,Z2040,Z2040⟩,⟨(R u117 Z2784 117),(R Z7400 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4294,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1472,(R Z5544 u106 106),Z1472,Z1472⟩,⟨Z2235,(R Z6678 u111 111),Z2235,Z2235⟩,⟨(R u57 Z2948 57),(R (R Z7681 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z899,(R Z4585 u106 106),Z899,Z899⟩,⟨(R u65 Z1689 65),Z5692,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u15 Z2419 15),(R (R Z6958 u64 64) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R (R Z7850 u64 64) u111 111) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3644,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1128,(R Z5138 u106 106),Z1128,Z1128⟩,⟨Z1939,Z5798,Z1939,Z1939⟩,⟨Z2704,Z7248,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z366 68),Z3863,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1332,Z5372,Z1332,Z1332⟩,⟨Z2067,Z6146,Z2067,Z2067⟩,⟨(R u117 Z2835 117),(R (R (R Z7452 u16 16) u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u14 Z659 14),Z4404,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u32 Z1502 32),Z5568,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2258,(R (R Z6778 u64 64) u128 128),Z2258,Z2258⟩,⟨Z2999,(R Z7738 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u91 Z958 91),Z4660,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1744,(R Z5708 u106 106),Z1744,Z1744⟩,⟨Z2495,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2495,Z2495⟩,Z3321⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3696,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1178 87),Z5158,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1970,Z5815,Z1970,Z1970⟩,⟨(R u53 Z2726 53),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3885,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1377 91),Z5401,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u121 Z2123 121),(R Z6310 u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2895,(R (R Z7476 u16 16) u111 111),Z2895,Z2895⟩⟩,⟨⟨(R u15 Z720 15),Z4505,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1518,Z5584,Z1518,Z1518⟩,⟨Z2293,(R Z6845 u111 111),Z2293,Z2293⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7765 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z1008 68),Z4692,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1802,Z5733,Z1802,Z1802⟩,⟨Z2576,(R Z7077 u16 16),Z2576,Z2576⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3761,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1234 u96 96),Z5181,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2010,Z5852,Z2010,Z2010⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7359 u111 111),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R Z517 u27 27),Z4170,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u32 Z1412 32),Z5525,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2161,Z6494,Z2161,Z2161⟩,⟨(R u57 Z2927 57),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4548,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5668 u106 106),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u14 Z2364 14),(R Z6886 u16 16),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R Z3101 u128 128),(R (R Z7814 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),Z4725,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u4 Z1834 4),Z5750,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2613,Z7129,Z2613,Z2613⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3530,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,Z4732,Z1077,Z1077⟩,⟨(R u68 Z1851 68),(R Z5757 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2639,Z7137,Z2639,Z2639⟩⟩,⟨⟨Z225,Z3778,Z225,Z225⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5186,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2026,Z5857,Z2026,Z2026⟩,⟨(R u53 Z2757 53),(R Z7374 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z541 u79 79),Z4186,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1424 91),Z5530,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2196,Z6546,Z2196,Z2196⟩,⟨(R u121 Z2933 121),Z7606,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4556 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1607 32),Z5674,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u109 Z2376 109),(R Z6914 u111 111),(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7826 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3595,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1115,Z5114,Z1115,Z1115⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5780 u106 106),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2677,Z7179,Z2677,Z2677⟩⟩,⟨⟨(R u87 Z323 87),Z3832,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1310,Z5357,Z1310,Z1310⟩,⟨Z2053,(R Z5970 u16 16),Z2053,Z2053⟩,⟨(R u117 Z2789 117),(R (R (R Z7433 u16 16) u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4306,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1479,(R Z5549 u106 106),Z1479,Z1479⟩,⟨(R Z2240 u111 111),(R (R Z6730 u64 64) u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z2953 57),(R (R Z7696 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z913,Z4602,Z913,Z913⟩,⟨(R u65 Z1703 65),Z5697,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2455,(R (R Z7000 u64 64) u128 128),Z2455,Z2455⟩,Z3211⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3671,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1162 87),Z5145,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1949,Z5804,Z1949,Z1949⟩,⟨Z2710,Z7261,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z377 68),Z3874,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1337,(R Z5380 u106 106),Z1337,Z1337⟩,⟨Z2076,Z6206,Z2076,Z2076⟩,⟨(R u117 Z2846 117),(R (R (R Z7460 u16 16) u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u14 Z670 14),Z4420,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1507,Z5573,Z1507,Z1507⟩,⟨Z2273,(R Z6787 u16 16),Z2273,Z2273⟩,⟨(R u57 Z3011 57),(R (R Z7747 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z978 4),Z4671,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1763 u106 106),(R Z5714 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z7053 u16 16),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3341⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3721,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1196 32),Z5163,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1975,Z5841,Z1975,Z1975⟩,⟨(R u53 Z2736 53),(R Z7299 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z440,Z4144,Z440,Z440⟩,⟨(R u91 Z1385 91),Z5409,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2140,(R Z6330 u16 16),Z2140,Z2140⟩,⟨(R Z2907 u128 128),(R (R Z7483 u16 16) u111 111),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4514 u106 106),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1535,Z5656,Z1535,Z1535⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R Z6855 u64 64) u128 128),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R Z3075 u64 64),(R (R Z7786 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z1016 68),Z4701,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1814,Z5739,Z1814,Z1814⟩,⟨Z2597,Z7087,Z2597,Z2597⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1093,Z5081,Z1093,Z1093⟩,⟨(R u68 Z1859 68),(R Z5768 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2660,(R (R Z7144 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨Z251,Z3786,Z251,Z251⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5191,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2030,Z5861,Z2030,Z2030⟩,⟨(R u53 Z2761 53),(R Z7385 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4266,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1436,Z5536,Z1436,Z1436⟩,⟨Z2212,(R (R Z6626 u64 64) u128 128),Z2212,Z2212⟩,⟨(R u121 Z2938 121),(R (R Z7632 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z864,(R Z4570 u106 106),Z864,Z864⟩,⟨(R u32 (R Z1627 u16 16) 32),Z5678,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6929 u111 111),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3180 u64 64),(R (R Z7839 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3615,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1120,Z5131,Z1120,Z1120⟩,⟨(R u117 Z1913 117),(R Z5784 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2681,(R Z7192 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z340 4),Z3841,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1319,Z5362,Z1319,Z1319⟩,⟨Z2058,Z6010,Z2058,Z2058⟩,⟨(R u53 Z2808 53),(R Z7444 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4378,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R Z1495 u125 125),Z5554,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2245,Z6740,Z2245,Z2245⟩,⟨(R u121 Z2973 121),(R (R Z7711 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z938 u23 23) u27 27),Z4613,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z1720,Z5701,Z1720,Z1720⟩,⟨(R Z2476 u16 16),Z7012,(R Z2476 u16 16),(R Z2476 u16 16)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3680,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1167 87),(R Z5150 u106 106),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1959,Z5808,Z1959,Z1959⟩,⟨Z2716,Z7270,Z2716,Z2716⟩⟩,⟨⟨Z387,Z3878,Z387,Z387⟩,⟨(R u91 Z1368 91),Z5387,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2080,(R Z6234 u16 16),Z2080,Z2080⟩,⟨Z2869,(R Z7466 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R (R u14 Z676 14) u16 16),Z4480,(R (R u14 Z676 14) u16 16),(R (R u14 Z676 14) u16 16)⟩,⟨(R u32 Z1511 32),Z5577,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2278,(R (R (R Z6792 u16 16) u64 64) u128 128),Z2278,Z2278⟩,⟨(R u121 Z3028 121),(R (R Z7753 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z987 4),Z4683,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1779,Z5719,Z1779,Z1779⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7070 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3355⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3729,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1209 87),Z5174,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z1984,Z5845,Z1984,Z1984⟩,⟨(R u117 Z2741 117),(R Z7303 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z464,(R Z4151 u106 106),Z464,Z464⟩,⟨(R u91 Z1389 91),Z5414,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2149,(R (R (R Z6346 u16 16) u64 64) u128 128),Z2149,Z2149⟩,⟨(R Z2911 u128 128),(R (R Z7511 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R u15 Z730 15) u16 16),Z4530,(R (R u15 Z730 15) u16 16),(R (R u15 Z730 15) u16 16)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5660,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R Z6873 u64 64) u128 128),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨Z3088,(R (R Z7793 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u53 Z1041 53),Z4707,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1818,Z5743,Z1818,Z1818⟩,⟨Z2604,(R (R Z7117 u64 64) u128 128),Z2604,Z2604⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3568,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,Z5103,Z1103,Z1103⟩,⟨(R u68 Z1864 68),(R Z5772 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2667,(R (R Z7162 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨Z277,Z3806,Z277,Z277⟩,⟨(R u121 Z1280 121),Z5335,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2034,Z5865,Z2034,Z2034⟩,⟨(R u117 Z2781 117),(R (R Z7394 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4286,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1469,Z5540,Z1469,Z1469⟩,⟨Z2224,(R (R Z6650 u64 64) u128 128),Z2224,Z2224⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7666 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z885,(R Z4581 u106 106),Z885,Z885⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z5689,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R u15 Z2410 15),(R Z6940 u16 16),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R Z3184 u64 64),(R (R (R Z7847 u64 64) u111 111) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3633,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1125,Z5135,Z1125,Z1125⟩,⟨Z1925,(R Z5788 u106 106),Z1925,Z1925⟩,⟨Z2698,(R (R (R Z7201 u16 16) u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u4 Z353 4),Z3860,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1328,Z5369,Z1328,Z1328⟩,⟨Z2064,(R (R Z6098 u64 64) u128 128),Z2064,Z2064⟩,⟨(R u53 Z2820 53),(R Z7449 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4401,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1499 u125 125),Z5558,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2254,(R Z6764 u16 16),Z2254,Z2254⟩,⟨(R u121 Z2979 121),(R (R Z7729 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z952 91),Z4620,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1734,Z5705,Z1734,Z1734⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R Z7030 u64 64) u128 128),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3690,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1175 87),(R Z5154 u106 106),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1965,Z5812,Z1965,Z1965⟩,⟨(R u53 Z2722 53),(R Z7287 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3882,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1373 91),Z5398,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u57 Z2086 57),(R Z6282 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2883 u64 64),(R Z7472 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),Z4496,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 Z1515 32),Z5581,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2290 u106 106),Z6840,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7760 u111 111),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z1002 68),Z4689,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1789,Z5723,Z1789,Z1789⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7074 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3758,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1218 87),Z5178,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2000,Z5849,Z2000,Z2000⟩,⟨(R u117 Z2747 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4162,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1393 91),Z5521,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2158,(R (R Z6398 u64 64) u128 128),Z2158,Z2158⟩,⟨(R u57 Z2920 57),Z7535,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4545,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1553,(R Z5665 u106 106),Z1553,Z1553⟩,⟨(R u14 Z2361 14),(R (R Z6880 u64 64) u128 128),(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3098,(R (R Z7807 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u117 Z1058 117),Z4718,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1828 4),Z5747,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2609,Z7126,Z2609,Z2609⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,Z5109,Z1108,Z1108⟩,⟨(R u53 Z1881 53),(R Z5776 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2671,(R (R Z7169 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u15 Z290 15),Z3828,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1299,Z5352,Z1299,Z1299⟩,⟨Z2044,Z5869,Z2044,Z2044⟩,⟨(R u117 Z2785 117),(R Z7401 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4298,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1473,(R Z5545 u106 106),Z1473,Z1473⟩,⟨(R Z2236 u111 111),(R (R Z6686 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z2949 57),(R (R Z7684 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z901,(R Z4586 u106 106),Z901,Z901⟩,⟨(R u65 Z1692 65),Z5693,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u15 Z2420 15),Z6961,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7851 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3645,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1156 87),Z5139,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1942,Z5799,Z1942,Z1942⟩,⟨Z2705,Z7250,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z367 68),Z3864,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1333,(R Z5373 u106 106),Z1333,Z1333⟩,⟨Z2068,Z6150,Z2068,Z2068⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7453 u16 16),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u14 Z660 14),Z4406,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u32 (R u14 Z1503 14) 32),Z5569,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2259,(R Z6781 u16 16),Z2259,Z2259⟩,⟨(R u57 Z3000 57),Z7739,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u91 (R u87 Z961 87) 91),Z4664,(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨Z1750,(R Z5710 u106 106),Z1750,Z1750⟩,⟨Z2498,(R (R Z7036 u64 64) u128 128),Z2498,Z2498⟩,Z3331⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3710,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1179 87),Z5159,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1971,Z5816,Z1971,Z1971⟩,⟨(R u53 Z2728 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3886,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1378 91),Z5402,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2125 121),(R Z6314 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2897,(R (R (R Z7478 u16 16) u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u15 Z721 15),Z4506,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u14 Z1519 14),Z5585,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R Z2294 u106 106),(R (R Z6847 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3052,(R (R (R Z7767 u64 64) u111 111) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z1010 68),Z4694,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1803,Z5734,Z1803,Z1803⟩,⟨Z2581,(R Z7078 u16 16),Z2581,Z2581⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3762,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1235,Z5182,Z1235,Z1235⟩,⟨Z2013,Z5853,Z2013,Z2013⟩,⟨Z2753,(R (R Z7361 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z522 91),Z4174,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u32 Z1413 32),Z5526,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2162,(R (R Z6529 u64 64) u128 128),Z2162,Z2162⟩,⟨(R u57 Z2928 57),(R (R Z7577 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4550,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u15 Z1569 15),(R Z5669 u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2365,(R (R Z6900 u64 64) u128 128),Z2365,Z2365⟩,⟨Z3102,(R Z7815 u111 111),Z3102,Z3102⟩⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),Z4726,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u4 Z1836 4),Z5751,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2623,Z7132,Z2623,Z2623⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3531,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1082,Z5074,Z1082,Z1082⟩,⟨(R u68 Z1853 68),(R Z5758 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2645,Z7139,Z2645,Z2645⟩⟩,⟨⟨Z228,Z3780,Z228,Z228⟩,⟨(R u121 Z1268 121),Z5188,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2027 u111 111),Z5858,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2758 53),(R (R Z7376 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z546,Z4187,Z546,Z546⟩,⟨(R u91 Z1429 91),Z5531,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2198,Z6562,Z2198,Z2198⟩,⟨(R u121 Z2934 121),(R (R Z7617 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4562 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1608 32),Z5675,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u109 Z2377 109),(R (R Z6916 u64 64) u128 128),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7827 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1116,Z5127,Z1116,Z1116⟩,⟨(R u117 Z1907 117),(R Z5781 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2678,Z7184,Z2678,Z2678⟩⟩,⟨⟨(R Z329 u79 79),Z3833,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1311,Z5359,Z1311,Z1311⟩,⟨Z2054,Z5990,Z2054,Z2054⟩,⟨Z2805,(R Z7434 u16 16),Z2805,Z2805⟩⟩,⟨⟨(R u68 Z592 68),Z4310,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1481,(R Z5550 u106 106),Z1481,Z1481⟩,⟨(R Z2241 u111 111),(R Z6733 u16 16),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z2954 57),Z7701,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z914,Z4604,Z914,Z914⟩,⟨Z1706,Z5698,Z1706,Z1706⟩,⟨Z2456,Z7005,Z2456,Z2456⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3674,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1163 87),Z5146,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1950,Z5805,Z1950,Z1950⟩,⟨Z2713,(R Z7262 u111 111),Z2713,Z2713⟩⟩,⟨⟨(R u68 Z378 68),Z3875,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1338,(R Z5381 u106 106),Z1338,Z1338⟩,⟨Z2077,Z6214,Z2077,Z2077⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7461 u16 16),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u14 Z671 14),Z4470,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u14 Z1508 14),Z5574,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2274,(R Z6788 u16 16),Z2274,Z2274⟩,⟨(R u57 Z3013 57),Z7749,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z982 4),Z4674,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1764 u106 106),(R Z5715 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2505 u111 111) u128 128),Z7058,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3351⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3725,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1197 32),Z5164,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1976,Z5842,Z1976,Z1976⟩,⟨(R u117 Z2737 117),(R Z7300 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z444,Z4146,Z444,Z444⟩,⟨(R u91 Z1386 91),Z5411,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2141,(R Z6334 u16 16),Z2141,Z2141⟩,⟨Z2908,(R (R (R Z7485 u16 16) u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R (R u15 Z726 15) u16 16),Z4518,(R (R u15 Z726 15) u16 16),(R (R u15 Z726 15) u16 16)⟩,⟨Z1544,Z5657,Z1544,Z1544⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z6859,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨(R Z3078 u64 64),(R (R Z7790 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1018,Z4702,Z1018,Z1018⟩,⟨Z1815,Z5740,Z1815,Z1815⟩,⟨Z2600,Z7090,Z2600,Z2600⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1098,Z5082,Z1098,Z1098⟩,⟨(R u68 Z1860 68),(R Z5769 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2661,Z7148,Z2661,Z2661⟩⟩,⟨⟨Z264,Z3787,Z264,Z264⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5192,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2031,Z5862,Z2031,Z2031⟩,⟨(R u53 Z2762 53),(R (R Z7387 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4270,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1446 u96 96),Z5537,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2215,Z6630,Z2215,Z2215⟩,⟨(R u121 Z2942 121),(R (R Z7642 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z871,(R Z4574 u106 106),Z871,Z871⟩,⟨(R (R u32 Z1628 32) u64 64),Z5679,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2407,(R (R Z6931 u64 64) u128 128),Z2407,Z2407⟩,⟨(R Z3181 u64 64),(R (R (R Z7841 u64 64) u111 111) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3616,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1122,Z5132,Z1122,Z1122⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5785 u106 106),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2693,(R Z7196 u16 16),Z2693,Z2693⟩⟩,⟨⟨(R u4 Z341 4),Z3854,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1325,Z5364,Z1325,Z1325⟩,⟨Z2059,(R Z6018 u111 111),Z2059,Z2059⟩,⟨(R u53 Z2809 53),(R Z7445 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u14 Z607 14),(R Z4382 u106 106),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R Z1496 u125 125),Z5555,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2248,(R (R Z6747 u64 64) u128 128),Z2248,Z2248⟩,⟨(R u121 Z2974 121),(R (R Z7722 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z941 u27 27),Z4614,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1724,Z5702,Z1724,Z1724⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z7015 u64 64) u128 128),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3237⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3683,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1169 87),(R Z5151 u106 106),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1961,Z5809,Z1961,Z1961⟩,⟨Z2717,Z7274,Z2717,Z2717⟩⟩,⟨⟨(R u1 Z389 1),Z3879,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1369 91),Z5388,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2081,Z6266,Z2081,Z2081⟩,⟨Z2878,(R (R (R Z7467 u16 16) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u14 Z677 14),Z4486,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z5578,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2285,(R (R Z6805 u64 64) u128 128),Z2285,Z2285⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7755,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u4 Z989 4),Z4685,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1782,Z5720,Z1782,Z1782⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7071 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3357⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3730,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1211 87),Z5175,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1986,Z5846,Z1986,Z1986⟩,⟨(R u117 Z2742 117),(R (R Z7304 u16 16) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4153,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1390 91),Z5415,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2151,Z6362,Z2151,Z2151⟩,⟨(R u57 Z2914 57),(R (R Z7521 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z731 15),Z4534,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5661,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2348,(R Z6875 u111 111),Z2348,Z2348⟩,⟨Z3092,(R (R (R Z7795 u64 64) u111 111) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u53 Z1043 53),Z4714,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1822 4),Z5744,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2606,Z7120,Z2606,Z2606⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1104,(R Z5105 u106 106),Z1104,Z1104⟩,⟨Z1871,(R Z5773 u106 106),Z1871,Z1871⟩,⟨Z2668,(R (R Z7166 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R Z279 u78 78),Z3823,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1288,Z5337,Z1288,Z1288⟩,⟨Z2036,Z5866,Z2036,Z2036⟩,⟨(R u117 Z2782 117),(R (R (R Z7396 u64 64) u111 111) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4290,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1470,Z5541,Z1470,Z1470⟩,⟨Z2225,(R Z6662 u111 111),Z2225,Z2225⟩,⟨Z2946,(R (R Z7672 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z895,(R Z4582 u106 106),Z895,Z895⟩,⟨Z1659,Z5690,Z1659,Z1659⟩,⟨(R u15 Z2411 15),(R Z6942 u16 16),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3203,(R (R Z7848 u64 64) u128 128),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3635,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1126,Z5136,Z1126,Z1126⟩,⟨Z1935,Z5796,Z1935,Z1935⟩,⟨Z2699,Z7211,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z361 68),Z3861,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1330,Z5370,Z1330,Z1330⟩,⟨Z2065,(R Z6110 u16 16),Z2065,Z2065⟩,⟨(R u117 Z2833 117),(R (R Z7450 u16 16) u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u14 Z657 14),Z4402,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1500,Z5566,Z1500,Z1500⟩,⟨Z2255,Z6769,Z2255,Z2255⟩,⟨(R u121 Z2981 121),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 (R u87 Z954 87) 91),Z4650,(R u91 (R u87 Z954 87) 91),(R u91 (R u87 Z954 87) 91)⟩,⟨Z1735,Z5706,Z1735,Z1735⟩,⟨Z2491,(R Z7031 u111 111),Z2491,Z2491⟩,(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3691,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1176 87),(R Z5155 u106 106),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1966,Z5813,Z1966,Z1966⟩,⟨(R u53 Z2724 53),Z7288,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3883,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1374 91),Z5399,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u57 Z2093 57),(R Z6294 u16 16),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2885 u64 64),(R (R (R Z7473 u16 16) u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u15 Z718 15),Z4498,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z5582,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R Z2291 u106 106),Z6843,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3039 121),(R (R Z7762 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z1004 68),Z4690,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1796,Z5724,Z1796,Z1796⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7075 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3759,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1221,Z5179,Z1221,Z1221⟩,⟨Z2007,Z5850,Z2007,Z2007⟩,⟨(R u117 Z2748 117),Z7353,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4166,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1394,(R Z5522 u106 106),Z1394,Z1394⟩,⟨Z2159,(R (R Z6446 u64 64) u128 128),Z2159,Z2159⟩,⟨(R u57 Z2921 57),(R (R Z7538 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4546,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5666 u106 106),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2362,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2362,Z2362⟩,⟨(R Z3099 u128 128),(R (R Z7811 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u117 Z1059 117),Z4720,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1831 4),Z5748,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2610,(R (R Z7127 u64 64) u128 128),Z2610,Z2610⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3591,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1110,Z5110,Z1110,Z1110⟩,⟨(R Z1893 u45 45),(R Z5777 u106 106),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2672,(R (R (R Z7171 u64 64) u111 111) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R Z304 u23 23),Z3829,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1300,(R Z5353 u106 106),Z1300,Z1300⟩,⟨Z2046,Z5870,Z2046,Z2046⟩,⟨(R u117 Z2786 117),(R (R (R Z7410 u16 16) u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4302,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1474,(R Z5546 u106 106),Z1474,Z1474⟩,⟨(R Z2237 u111 111),(R (R (R Z6706 u64 64) u111 111) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2950 57),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z903,(R Z4587 u106 106),Z903,Z903⟩,⟨(R u65 Z1694 65),Z5694,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u15 Z2421 15),(R (R Z6970 u64 64) u128 128),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R (R Z7852 u64 64) u111 111) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3647,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z1158 87),Z5141,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1945,Z5800,Z1945,Z1945⟩,⟨Z2706,Z7252,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z371 68),Z3866,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1334,(R Z5375 u106 106),Z1334,Z1334⟩,⟨Z2070,(R Z6158 u111 111),Z2070,Z2070⟩,⟨(R u117 Z2843 117),(R Z7455 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u14 Z661 14),Z4410,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u32 Z1504 32),Z5570,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2264,(R Z6782 u16 16),Z2264,Z2264⟩,⟨(R u57 Z3001 57),(R (R Z7740 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z970,Z4666,Z970,Z970⟩,⟨(R Z1760 u106 106),(R Z5711 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z7038 u16 16),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3333⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3712,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1180 87),Z5160,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1972,Z5838,Z1972,Z1972⟩,⟨(R u53 Z2729 53),(R Z7295 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4126,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1379 91),Z5405,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6318 u16 16),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2901,(R Z7479 u16 16),Z2901,Z2901⟩⟩,⟨⟨(R u15 Z722 15),Z4507,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u14 Z1520 14),Z5586,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u109 Z2326 109),Z6848,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3072,(R (R Z7768 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z1012 68),Z4697,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1805,Z5735,Z1805,Z1805⟩,⟨Z2582,(R (R Z7079 u16 16) u111 111),Z2582,Z2582⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3763,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1242 57),Z5183,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2016,Z5854,Z2016,Z2016⟩,⟨(R u53 Z2754 53),(R Z7367 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z523,Z4178,Z523,Z523⟩,⟨(R Z1418 u27 27),Z5527,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2189,(R (R Z6530 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u57 Z2929 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4551,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u91 (R u87 Z1590 87) 91),(R Z5670 u106 106),(R u91 (R u87 Z1590 87) 91),(R u91 (R u87 Z1590 87) 91)⟩,⟨(R u14 Z2366 14),Z6901,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R Z3103 u128 128),(R (R (R Z7816 u64 64) u111 111) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u117 Z1067 117),Z4727,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1837 4),Z5752,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2634,Z7133,Z2634,Z2634⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3546,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1087,Z5076,Z1087,Z1087⟩,⟨(R u68 Z1854 68),(R Z5759 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2647,Z7141,Z2647,Z2647⟩⟩,⟨⟨(R u14 Z243 14),Z3782,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u121 Z1270 121),Z5189,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2028 u111 111),Z5859,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2759 53),(R Z7380 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4188,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1430 91),(R Z5532 u106 106),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2207,(R (R Z6566 u64 64) u128 128),Z2207,Z2207⟩,⟨(R u121 Z2936 121),(R Z7620 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4564 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1611 32),Z5676,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u109 Z2382 109),Z6923,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3158,(R (R Z7829 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3613,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1117,(R Z5128 u106 106),Z1117,Z1117⟩,⟨(R u117 Z1909 117),(R Z5782 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2679,(R Z7185 u111 111),Z2679,Z2679⟩⟩,⟨⟨Z334,Z3835,Z334,Z334⟩,⟨Z1313,Z5360,Z1313,Z1313⟩,⟨Z2055,Z6002,Z2055,Z2055⟩,⟨Z2806,(R Z7439 u16 16),Z2806,Z2806⟩⟩,⟨⟨Z595,Z4312,Z595,Z595⟩,⟨Z1485,Z5552,Z1485,Z1485⟩,⟨Z2242,Z6738,Z2242,Z2242⟩,⟨(R u57 Z2955 57),Z7707,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z916,Z4606,Z916,Z916⟩,⟨Z1712,Z5699,Z1712,Z1712⟩,⟨Z2459,(R Z7006 u111 111),Z2459,Z2459⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3675,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1164 87),Z5147,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1954,Z5806,Z1954,Z1954⟩,⟨Z2714,(R (R Z7264 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u68 Z379 68),Z3876,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1339,Z5383,Z1339,Z1339⟩,⟨Z2078,(R Z6222 u111 111),Z2078,Z2078⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7464 u16 16),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4474 u106 106),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1509,Z5575,Z1509,Z1509⟩,⟨Z2275,(R Z6789 u16 16),Z2275,Z2275⟩,⟨(R u121 Z3026 121),Z7750,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z984 4),Z4678,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1765,(R Z5716 u106 106),Z1765,Z1765⟩,⟨(R Z2506 u128 128),(R (R Z7067 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3352⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3726,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1202 32),Z5172,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1977,Z5843,Z1977,Z1977⟩,⟨(R u117 Z2738 117),(R Z7301 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4149 u106 106),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u91 Z1387 91),Z5412,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2145,(R (R Z6338 u16 16) u111 111),Z2145,Z2145⟩,⟨(R Z2909 u128 128),(R (R (R (R Z7487 u16 16) u64 64) u111 111) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),Z4520,(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5658,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z6860 u111 111),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3086,(R Z7791 u111 111),Z3086,Z3086⟩⟩,⟨⟨Z1023,Z4703,Z1023,Z1023⟩,⟨Z1816,Z5741,Z1816,Z1816⟩,⟨Z2601,(R (R Z7094 u64 64) u128 128),Z2601,Z2601⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1100,Z5085,Z1100,Z1100⟩,⟨(R u68 Z1862 68),(R Z5770 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2665,(R (R Z7151 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R Z275 u78 78),Z3789,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5328,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2032,Z5863,Z2032,Z2032⟩,⟨(R u53 Z2763 53),(R (R Z7391 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4274 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,Z5538,Z1447,Z1447⟩,⟨Z2217,Z6634,Z2217,Z2217⟩,⟨(R u121 Z2943 121),(R (R Z7651 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z879,(R Z4578 u106 106),Z879,Z879⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5687,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u15 Z2408 15),(R Z6934 u16 16),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3182 u64 64),(R Z7843 u111 111),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3619,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1123,Z5133,Z1123,Z1123⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5786 u106 106),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2694,(R Z7197 u16 16),Z2694,Z2694⟩⟩,⟨⟨(R u4 Z346 4),Z3858,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1326,Z5366,Z1326,Z1326⟩,⟨Z2061,Z6022,Z2061,Z2061⟩,⟨(R u53 Z2817 53),(R Z7447 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u109 Z644 109),Z4386,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1497 u125 125),Z5556,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2252,(R Z6749 u16 16),Z2252,Z2252⟩,⟨(R u121 Z2976 121),Z7723,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z942 u23 23) u27 27),Z4618,(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨Z1726,Z5703,Z1726,Z1726⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z7021 u64 64) u128 128),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3684,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u87 Z1172 87),(R Z5152 u106 106),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1963,Z5810,Z1963,Z1963⟩,⟨Z2718,(R (R Z7282 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R u65 Z415 65),Z3880,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1370 91),Z5389,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2082,Z6270,Z2082,Z2082⟩,⟨(R Z2880 u64 64),(R Z7468 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R u14 Z678 14) u16 16),Z4490,(R (R u14 Z678 14) u16 16),(R (R u14 Z678 14) u16 16)⟩,⟨(R u32 Z1513 32),Z5579,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2287,(R (R Z6828 u64 64) u128 128),Z2287,Z2287⟩,⟨(R u121 Z3036 121),(R (R Z7758 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z990 4),Z4686,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1787,Z5721,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7072 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3359⟩⟩,⟨⟨⟨Z175,Z3754,Z175,Z175⟩,⟨(R u87 Z1212 87),Z5176,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1995,Z5847,Z1995,Z1995⟩,⟨(R u117 Z2744 117),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4154,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1391 91),Z5416,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2154,Z6370,Z2154,Z2154⟩,⟨(R u57 Z2917 57),(R Z7528 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4538,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R Z1551 u78 78),Z5662,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2359,(R (R Z6877 u64 64) u128 128),Z2359,Z2359⟩,⟨Z3093,(R (R Z7796 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),Z4715,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u4 Z1825 4),Z5745,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2607,Z7123,Z2607,Z2607⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3585,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,Z5106,Z1105,Z1105⟩,⟨(R u53 Z1874 53),(R Z5774 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2669,(R Z7167 u111 111),Z2669,Z2669⟩⟩,⟨⟨(R Z280 u78 78),Z3826,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1291,Z5338,Z1291,Z1291⟩,⟨Z2038,Z5867,Z2038,Z2038⟩,⟨(R u117 Z2783 117),(R (R Z7397 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4291,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1471,(R Z5542 u106 106),Z1471,Z1471⟩,⟨Z2230,(R (R Z6670 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u57 Z2947 57),(R (R Z7677 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z897,(R Z4583 u106 106),Z897,Z897⟩,⟨(R u1 Z1663 1),Z5691,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2418,(R (R (R Z6945 u16 16) u64 64) u128 128),Z2418,Z2418⟩,⟨Z3204,(R Z7849 u111 111),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3642,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1127,Z5137,Z1127,Z1127⟩,⟨Z1937,Z5797,Z1937,Z1937⟩,⟨Z2703,(R (R Z7237 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R u68 Z365 68),Z3862,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1331,Z5371,Z1331,Z1331⟩,⟨Z2066,Z6142,Z2066,Z2066⟩,⟨(R u117 Z2834 117),(R Z7451 u16 16),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u14 Z658 14),Z4403,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u32 Z1501 32),Z5567,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2256,(R Z6776 u111 111),Z2256,Z2256⟩,⟨(R Z2998 u106 106),(R (R Z7732 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u87 Z956 87),Z4658,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1738,Z5707,Z1738,Z1738⟩,⟨Z2493,(R (R Z7033 u64 64) u128 128),Z2493,Z2493⟩,Z3317⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3692,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1177 87),(R Z5156 u106 106),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1968,Z5814,Z1968,Z1968⟩,⟨(R u53 Z2725 53),(R (R Z7289 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3884,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1375 91),Z5400,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6306 u16 16),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2891,(R Z7475 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R u15 Z719 15),Z4502,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u14 Z1517 14),Z5583,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R Z2292 u106 106),Z6844,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7763 u111 111),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z1006 68),Z4691,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1797,Z5732,Z1797,Z1797⟩,⟨Z2560,(R Z7076 u16 16),Z2560,Z2560⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3760,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1224,Z5180,Z1224,Z1224⟩,⟨Z2009,Z5851,Z2009,Z2009⟩,⟨(R u117 Z2751 117),Z7358,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z493,Z4168,Z493,Z493⟩,⟨(R u32 Z1407 32),Z5523,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2160,(R (R Z6490 u64 64) u128 128),Z2160,Z2160⟩,⟨(R u57 Z2922 57),(R Z7561 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4547,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1557 32),(R Z5667 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u14 Z2363 14),(R (R Z6883 u64 64) u128 128),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R Z3100 u128 128),(R Z7812 u111 111),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),Z4722,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u4 Z1833 4),Z5749,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2611,Z7128,Z2611,Z2611⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3593,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1113,Z5111,Z1113,Z1113⟩,⟨(R u117 Z1900 117),(R Z5778 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2674,(R (R Z7172 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u87 Z310 87),Z3830,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨Z1302,Z5354,Z1302,Z1302⟩,⟨Z2051,Z5871,Z2051,Z2051⟩,⟨(R u117 Z2787 117),(R Z7413 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4303,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1475,(R Z5547 u106 106),Z1475,Z1475⟩,⟨(R Z2238 u111 111),(R (R Z6710 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z2951 57),(R (R Z7687 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z908,(R Z4588 u106 106),Z908,Z908⟩,⟨(R u65 Z1698 65),Z5695,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2422 u45 45),(R (R Z6981 u64 64) u128 128),(R Z2422 u45 45),(R Z2422 u45 45)⟩,(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3651,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1160 87),Z5142,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1946,Z5801,Z1946,Z1946⟩,⟨Z2707,(R Z7254 u111 111),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z372 68),Z3868,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1335,(R Z5378 u106 106),Z1335,Z1335⟩,⟨Z2071,Z6162,Z2071,Z2071⟩,⟨(R u117 Z2844 117),(R Z7457 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u14 Z662 14),Z4414,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1505,Z5571,Z1505,Z1505⟩,⟨Z2267,(R Z6783 u16 16),Z2267,Z2267⟩,⟨(R u57 Z3002 57),Z7743,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z973 4),Z4669,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1761,(R Z5712 u106 106),Z1761,Z1761⟩,⟨(R Z2502 u111 111),Z7049,(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3337⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3713,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1181 87),Z5161,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1973,Z5839,Z1973,Z1973⟩,⟨(R u53 Z2732 53),(R Z7297 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4134,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1381 91),Z5407,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6322 u16 16),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2904,(R (R Z7480 u16 16) u111 111),Z2904,Z2904⟩⟩,⟨⟨(R u15 Z723 15),Z4510,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1531,(R Z5653 u106 106),Z1531,Z1531⟩,⟨(R u109 Z2328 109),Z6852,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3073 u64 64),Z7772,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z1013 68),Z4698,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1808,Z5736,Z1808,Z1808⟩,⟨Z2584,(R (R (R Z7081 u16 16) u64 64) u128 128),Z2584,Z2584⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3775,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1253 57),Z5184,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2024 u111 111),Z5855,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2755 53),(R (R Z7369 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u91 Z529 91),Z4182,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1422 91),Z5528,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2191,Z6534,Z2191,Z2191⟩,⟨(R u121 Z2930 121),Z7593,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4552,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u91 Z1592 91),(R Z5671 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u14 Z2367 14),Z6908,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R Z3104 u128 128),(R (R Z7822 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u117 Z1069 117),Z4728,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1838 4),(R Z5754 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2635,(R Z7134 u111 111),Z2635,Z2635⟩,Z3505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35945 ok35945)
