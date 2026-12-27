import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s22152 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102263507337244) (lf 90117) (lf 90117)) (node (lf 127005338443943) (lf 1144013269854765108) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 1022439172210409508) (lf 1663051) (lf 1663051)) (lf 17248919729)) (node (node (lf 1138699) (lf 1026922978548154426) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 139646433427510) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098997070630109380) (lf 6493920523659648335884) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 13872496543863466164312)) (node (node (lf 14161240211) (lf 102258474139676) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 8412679184486756958292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1576312102422495310) (lf 1153024868766679062) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3162395)) (node (node (lf 2214830101) (lf 94566053494828) (lf 2214830101) (lf 2214830101)) (node (lf 499745) (lf 1022425976594284558) (lf 499745) (lf 499745)) (lf 15638241481) (lf 3391835))) (node (node (node (lf 1204363) (lf 918828890909671468) (lf 1204363) (lf 1204363)) (node (lf 7046832169) (lf 954862085102796852) (lf 7046832169) (lf 7046832169)) (node (lf 5167947789) (lf 1022425978875985968) (lf 5167947789) (lf 5167947789)) (lf 111830139851395718072385586)) (node (node (lf 24740957921293) (lf 113258758094926) (lf 24740957921293) (lf 24740957921293)) (node (lf 797232803100295312) (lf 9298122885732774887482) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804250415303) (lf 1153024868095590412) (lf 135804250415303) (lf 135804250415303)) (lf 14093884496544902529118)) (node (node (lf 1237015) (lf 927853678659469340) (lf 1237015) (lf 1237015)) (node (lf 4094124085) (lf 117655797973078) (lf 4094124085) (lf 4094124085)) (node (lf 140752388292768) (lf 7010555471708161441828) (lf 140752388292768) (lf 140752388292768)) (lf 3211559)) (node (node (lf 12819112079) (lf 94566053789740) (lf 12819112079) (lf 12819112079)) (node (lf 97926090784102505085681668) (lf 1022425976996937748) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1941707) (lf 3359079))) (node (node (node (lf 122887) (lf 1144009971790233646) (lf 122887) (lf 122887)) (node (lf 12550791339) (lf 1144016568389681206) (lf 12550791339) (lf 12550791339)) (node (lf 122609439662223) (lf 140752723607612) (lf 122609439662223) (lf 122609439662223)) (lf 9224480056518695862450)) (node (node (lf 11745222795) (lf 126452763656294) (lf 11745222795) (lf 11745222795)) (node (lf 7852171285) (lf 954875277229064268) (lf 7852171285) (lf 7852171285)) (node (lf 103972048106303450790821912) (lf 8191210130727875624974) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3162371)) (node (node (lf 5972893717) (lf 963886874261880860) (lf 5972893717) (lf 5972893717)) (node (lf 68723570810925) (lf 9371981942711529554020) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076773038304280612) (lf 1153040263674527792) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440955)) (node (node (lf 1318945) (lf 1144009971319881774) (lf 1318945) (lf 1318945)) (node (lf 47834057990211) (lf 1022405086678351898) (lf 47834057990211) (lf 47834057990211)) (lf 8389500973) (lf 3252619))) (node (node (node (lf 1106053) (lf 112159112134710) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488486564) (lf 1144030862041055286) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430150867) (lf 1044959921408114758) (lf 14430150867) (lf 14430150867)) (lf 16443547829)) (node (node (lf 10805715087) (lf 810743593928343580) (lf 10805715087) (lf 10805715087)) (node (lf 34638307680295) (lf 954876378753957966) (lf 34638307680295) (lf 34638307680295)) (node (lf 8389353557) (lf 7010501419716539875348) (lf 8389353557) (lf 8389353557)) (lf 3211535)) (node (node (lf 10404369013426366930962) (lf 125352379449372) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8523341879) (lf 1022425976460066828) (lf 8523341879) (lf 8523341879)) (node (lf 135805189808295) (lf 999903577189777470) (lf 135805189808295) (lf 135805189808295)) (lf 3260743)) (node (node (lf 125905692565667) (lf 9298113871936450363438) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528773) (lf 1022413883174158368) (lf 4899528773) (lf 4899528773)) (lf 8523735119) (lf 3408255)))) (node (node (node (node (lf 155659) (lf 117656804573212) (lf 155659) (lf 155659)) (node (lf 1035920284480454790) (lf 837768492777685044) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893214411) (lf 1022420480646676518) (lf 13893214411) (lf 13893214411)) (lf 130857723297968)) (node (node (lf 5033385995) (lf 927853682484691020) (lf 5033385995) (lf 5033385995)) (node (lf 8781505959783715651726) (lf 918836584605384762) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098997070629994644) (lf 6493947545257412608012) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 1007675)) (node (node (lf 46732801187861) (lf 117653515976732) (lf 46732801187861) (lf 46732801187861)) (node (lf 105016045559979) (lf 9371909876321398472788) (lf 105016045559979) (lf 105016045559979)) (node (lf 1827023) (lf 7010483408616565243930) (lf 1827023) (lf 1827023)) (lf 3490077)) (node (node (lf 33537050976269) (lf 837764094731173932) (lf 33537050976269) (lf 33537050976269)) (node (lf 1597507) (lf 1044959917650018318) (lf 1597507) (lf 1597507)) (lf 893027) (lf 3178845))) (node (node (node (lf 1597587) (lf 94566926450732) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 1035926877187555380) (lf 15637749927) (lf 15637749927)) (node (lf 112713499443340) (lf 1044959919931719728) (lf 112713499443340) (lf 112713499443340)) (lf 2007251)) (node (node (lf 112711552835723) (lf 116556286296071) (lf 112711552835723) (lf 112711552835723)) (node (lf 3959873587) (lf 1135009369000984634) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 6493920524759159963662) (lf 122609976533143) (lf 122609976533143)) (lf 115457101795695841518534718)) (node (node (lf 10256777044238889312262) (lf 1026932871938015260) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 33539064504349) (lf 9298194958719975735382) (lf 33539064504349) (lf 33539064504349)) (node (lf 827491) (lf 1153024869706203172) (lf 827491) (lf 827491)) (lf 3457325)) (node (node (lf 12819062935) (lf 9371981911925203976236) (lf 12819062935) (lf 12819062935)) (node (lf 117111747289283) (lf 1044959918052671508) (lf 117111747289283) (lf 117111747289283)) (lf 1958059) (lf 3539303))) (node (node (node (lf 1171591) (lf 918833288956182580) (lf 1171591) (lf 1171591)) (node (lf 1417261) (lf 112158239719478) (lf 1417261) (lf 1417261)) (node (lf 1071978770998050958) (lf 1130525565012131902) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8121131093)) (node (node (lf 1187857) (lf 138547391594616) (lf 1187857) (lf 1187857)) (node (lf 134702859460773) (lf 9298122895628379537484) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441764553) (lf 140747018469390) (lf 119311441764553) (lf 119311441764553)) (lf 3383707)) (node (node (lf 10268893333) (lf 116556286296092) (lf 10268893333) (lf 10268893333)) (node (lf 139100906021045) (lf 9372081023002843512934) (lf 139100906021045) (lf 139100906021045)) (node (lf 134705543946405) (lf 7969849227131725791292) (lf 134705543946405) (lf 134705543946405)) (lf 3350935)) (node (node (lf 2617548835) (lf 837765194242801710) (lf 2617548835) (lf 2617548835)) (node (lf 118211393167559) (lf 1022413882771505178) (lf 118211393167559) (lf 118211393167559)) (lf 1941709) (lf 3449251))) (node (node (node (lf 1646727) (lf 125353251864630) (lf 1646727) (lf 1646727)) (node (lf 1433647) (lf 125351037190198) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 127558583386192) (lf 14430134419) (lf 14430134419)) (lf 8121147479)) (node (node (lf 11879587985) (lf 95663551791132) (lf 11879587985) (lf 11879587985)) (node (lf 450613) (lf 8412679181188222074958) (lf 450613) (lf 450613)) (node (lf 8389353501) (lf 7231916391796985692180) (lf 8389353501) (lf 8389353501)) (lf 3178773)) (node (node (lf 102264984453258) (lf 1135033558256893980) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705583) (lf 1044959917515800588) (lf 69823216705583) (lf 69823216705583)) (node (lf 66527500755045) (lf 8560181070686570725444) (lf 66527500755045) (lf 66527500755045)) (lf 3244369)) (node (node (lf 6641602578041397330052) (lf 95665565417518) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 1022425977802244128) (lf 5436416069) (lf 5436416069)) (lf 2089199) (lf 3539327)))) (node (node (node (node (lf 548883) (lf 126452897726492) (lf 548883) (lf 548883)) (node (lf 2751782949) (lf 918833286070501428) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 124805710479398) (lf 13893197963) (lf 13893197963)) (lf 974965)) (node (node (lf 13624254603) (lf 112156226453511) (lf 13624254603) (lf 13624254603)) (node (lf 3288719377) (lf 927843783860142138) (lf 3288719377) (lf 3288719377)) (node (lf 48934106488855) (lf 6936696424625011425292) (lf 48934106488855) (lf 48934106488855)) (lf 2072701)) (node (node (lf 83418980840616371656237060) (lf 8053506076) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105015911276699) (lf 1135023662652145748) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114587351) (lf 8191210137324945391642) (lf 17114587351) (lf 17114587351)) (lf 3277089)) (node (node (lf 85835946946058649289785356) (lf 927836087278747692) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13356277955) (lf 1022401787740766228) (lf 13356277955) (lf 13356277955)) (lf 909411) (lf 3244383))) (node (node (node (lf 172037) (lf 95666437537838) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 9371972909123995729972) (lf 1400875) (lf 1400875)) (node (lf 129756131000460) (lf 140754334122032) (lf 129756131000460) (lf 129756131000460)) (lf 2023635)) (node (node (lf 918828891447050372) (lf 125351037190149) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170915) (lf 1144016568390189114) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571222) (lf 1153009475066789902) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445881521099734106302)) (node (node (lf 963853893275631750) (lf 954876376337989660) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570860061) (lf 1035953265466703962) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892579) (lf 1153024869840420902) (lf 1892579) (lf 1892579)) (lf 3522863)) (node (node (lf 14966841499) (lf 810743596478529582) (lf 14966841499) (lf 14966841499)) (node (lf 125908377215173) (lf 1022420479572934678) (lf 125908377215173) (lf 125908377215173)) (lf 2056363) (lf 3391851))) (node (node (node (lf 204807) (lf 98965106933812) (lf 204807) (lf 204807)) (node (lf 90673421238057828838834188) (lf 963883575726948406) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396576851988690042896) (lf 124807723745348) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8389566517)) (node (node (lf 5435957263) (lf 1144052852877934716) (lf 5435957263) (lf 5435957263)) (node (lf 1098981675319574676) (lf 1135019264605634636) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14564368537) (lf 5903651739295679725588) (lf 14564368537) (lf 14564368537)) (lf 3260681)) (node (node (lf 14563877013) (lf 117655797940252) (lf 14563877013) (lf 14563877013)) (node (lf 138551150198964) (lf 1022398488668962828) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003074083391570215076) (lf 1153030368875036732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3547567)) (node (node (lf 1351717) (lf 918829987535618094) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 1022425977399590938) (lf 127007486173379) (lf 127007486173379)) (lf 15906676909) (lf 3391869))) (node (node (node (lf 1646725) (lf 138547391594550) (lf 1646725) (lf 1646725)) (node (lf 34637904994319) (lf 139646433181750) (lf 34637904994319) (lf 34637904994319)) (node (lf 5973385237) (lf 140752723837016) (lf 5973385237) (lf 5973385237)) (lf 8523800631)) (node (node (lf 1812127763) (lf 1144009971319816220) (lf 1812127763) (lf 1812127763)) (node (lf 450585) (lf 1026933971449757774) (lf 450585) (lf 450585)) (node (lf 8389238813) (lf 1153024868632461332) (lf 8389238813) (lf 8389238813)) (lf 3293461)) (node (node (lf 2214830107) (lf 1144052852273938460) (lf 2214830107) (lf 2214830107)) (node (lf 17114325167) (lf 1022401787338113038) (lf 17114325167) (lf 17114325167)) (node (lf 66527500738633) (lf 140750776565830) (lf 66527500738633) (lf 66527500738633)) (lf 3408215)) (node (node (lf 8412526040113757855876) (lf 1135002771931463726) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047094345) (lf 1044959918857977888) (lf 7047094345) (lf 7047094345)) (lf 16040911055) (lf 94566925828124)))) (node (node (node (node (lf 1335429) (lf 783720902088310828) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 8486430114392524308532) (lf 3288670245) (lf 3288670245)) (node (lf 5167996941) (lf 140752723427366) (lf 5167996941) (lf 5167996941)) (lf 974931)) (node (node (lf 11476885643) (lf 112159112495180) (lf 11476885643) (lf 11476885643)) (node (lf 11879702697) (lf 954865383637680186) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748119) (lf 7010510422517748121612) (lf 119311441748119) (lf 119311441748119)) (lf 1153060609606975676)) (node (node (lf 810731505810817156) (lf 1035930175722176540) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150619963546) (lf 9298194957620464107604) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248805025) (lf 8191201133424225517600) (lf 17248805025) (lf 17248805025)) (lf 3227941)) (node (node (lf 14966595739) (lf 954857687056285740) (lf 14966595739) (lf 14966595739)) (node (lf 14161633475) (lf 1022413882368851988) (lf 14161633475) (lf 14161633475)) (lf 614443) (lf 3514795))) (node (node (node (lf 1220741) (lf 954858787440328750) (lf 1220741) (lf 1220741)) (node (lf 11745468587) (lf 9372080995515052818484) (lf 11745468587) (lf 11745468587)) (node (lf 52232238784527) (lf 124807186874428) (lf 52232238784527) (lf 52232238784527)) (lf 2056371)) (node (node (lf 9961593089371192508422) (lf 1035953267681312868) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1482805) (lf 8412643151291691417676) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 7010609502809062080526) (lf 1777753) (lf 1777753)) (lf 17249067261)) (node (node (lf 204823) (lf 1035941170838618140) (lf 204823) (lf 204823)) (node (lf 4094009373) (lf 1135033558256894042) (lf 4094009373) (lf 4094009373)) (node (lf 64328477483045) (lf 1153025970023153712) (lf 64328477483045) (lf 64328477483045)) (lf 3277113)) (node (node (lf 999887088542466190) (lf 95663551856686) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8412670170696942895236) (lf 1022435872735952918) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8389501029) (lf 3359091))) (node (node (node (lf 598033) (lf 98964099989511) (lf 598033) (lf 598033)) (node (lf 97318390243469) (lf 116554273030198) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513254010118275088) (lf 140752723673156) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 16980549861)) (node (node (lf 3288604689) (lf 1026915279751708700) (lf 3288604689) (lf 3288604689)) (node (lf 4228309043) (lf 1135019264605880396) (lf 4228309043) (lf 4228309043)) (node (lf 6107521051) (lf 6936696429023057936404) (lf 6107521051) (lf 6107521051)) (lf 3195149)) (node (node (lf 32437539397643) (lf 126450683035676) (lf 32437539397643) (lf 32437539397643)) (node (lf 4228341815) (lf 1130491476795719692) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563847118798886) (lf 1153049060572987452) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260741)) (node (node (lf 88253503491431971867082756) (lf 9298086850338686091310) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 1044959918455324698) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1957999) (lf 3506557))) (node (node (node (lf 1384601) (lf 139646432886791) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169870) (lf 126451891093558) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704738771141) (lf 6493893502061884063756) (lf 134704738771141) (lf 134704738771141)) (lf 17114783975)) (node (node (lf 14161191059) (lf 1035926877187244060) (lf 14161191059) (lf 14161191059)) (node (lf 991273) (lf 1135020364117508174) (lf 991273) (lf 991273)) (node (lf 52232909938767) (lf 7969876226739257507860) (lf 52232909938767) (lf 52232909938767)) (lf 3227927)) (node (node (lf 1946378253) (lf 810742496966901804) (lf 1946378253) (lf 1946378253)) (node (lf 516145) (lf 1022413881966198798) (lf 516145) (lf 516145)) (lf 15638257893) (lf 3211609)) (node (node (lf 88859811084653856798556166) (lf 954862082686631988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 1022421580024102948) (lf 15638012103) (lf 15638012103)) (lf 16040714415) (lf 98959536390151))))) (node (node (node (node (node (lf 90119) (lf 112159112134684) (lf 90119) (lf 90119)) (node (lf 127005338427555) (lf 7527109350565335220276) (lf 127005338427555) (lf 127005338427555)) (node (lf 5302231115) (lf 1044959919126413348) (lf 5302231115) (lf 5302231115)) (lf 17248886961)) (node (node (lf 1006739467) (lf 102263507845178) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155279) (lf 1144052852273938486) (lf 105015240155279) (lf 105015240155279)) (node (lf 972894631594852500) (lf 6936642381429482881036) (lf 972894631594852500) (lf 972894631594852500)) (lf 1024123)) (node (node (lf 7748434236364146507923) (lf 112155286749212) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 8486466160781729382484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1576329145188302926) (lf 8191210135125922136086) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3195163)) (node (node (lf 33537319477261) (lf 1135001672419295276) (lf 33537319477261) (lf 33537319477261)) (node (lf 4094042145) (lf 124804099866638) (lf 4094042145) (lf 4094042145)) (lf 15638241449) (lf 3440987))) (node (node (node (lf 1335435) (lf 954857687928700972) (lf 1335435) (lf 1335435)) (node (lf 860201) (lf 9371900851529957670964) (lf 860201) (lf 860201)) (node (lf 112713566560397) (lf 124806381568048) (lf 112713566560397) (lf 112713566560397)) (lf 2023669)) (node (node (lf 42334217805837) (lf 116557158760532) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 1026922976333479994) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 8191210129628363997196) (lf 119311441649815) (lf 119311441649815)) (lf 14093884496544902529086)) (node (node (lf 10256632912558071889926) (lf 954875276826345500) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4094124077) (lf 1135024762163773526) (lf 4094124077) (lf 4094124077)) (node (lf 17181687968) (lf 1153018272636338212) (lf 17181687968) (lf 17181687968)) (lf 3309863)) (node (node (lf 14966595727) (lf 1135001672419590188) (lf 14966595727) (lf 14966595727)) (node (lf 97926681079912863791333380) (lf 124804502519828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1941675) (lf 3408231))) (node (node (node (lf 188423) (lf 1144009971924451374) (lf 188423) (lf 188423)) (node (lf 11745452171) (lf 954875276826345526) (lf 11745452171) (lf 11745452171)) (node (lf 131405532684431) (lf 140754334220348) (lf 131405532684431) (lf 131405532684431)) (lf 2007157)) (node (node (lf 13892706443) (lf 126451891093511) (lf 13892706443) (lf 13892706443)) (node (lf 33538661720085) (lf 9298113888429124780108) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691900403601495359512) (lf 1153025967741452302) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3416479)) (node (node (lf 270361) (lf 116554273030172) (lf 270361) (lf 270361)) (node (lf 68723570810909) (lf 1144039658134372452) (lf 68723570810909) (lf 68723570810909)) (node (lf 107598678076771388835266596) (lf 1153043562209460272) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473723)) (node (node (lf 1297054836503805968) (lf 7527109347266800336942) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 56630687948871) (lf 1130491477735243802) (lf 56630687948871) (lf 56630687948871)) (lf 7315497005) (lf 3375481))) (node (node (node (lf 1187975) (lf 116557158711350) (lf 1187975) (lf 1187975)) (node (lf 8707655931444491223180) (lf 117653784674358) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916739) (lf 140752723689542) (lf 14295916739) (lf 14295916739)) (lf 16443416757)) (node (node (lf 11879456911) (lf 95661135872028) (lf 11879456911) (lf 11879456911)) (node (lf 34638307680279) (lf 9298113889528636407886) (lf 34638307680279) (lf 34638307680279)) (node (lf 6107602973) (lf 6494001592850987663380) (lf 6107602973) (lf 6107602973)) (lf 3244303)) (node (node (lf 10404369013426366930954) (lf 1135032458745249820) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8523341871) (lf 124803965648908) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394310) (lf 8191327250706466537534) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342663)) (node (node (lf 125906229436579) (lf 963865983809404974) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416071) (lf 1022420480244023328) (lf 5436416071) (lf 5436416071)) (lf 8523735087) (lf 3441023)))) (node (node (node (node (lf 286731) (lf 8926216220) (lf 286731) (lf 286731)) (node (lf 1035923583082487942) (lf 9371783757939645825076) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13758980291) (lf 1022421580158320678) (lf 13758980291) (lf 13758980291)) (lf 140753462198448)) (node (node (lf 9597722763) (lf 963882479369502796) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 918836586618650682) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 6936669403027247153164) (lf 1761367) (lf 1761367)) (lf 2072827)) (node (node (lf 83417800140907063963435012) (lf 6040240156) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105016045559963) (lf 1026937269984641108) (lf 105016045559963) (lf 105016045559963)) (node (lf 2089183) (lf 1153018271965249562) (lf 2089183) (lf 2089183)) (lf 3178785)) (node (node (lf 1946329101) (lf 9297996777246626889772) (lf 1946329101) (lf 1946329101)) (node (lf 4765294659) (lf 140752723230734) (lf 4765294659) (lf 4765294659)) (lf 1007725) (lf 3195229))) (node (node (node (lf 1597603) (lf 1135001673023848492) (lf 1597603) (lf 1597603)) (node (lf 11879653541) (lf 98964100300852) (lf 11879653541) (lf 11879653541)) (node (lf 1062962225558880396) (lf 140749300326448) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2007219)) (node (node (lf 112711552868493) (lf 117656670388310) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959840803) (lf 1144016568389943354) (lf 3959840803) (lf 3959840803)) (node (lf 135804116066455) (lf 7010429358823966933006) (lf 135804116066455) (lf 135804116066455)) (lf 141304358953151)) (node (node (lf 118207768879251) (lf 1035940071326973980) (lf 118207768879251) (lf 118207768879251)) (node (lf 68723570860085) (lf 1135024762164019286) (lf 68723570860085) (lf 68723570860085)) (node (lf 843875) (lf 1153043561404153892) (lf 843875) (lf 843875)) (lf 3408175)) (node (node (lf 14966546583) (lf 1135001672419835948) (lf 14966546583) (lf 14966546583)) (node (lf 125907840311491) (lf 1022401787874983958) (lf 125907840311491) (lf 125907840311491)) (lf 1859787) (lf 3260777))) (node (node (node (lf 1237127) (lf 954862085975212084) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 1135019264605519926) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978770998018190) (lf 1044959920871243838) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8121131061)) (node (node (lf 1140973581) (lf 138547525812344) (lf 1140973581) (lf 1140973581)) (node (lf 134702322458773) (lf 1026932871938129996) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384969) (lf 1153040261392826382) (lf 14564384969) (lf 14564384969)) (lf 3178761)) (node (node (lf 10805780631) (lf 1135023662652096540) (lf 10805780631) (lf 10805780631)) (node (lf 139100906021037) (lf 1144052852273938552) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074085041039229124) (lf 8191210156016643063868) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375425)) (node (node (lf 11208532131) (lf 837765196256067630) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 1022420479841370138) (lf 127007486189767) (lf 127007486189767)) (lf 1941677) (lf 3187075))) (node (node (node (lf 1187973) (lf 8926462006) (lf 1187973) (lf 1187973)) (node (lf 26941189349391) (lf 126450683035702) (lf 26941189349391) (lf 26941189349391)) (node (lf 963886882651390098) (lf 17181728848) (lf 963886882651390098) (lf 963886882651390098)) (lf 8121147447)) (node (node (lf 1204243) (lf 1026916379263352860) (lf 1204243) (lf 1204243)) (node (lf 3691421737) (lf 8486466157483194499150) (lf 3691421737) (lf 3691421737)) (node (lf 8389304397) (lf 1153018271562596372) (lf 8389304397) (lf 8389304397)) (lf 3195157)) (node (node (lf 18143888236565) (lf 1144040757645852700) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216672815) (lf 140752723214348) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731273498697) (lf 1044942872669454404) (lf 57731273498697) (lf 57731273498697)) (lf 3260753)) (node (node (lf 8412490009117514285188) (lf 1135002771931217966) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286981) (lf 124805307826208) (lf 5973286981) (lf 5973286981)) (lf 1958095) (lf 125353386082309)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8926461980) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 918833288083767348) (lf 3288670247) (lf 3288670247)) (node (lf 927853687049044106) (lf 1022435873809694758) (lf 927853687049044106) (lf 927853687049044106)) (lf 958547)) (node (node (lf 10403045515) (lf 1026932874152804428) (lf 10403045515) (lf 10403045515)) (node (lf 3288702993) (lf 9298086856935755857978) (lf 3288702993) (lf 3288702993)) (node (lf 52232641372183) (lf 1153009474932572172) (lf 52232641372183) (lf 52232641372183)) (lf 14020088513050675347516)) (node (node (lf 117108257235091) (lf 138546787041308) (lf 117108257235091) (lf 117108257235091)) (node (lf 102816351084699) (lf 1144030862041104468) (lf 102816351084699) (lf 102816351084699)) (node (lf 17114587343) (lf 1153025968546758682) (lf 17114587343) (lf 17114587343)) (lf 3326241)) (node (node (lf 10805797015) (lf 9298086849239174463532) (lf 10805797015) (lf 10805797015)) (node (lf 13624713411) (lf 1022405086275698708) (lf 13624713411) (lf 13624713411)) (lf 909387) (lf 3277151))) (node (node (node (lf 303109) (lf 837765197128482862) (lf 303109) (lf 303109)) (node (lf 3154485291) (lf 9371981916323250487348) (lf 3154485291) (lf 3154485291)) (node (lf 1695823) (lf 1022421581634715708) (lf 1695823) (lf 1695823)) (lf 2023603)) (node (node (lf 918828891648401540) (lf 125351037190151) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12148170899) (lf 9372080998813587701818) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 1153011674090078222) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445881521099733975230)) (node (node (lf 1253401) (lf 963883575726948380) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 125352379449434) (lf 4094074925) (lf 4094074925)) (node (lf 1859779) (lf 8191201142220318539824) (lf 1859779) (lf 1859779)) (lf 3309873)) (node (node (lf 12819030159) (lf 9371756733043346669614) (lf 12819030159) (lf 12819030159)) (node (lf 125908377247941) (lf 1022424877619511318) (lf 125908377247941) (lf 125908377247941)) (lf 1663147) (lf 3457387))) (node (node (node (lf 335879) (lf 1026919680013271092) (lf 335879) (lf 335879)) (node (lf 97318390292621) (lf 113255738097718) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 1022435875822960708) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 7852564565)) (node (node (lf 2214731789) (lf 810742494416699420) (lf 2214731789) (lf 2214731789)) (node (lf 1098977826827436180) (lf 1144026463994593356) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 977398781112287384) (lf 6936669407425293664276) (lf 977398781112287384) (lf 977398781112287384)) (lf 3293449)) (node (node (lf 14563942553) (lf 1135024762163740700) (lf 14563942553) (lf 14563942553)) (node (lf 138551150198956) (lf 1022399588180606988) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892455) (lf 140750105477180) (lf 1892455) (lf 1892455)) (lf 3391811)) (node (node (lf 55528357404707) (lf 9298077843139431333934) (lf 55528357404707) (lf 55528357404707)) (node (lf 127008023044291) (lf 124804905173018) (lf 127008023044291) (lf 127008023044291)) (lf 16980484301) (lf 3416479))) (node (node (node (lf 1253521) (lf 138547525812278) (lf 1253521) (lf 1253521)) (node (lf 61026184060943) (lf 125352379449398) (lf 61026184060943) (lf 61026184060943)) (node (lf 48933972254741) (lf 1044959923018727518) (lf 48933972254741) (lf 48933972254741)) (lf 7986798679)) (node (node (lf 10134659219) (lf 98959670804508) (lf 10134659219) (lf 10134659219)) (node (lf 991287) (lf 113257751461966) (lf 991287) (lf 991287)) (node (lf 1567302153985949724) (lf 7231979442191768993812) (lf 1567302153985949724) (lf 1567302153985949724)) (lf 3326229)) (node (node (lf 15944730714125) (lf 783720899202629676) (lf 15944730714125) (lf 15944730714125)) (node (lf 139650796044462) (lf 1022405085873045518) (lf 139650796044462) (lf 139650796044462)) (node (lf 66527500738601) (lf 1153043563685855302) (lf 66527500738601) (lf 66527500738601)) (lf 3424599)) (node (node (lf 1368103) (lf 1144009971320422446) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 140752723378208) (lf 7047159881) (lf 7047159881)) (lf 16040911023) (lf 95666437472284)))) (node (node (node (node (lf 1597573) (lf 810742499852582956) (lf 1597573) (lf 1597573)) (node (lf 335909) (lf 7896161325630509187124) (lf 335909) (lf 335909)) (node (lf 5436448837) (lf 1022420481317765168) (lf 5436448837) (lf 5436448837)) (lf 974899)) (node (node (lf 13624369291) (lf 112159246712908) (lf 13624369291) (lf 13624369291)) (node (lf 11879702673) (lf 9371900854828492554298) (lf 11879702673) (lf 11879702673)) (node (lf 122610110881991) (lf 7010555458514021908492) (lf 122610110881991) (lf 122610110881991)) (lf 1153060609606910140)) (node (node (lf 954846693886673028) (lf 102262634922012) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224218816401005428890) (lf 1135023662652391508) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17248755873) (lf 1153024869437767712) (lf 17248755873) (lf 17248755873)) (lf 3260709)) (node (node (lf 10805764239) (lf 963864884297777196) (lf 10805764239) (lf 10805764239)) (node (lf 8338874188302428700867) (lf 1022420479438716948) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 109412288176133264657432618) (lf 3391845))) (node (node (node (lf 1351813) (lf 95666437832750) (lf 1351813) (lf 1351813)) (node (lf 11611234467) (lf 102260621656118) (lf 11611234467) (lf 11611234467)) (node (lf 52232104501263) (lf 1022435875286089788) (lf 52232104501263) (lf 52232104501263)) (lf 1859795)) (node (node (lf 81605370723237347941498886) (lf 125353252028516) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4094074917) (lf 8486430127586663841868) (lf 4094074917) (lf 4094074917)) (node (lf 66526426882133) (lf 1153024868229808142) (lf 66526426882133) (lf 66526426882133)) (lf 17249067261)) (node (node (lf 5972893719) (lf 113257751363612) (lf 5972893719) (lf 5972893719)) (node (lf 8389107757) (lf 138546787582042) (lf 8389107757) (lf 8389107757)) (node (lf 57731139018789) (lf 1153029268558086192) (lf 57731139018789) (lf 57731139018789)) (lf 3309881)) (node (node (lf 999903581619568790) (lf 1035923578652377134) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 8412670172895966150788) (lf 1022439171270885398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315693645) (lf 3391859))) (node (node (node (lf 598041) (lf 1135006071070359604) (lf 598041) (lf 598041)) (node (lf 103915728511117) (lf 1026937269984591926) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839167571) (lf 124807857963078) (lf 5839167571) (lf 5839167571)) (lf 16980549845)) (node (node (lf 5436088337) (lf 94566053412892) (lf 5436088337) (lf 5436088337)) (node (lf 4228309031) (lf 1144026463994839116) (lf 4228309031) (lf 4228309031)) (node (lf 52232909840411) (lf 7010483405318030360596) (lf 52232909840411) (lf 52232909840411)) (lf 3260685)) (node (node (lf 50031738724379) (lf 8053800988) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 1022407284762116108) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563297027211302) (lf 7969876249829001691198) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342661)) (node (node (lf 88255274414891845003001860) (lf 7896161322331974303790) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 140752723329050) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8523735143) (lf 3539325))) (node (node (node (lf 1646745) (lf 139647037456438) (lf 1646745) (lf 1646745)) (node (lf 97318524510375) (lf 1135033558256894006) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311307415701) (lf 7010402336126691033100) (lf 119311307415701) (lf 119311307415701)) (lf 17114783959)) (node (node (lf 10403111059) (lf 98964099989532) (lf 10403111059) (lf 10403111059)) (node (lf 11511308763640348606488) (lf 1144027563506466894) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 69825364451415) (lf 1153043560330412052) (lf 69825364451415) (lf 69825364451415)) (lf 3277079)) (node (node (lf 4093878299) (lf 9297969755648862617644) (lf 4093878299) (lf 4093878299)) (node (lf 516129) (lf 1022420479036063758) (lf 516129) (lf 516129)) (lf 128108608659625) (lf 3227993)) (node (node (lf 88859811120685952419553286) (lf 98962086740020) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270277) (lf 1022424878559035428) (lf 14564270277) (lf 14564270277)) (lf 16040927409) (lf 98965106622492))))) (node (node (node (node (node (lf 155655) (lf 113254932381701) (lf 155655) (lf 155655)) (node (lf 783718705347707014) (lf 7822257255745224917044) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6107537483) (lf 140752723410980) (lf 6107537483) (lf 6107537483)) (lf 140753462198504)) (node (node (lf 1812045835) (lf 102262634921991) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715651750) (lf 7822338323837052616762) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098997070630109332) (lf 1153002877862707212) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1040507)) (node (node (lf 1220629) (lf 113254932594716) (lf 1220629) (lf 1220629)) (node (lf 94905178115550791936065562) (lf 963886876543598676) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967038159) (lf 6493974574551758274586) (lf 14967038159) (lf 14967038159)) (lf 3244315)) (node (node (lf 2214830093) (lf 1144008871808253996) (lf 2214830093) (lf 2214830093)) (node (lf 401441) (lf 1022435872199081998) (lf 401441) (lf 401441)) (lf 1049465172316979368) (lf 3490139))) (node (node (node (lf 1597579) (lf 94567060422700) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 963869282344288308) (lf 11342766245) (lf 11342766245)) (node (lf 130305886822541) (lf 1022435874480783408) (lf 130305886822541) (lf 130305886822541)) (lf 2056437)) (node (node (lf 80999653353768227677749252) (lf 1026937269984591879) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 1035930175722438714) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 1153043559793541132) (lf 135804250415255) (lf 135804250415255)) (lf 14093884496544902398014)) (node (node (lf 10256777027746147745798) (lf 963882476215304220) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4094124061) (lf 1144031961552732246) (lf 4094124061) (lf 4094124061)) (node (lf 140752388292768) (lf 7010609514903689986084) (lf 140752388292768) (lf 140752388292768)) (lf 3375405)) (node (node (lf 14966841505) (lf 9298185928430976794668) (lf 14966841505) (lf 14966841505)) (node (lf 97926681115941660810297348) (lf 1022435872601735188) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1958115) (lf 3424615))) (node (node (node (lf 319495) (lf 98964972421172) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 963882476215304246) (lf 12550758563) (lf 12550758563)) (node (lf 1071978770998051014) (lf 1022424880303865918) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8389599349)) (node (node (lf 13892968591) (lf 1144040758115811430) (lf 13892968591) (lf 13892968591)) (node (lf 103915996995733) (lf 9371900864724097204300) (lf 103915996995733) (lf 103915996995733)) (node (lf 12691900403601361141784) (lf 1153029266276384782) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3514795)) (node (node (lf 5972959257) (lf 1026937269984591900) (lf 5972959257) (lf 5972959257)) (node (lf 68723570745373) (lf 9372081021903331885156) (lf 68723570745373) (lf 68723570745373)) (node (lf 134705812644037) (lf 1153049059767681072) (lf 134705812644037) (lf 134705812644037)) (lf 3506491)) (node (node (lf 1319065) (lf 7600896323561772761134) (lf 1319065) (lf 1319065)) (node (lf 98530627489893313900199942) (lf 1022407285701640218) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1941733) (lf 3408249))) (node (node (node (lf 1253511) (lf 8926216246) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486540) (lf 117655797940278) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 124809065988176) (lf 14295916691) (lf 14295916691)) (lf 8523817079)) (node (node (lf 10805715085) (lf 927837185984806940) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 9371900865823608832078) (lf 34638307581975) (lf 34638307581975)) (node (lf 8389353549) (lf 7010510426915794632724) (lf 8389353549) (lf 8389353549)) (lf 3260687)) (node (node (lf 12550627475) (lf 1144039658134208540) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148527) (lf 1022435872064864268) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076870067985174806694) (lf 1153043563148984382) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178833)) (node (node (lf 125905692598437) (lf 9298122879135705120814) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973286983) (lf 1022421579755667488) (lf 5973286983) (lf 5973286983)) (lf 7449731119) (lf 3473791)))) (node (node (node (node (lf 548875) (lf 125353251864604) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 7822338320538517733428) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980235) (lf 1022424878693253158) (lf 13758980235) (lf 13758980235)) (lf 140753462165680)) (node (node (lf 10403029131) (lf 112156226453509) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 9298077849736501100602) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 1153006176397639692) (lf 52232775721031) (lf 52232775721031)) (lf 2089211)) (node (node (lf 83418980732527781374738436) (lf 125351036895260) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916399648939) (lf 1035944469373599828) (lf 103916399648939) (lf 103916399648939)) (node (lf 140202699579599) (lf 7010609509406131847194) (lf 140202699579599) (lf 140202699579599)) (lf 3211553)) (node (node (lf 4093878293) (lf 918828888023990316) (lf 4093878293) (lf 4093878293)) (node (lf 5033730115) (lf 140754333843470) (lf 5033730115) (lf 5033730115)) (lf 893003) (lf 3244381))) (node (node (node (lf 7158066364012550996100) (lf 1144008872278605868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 1135006070466101300) (lf 15637749925) (lf 15637749925)) (node (lf 129756131049612) (lf 140752723509296) (lf 129756131049612) (lf 129756131049612)) (lf 2056439)) (node (node (lf 774698310208405636) (lf 1026938369496236039) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959840787) (lf 9298194943326812946490) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061571270) (lf 1153002877996924942) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141304358887615)) (node (node (lf 14429659287) (lf 112158239719452) (lf 14429659287) (lf 14429659287)) (node (lf 33539064438813) (lf 1144031961552978006) (lf 33539064438813) (lf 33539064438813)) (node (lf 811075) (lf 1153018272770555942) (lf 811075) (lf 811075)) (lf 3440943)) (node (node (lf 12819062927) (lf 1144008871808794668) (lf 12819062927) (lf 12819062927)) (node (lf 117111747322053) (lf 1022405086409916438) (lf 117111747322053) (lf 117111747322053)) (lf 1859755) (lf 3309929))) (node (node (node (lf 1368199) (lf 954862082686615559) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 1144026463994478646) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092016033906830) (lf 140752723623998) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8389566565)) (node (node (lf 2214731791) (lf 139646903238776) (lf 2214731791) (lf 2214731791)) (node (lf 846776247694688404) (lf 1035940071327088716) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14564384921) (lf 1153043559927758862) (lf 14564384921) (lf 14564384921)) (lf 3211529)) (node (node (lf 14563877015) (lf 1144030862041055260) (lf 14563877015) (lf 14563877015)) (node (lf 139100905971885) (lf 124805710831654) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003074085041039229092) (lf 1153025970828460092) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408193)) (node (node (lf 12013854883) (lf 9297996778346138517550) (lf 12013854883) (lf 12013854883)) (node (lf 127008023060679) (lf 1022421579353014298) (lf 127008023060679) (lf 127008023060679)) (lf 16980484325) (lf 3219847))) (node (node (node (lf 1253509) (lf 8053506055) (lf 1253509) (lf 1253509)) (node (lf 34637904994343) (lf 8053801014) (lf 34637904994343) (lf 34637904994343)) (node (lf 1744981) (lf 1022439175700070488) (lf 1744981) (lf 1744981)) (lf 8523800679)) (node (node (lf 1543675923) (lf 95665565057052) (lf 1543675923) (lf 1543675923)) (node (lf 8120623157) (lf 963883578008715342) (lf 8120623157) (lf 8120623157)) (node (lf 5704884253) (lf 7010609506107596963860) (lf 5704884253) (lf 5704884253)) (lf 3227925)) (node (node (lf 18143888236557) (lf 138546787581980) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325103) (lf 1022398488803180558) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498665) (lf 1153043563551637572) (lf 57731273498665) (lf 57731273498665)) (lf 3342673)) (node (node (lf 8412526037914533249156) (lf 1144009971320176686) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 1022435873407041568) (lf 7047028805) (lf 7047028805)) (lf 1958063) (lf 126452897726469)))) (node (node (node (node (lf 1138821) (lf 9060679708) (lf 1138821) (lf 1138821)) (node (lf 335911) (lf 7822347327737772490804) (lf 335911) (lf 335911)) (node (lf 1679437) (lf 1022439172344627238) (lf 1679437) (lf 1679437)) (lf 958515)) (node (node (lf 11476787339) (lf 1026932874287022156) (lf 11476787339) (lf 11476787339)) (node (lf 11215841098488869093392) (lf 954865381624414266) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151174) (lf 6936714439023520940044) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1153060609606975724)) (node (node (lf 117110136283283) (lf 139646432886812) (lf 117110136283283) (lf 117110136283283)) (node (lf 9224227824150620029098) (lf 1026937271326900308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248805081) (lf 8191147090228696973344) (lf 17248805081) (lf 17248805081)) (lf 3178789)) (node (node (lf 10805797007) (lf 954857685043019820) (lf 10805797007) (lf 10805797007)) (node (lf 13624729795) (lf 1022407285298987028) (lf 13624729795) (lf 13624729795)) (lf 909355) (lf 3318163))) (node (node (node (lf 565253) (lf 918829990421299246) (lf 565253) (lf 565253)) (node (lf 3959791659) (lf 1135006070466347060) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784583) (lf 1022424880169648188) (lf 52232238784583) (lf 52232238784583)) (lf 2056419)) (node (node (lf 1171471) (lf 8926462042) (lf 1171471) (lf 1171471)) (node (lf 12550824099) (lf 7896134317226884448332) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061472918) (lf 1153012773601722382) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445881521099197104318)) (node (node (lf 1677910037) (lf 113255738097692) (lf 1677910037) (lf 1677910037)) (node (lf 4094074909) (lf 1135032458745249882) (lf 4094074909) (lf 4094074909)) (node (lf 1859747) (lf 1153024870511509552) (lf 1859747) (lf 1859747)) (lf 3424567)) (node (node (lf 14966513807) (lf 837765192095285294) (lf 14966513807) (lf 14966513807)) (node (lf 7822338331541218279556) (lf 1022425977131155478) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9224444023323630321834) (lf 3285391))) (node (node (node (lf 598023) (lf 1026919677798285319) (lf 598023) (lf 598023)) (node (lf 103915460059277) (lf 1135020364117164086) (lf 103915460059277) (lf 103915460059277)) (node (lf 1513254010252525584) (lf 1022439174357893188) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 7852564533)) (node (node (lf 3288473613) (lf 94561624227868) (lf 3288473613) (lf 3288473613)) (node (lf 9002857884217955877012) (lf 8486529206778466173004) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376087579) (lf 7010456383720266088468) (lf 6376087579) (lf 6376087579)) (lf 3326217)) (node (node (lf 1269787) (lf 1144031961552699420) (lf 1269787) (lf 1269787)) (node (lf 138551150149804) (lf 1130488178260787212) (lf 138551150149804) (lf 138551150149804)) (node (lf 57731273252903) (lf 1153040264479834172) (lf 57731273252903) (lf 57731273252903)) (lf 3195205)) (node (node (lf 55528357437477) (lf 7822347324439237607470) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023109831) (lf 1022435873004388378) (lf 127008023109831) (lf 127008023109831)) (lf 16980484269) (lf 3441021))) (node (node (node (lf 1384593) (lf 139646432886789) (lf 1384593) (lf 1384593)) (node (lf 34637770711055) (lf 1135032458745249846) (lf 34637770711055) (lf 34637770711055)) (node (lf 5704818709) (lf 140753059471464) (lf 5704818709) (lf 5704818709)) (lf 7986798647)) (node (node (lf 10403094675) (lf 837768490630152220) (lf 10403094675) (lf 10403094675)) (node (lf 8120623145) (lf 1135020364117262414) (lf 8120623145) (lf 8120623145)) (node (lf 1567320846086275100) (lf 7969849205141493235732) (lf 1567320846086275100) (lf 1567320846086275100)) (lf 3162391)) (node (node (lf 33537051025429) (lf 9297942734051098345516) (lf 33537051025429) (lf 33537051025429)) (node (lf 516157) (lf 1022407284896333838) (lf 516157) (lf 516157)) (node (lf 108807751456828358694338600) (lf 140752387293264) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473751)) (node (node (lf 56628540203047) (lf 9372080992216517935150) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 1022408385884373028) (lf 13490512069) (lf 13490512069)) (lf 17114718415) (lf 95666571690012)))) (node (node (node (node (lf 1138823) (lf 94566925910060) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 954862083089530932) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 1022421580829409328) (lf 44535388872717) (lf 44535388872717)) (lf 811059)) (node (node (lf 7453250302387237781643) (lf 1135019265209892940) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879686313) (lf 963872580879171642) (lf 11879686313) (lf 11879686313)) (node (lf 135804653084887) (lf 7231916387398939181068) (lf 135804653084887) (lf 135804653084887)) (lf 1139548161054703804)) (node (node (lf 954862087049461892) (lf 1135009369000722460) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227823600260169882) (lf 1144030862041350228) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17181688024) (lf 8191210140623480274976) (lf 17181688024) (lf 17181688024)) (lf 3309861)) (node (node (lf 12819112087) (lf 1026915279752085548) (lf 12819112087) (lf 12819112087)) (node (lf 1613893) (lf 1022421578950361108) (lf 1613893) (lf 1613893)) (lf 1958125) (lf 3424613))) (node (node (node (lf 1613957) (lf 1026916381478387758) (lf 1613957) (lf 1613957)) (node (lf 12550774955) (lf 102262634922038) (lf 12550774955) (lf 12550774955)) (node (lf 122609439695047) (lf 1022439173821022268) (lf 122609439695047) (lf 122609439695047)) (lf 1859763)) (node (node (lf 9961593105863934074886) (lf 125352379449351) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 4094074901) (lf 927853681478058060) (lf 4094074901) (lf 4094074901)) (node (lf 66526426882121) (lf 7305766415188206534670) (lf 66526426882121) (lf 66526426882121)) (lf 2105599)) (node (node (lf 2214797333) (lf 1135020364117164060) (lf 2214797333) (lf 2214797333)) (node (lf 8389107741) (lf 139646433427546) (lf 8389107741) (lf 8389107741)) (node (lf 64328745918533) (lf 1153030368069730352) (lf 64328745918533) (lf 64328745918533)) (lf 3359035)) (node (node (lf 999903581619536014) (lf 95665565122606) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1630279) (lf 1044959918186889238) (lf 1630279) (lf 1630279)) (lf 7315693613) (lf 3424627))) (node (node (node (lf 598057) (lf 1144013270325116980) (lf 598057) (lf 598057)) (node (lf 130304007577741) (lf 116556286296118) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 1022435875957178438) (lf 6107603027) (lf 6107603027)) (lf 16980549813)) (node (node (lf 5436219409) (lf 1135001672419213340) (lf 5436219409) (lf 5436219409)) (node (lf 4228309015) (lf 7896161339924160348238) (lf 4228309015) (lf 4228309015)) (node (lf 104576584825607806998102042) (lf 8191075026037589147668) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326221)) (node (node (lf 10404224881745549475850) (lf 138546787336220) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 8523341883) (lf 1022420478901846028) (lf 8523341883) (lf 8523341883)) (node (lf 135805324288199) (lf 891817185193279550) (lf 135805324288199) (lf 135805324288199)) (lf 3162439)) (node (node (lf 99517145063587) (lf 954858784554647598) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466157489772093574) (lf 1022407286104293408) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 7449927759) (lf 3359103))) (node (node (node (lf 1646761) (lf 918836587491065914) (lf 1646761) (lf 1646761)) (node (lf 97318524510351) (lf 1144040757645852726) (lf 97318524510351) (lf 97318524510351)) (node (lf 134704738771093) (lf 5682263784414951669772) (lf 134704738771093) (lf 134704738771093)) (lf 16577781975)) (node (node (lf 12013723795) (lf 1135006070465789980) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 9372081009808703979598) (lf 1531963) (lf 1531963)) (node (lf 69825364451407) (lf 1153018271696814102) (lf 69825364451407) (lf 69825364451407)) (lf 3293463)) (node (node (lf 18143888187405) (lf 9371756731943835041836) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228259873) (lf 1022421578547707918) (lf 4228259873) (lf 4228259873)) (lf 15638257865) (lf 3277145)) (node (node (lf 96218610196643) (lf 98964100005940) (lf 96218610196643) (lf 96218610196643)) (node (lf 15638012101) (lf 1022425978070679588) (lf 15638012101) (lf 15638012101)) (lf 17248936113) (lf 3624108039))))) (node (node (node (node (node (lf 548871) (lf 113258757996572) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 7896044232040197341236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107553867) (lf 1022413883576811558) (lf 6107553867) (lf 6107553867)) (lf 1153052362330144944)) (node (node (lf 1812062219) (lf 1135009369605242938) (lf 1812062219) (lf 1812062219)) (node (lf 8781442908838841073806) (lf 7896125300132025040954) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098995421161226388) (lf 5903651734897633214476) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1007707)) (node (node (lf 29139004497941) (lf 116553870131228) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178124557991190806554) (lf 9298122900026426048596) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827031) (lf 6936696432321592819738) (lf 1827031) (lf 1827031)) (lf 3277083)) (node (node (lf 4093911069) (lf 7822257251347178405932) (lf 4093911069) (lf 4093911069)) (node (lf 1441185969645944864) (lf 1022439170734014478) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 909421) (lf 3539291))) (node (node (node (lf 1335443) (lf 1026915281966759980) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 1026919677798596660) (lf 11879653543) (lf 11879653543)) (node (lf 129756131049668) (lf 1022439173015715888) (lf 129756131049668) (lf 129756131049668)) (lf 2007267)) (node (node (lf 81000833945388945089052676) (lf 116557159006292) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 102262635184186) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 6124985643284297842702) (lf 118211661586583) (lf 118211661586583)) (lf 14093884496544365527102)) (node (node (lf 84023517546404981246148614) (lf 112156226453532) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389107771) (lf 9298185951520720978006) (lf 8389107771) (lf 8389107771)) (node (lf 17181638816) (lf 8191201135623248773156) (lf 17181638816) (lf 17181638816)) (lf 3391789)) (node (node (lf 10403111055) (lf 9371972904725949218860) (lf 10403111055) (lf 10403111055)) (node (lf 97926681115943860034904068) (lf 1022439171136667668) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1958091) (lf 3457383))) (node (node (node (lf 581639) (lf 837768495663366196) (lf 581639) (lf 581639)) (node (lf 12550758539) (lf 112156226453558) (lf 12550758539) (lf 12550758539)) (node (lf 1071970524325265550) (lf 1022439173955239998) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8121131109)) (node (node (lf 7600842263877932630150) (lf 1144040758250029158) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915996881045) (lf 963882476483821644) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384981) (lf 1153030365788028942) (lf 14564384981) (lf 14564384981)) (lf 3547567)) (node (node (lf 729113) (lf 1035944469373550620) (lf 729113) (lf 729113)) (node (lf 103916399665325) (lf 1144040757646000230) (lf 103916399665325) (lf 103916399665325)) (node (lf 128108474179749) (lf 855787288662622268) (lf 128108474179749) (lf 128108474179749)) (lf 3522875)) (node (node (lf 1319057) (lf 7822257252446690033710) (lf 1319057) (lf 1319057)) (node (lf 98531217785703672605851654) (lf 1022408385213284378) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2072813) (lf 3424633))) (node (node (node (lf 1384583) (lf 9060433974) (lf 1384583) (lf 1384583)) (node (lf 8707709974640019669132) (lf 1135024762163740726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134467) (lf 124809468690512) (lf 14430134467) (lf 14430134467)) (lf 8121147495)) (node (node (lf 11879456909) (lf 963865983540641820) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730988573316399126) (lf 963883575995449422) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6107537437) (lf 7010555462912068419604) (lf 6107537437) (lf 6107537437)) (lf 3326223)) (node (node (lf 12550627467) (lf 126451891093532) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705591) (lf 1022439170599796748) (lf 69823216705591) (lf 69823216705591)) (node (lf 1908841) (lf 891820483728162884) (lf 1908841) (lf 1908841)) (lf 3211601)) (node (node (lf 125906229502117) (lf 1026916379263713326) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 1022424878290599968) (lf 7047028807) (lf 7047028807)) (lf 1958119) (lf 3506559)))) (node (node (node (node (lf 286739) (lf 125353386082332) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 7896125296833490157620) (lf 1384489) (lf 1384489)) (node (lf 13893198019) (lf 1022425978204897318) (lf 13893198019) (lf 13893198019)) (lf 140753327947952)) (node (node (lf 11476770955) (lf 112159112249420) (lf 11476770955) (lf 11476770955)) (node (lf 3288719405) (lf 9371864826031473524794) (lf 3288719405) (lf 3288719405)) (node (lf 52232775720983) (lf 6493974566855176880140) (lf 52232775720983) (lf 52232775720983)) (lf 2056379)) (node (node (lf 83418980840614172431630340) (lf 126450682740764) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916399583387) (lf 116556286345300) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967038159) (lf 1153024869035114522) (lf 14967038159) (lf 14967038159)) (lf 3244321)) (node (node (lf 4093878285) (lf 8412634126500250615852) (lf 4093878285) (lf 4093878285)) (node (lf 97322144410151951708749891) (lf 1022399588717477908) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 892971) (lf 3342685))) (node (node (node (lf 106501) (lf 810743599364210734) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 1144013269855060020) (lf 15637815465) (lf 15637815465)) (node (lf 1062962225558880396) (lf 140749300523056) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2023651)) (node (node (lf 918813498284261508) (lf 1135024762163740677) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550840499) (lf 1135009369001230394) (lf 12550840499) (lf 12550840499)) (node (lf 8191327264458147414166) (lf 1153003977508569102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445881521099734106334)) (node (node (lf 14429642899) (lf 1135019264605519900) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860077) (lf 9372081014206750490710) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876195) (lf 8191201136722760400934) (lf 1876195) (lf 1876195)) (lf 3457327)) (node (node (lf 14966546575) (lf 7822230230848925761582) (lf 14966546575) (lf 14966546575)) (node (lf 125907840344261) (lf 1022413882503069718) (lf 125907840344261) (lf 125907840344261)) (lf 2056395) (lf 3359083))) (node (node (node (lf 1630343) (lf 98964972716084) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 954876376337989686) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1513254010252525640) (lf 1022425980218163268) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 8389566549)) (node (node (lf 3288473615) (lf 139646433427463) (lf 3288473615) (lf 3288473615)) (node (lf 1098981675319574692) (lf 112158239834188) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14564368585) (lf 1153049057485979662) (lf 14564368585) (lf 14564368585)) (lf 3227913)) (node (node (lf 10805780629) (lf 117653784674332) (lf 10805780629) (lf 10805780629)) (node (lf 103916332548268) (lf 1022395190134030348) (lf 103916332548268) (lf 103916332548268)) (node (lf 9003056068993060733092) (lf 1153029269363392572) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522881)) (node (node (lf 8338730055520019054755) (lf 9371783754641110941742) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393151171) (lf 1022424877887946778) (lf 118211393151171) (lf 118211393151171)) (lf 15906676941) (lf 3375485))) (node (node (node (lf 1384581) (lf 9060679734) (lf 1384581) (lf 1384581)) (node (lf 26941189316623) (lf 138546787336246) (lf 26941189316623) (lf 26941189316623)) (node (lf 5973385285) (lf 1044959922616074328) (lf 5973385285) (lf 5973385285)) (lf 8523800663)) (node (node (lf 1812111379) (lf 1135002771930857500) (lf 1812111379) (lf 1812111379)) (node (lf 450601) (lf 9298122896727891165262) (lf 450601) (lf 450601)) (node (lf 8389304349) (lf 8191201126827155750932) (lf 8389304349) (lf 8389304349)) (lf 3277077)) (node (node (lf 33537319477275) (lf 139646433427484) (lf 33537319477275) (lf 33537319477275)) (node (lf 17114325179) (lf 1022399588314824718) (lf 17114325179) (lf 17114325179)) (node (lf 66527500754985) (lf 1044943972181082182) (lf 66527500754985) (lf 66527500754985)) (lf 3359063)) (node (node (lf 8412526040113556504708) (lf 9298194936729743179822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973352521) (lf 1022439171941974048) (lf 5973352521) (lf 5973352521)) (lf 17114718439) (lf 8926461959)))) (node (node (node (node (lf 1204357) (lf 139647037456412) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 927840485325258804) (lf 7046766631) (lf 7046766631)) (node (lf 42336231399437) (lf 1044959919260631078) (lf 42336231399437) (lf 42336231399437)) (lf 974947)) (node (node (lf 13624270987) (lf 1035940073541779532) (lf 13624270987) (lf 13624270987)) (node (lf 11879702701) (lf 8486457139288823463994) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151126) (lf 6494001588452941152268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445872513900345131196)) (node (node (lf 117110136316053) (lf 102260621656092) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224227824150620029082) (lf 9298185950421209350228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967054497) (lf 1153018272367902752) (lf 14967054497) (lf 14967054497)) (lf 3195173)) (node (node (lf 12819112091) (lf 8412670155297269645356) (lf 12819112091) (lf 12819112091)) (node (lf 14161600707) (lf 1022408384810631188) (lf 14161600707) (lf 14161600707)) (lf 811051) (lf 3342687))) (node (node (node (lf 1155205) (lf 927837189676056622) (lf 1155205) (lf 1155205)) (node (lf 3959808043) (lf 1144013269855305780) (lf 3959808043) (lf 3959808043)) (node (lf 44535523106831) (lf 1022425979681292348) (lf 44535523106831) (lf 44535523106831)) (lf 2056403)) (node (node (lf 9961448974183116652550) (lf 9060679770) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550824083) (lf 927853679464792140) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 1153018271159943182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9408965512754617893054)) (node (node (lf 2214797335) (lf 1026933971449659420) (lf 2214797335) (lf 2214797335)) (node (lf 8389107765) (lf 126451891093594) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 8191210149419573297200) (lf 1876069) (lf 1876069)) (lf 3178809)) (node (node (lf 14966841487) (lf 918829986595913774) (lf 14966841487) (lf 14966841487)) (node (lf 8412634141899923931268) (lf 124804636737558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1941613) (lf 3482023))) (node (node (node (lf 204817) (lf 98964972961844) (lf 204817) (lf 204817)) (node (lf 103915728511141) (lf 963886874261880886) (lf 103915728511141) (lf 103915728511141)) (node (lf 1513254010252492816) (lf 1044959921273897028) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 7852433461)) (node (node (lf 5435957261) (lf 837764092583575580) (lf 5435957261) (lf 5435957261)) (node (lf 1098981675319459988) (lf 9298194953222417596492) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6107586587) (lf 1153006176934510612) (lf 6107586587) (lf 6107586587)) (lf 3178765)) (node (node (lf 32437539397651) (lf 125351037190172) (lf 32437539397651) (lf 32437539397651)) (node (lf 1564735) (lf 1022405085738827788) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798918) (lf 1153043563014766652) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227973)) (node (node (lf 55528894341157) (lf 927837186790375470) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 1022439171539320858) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15906480301) (lf 3473789))) (node (node (node (lf 1646737) (lf 139646903238710) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 1144039658134208566) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311307530437) (lf 6124958620587021942796) (lf 119311307530437) (lf 119311307530437)) (lf 7986667575)) (node (node (lf 12013707411) (lf 954862082686615580) (lf 12013707411) (lf 12013707411)) (node (lf 991285) (lf 9298194954321929224270) (lf 991285) (lf 991285)) (node (lf 1826911) (lf 1153025968144105492) (lf 1826911) (lf 1826911)) (lf 3211543)) (node (node (lf 1946378261) (lf 7822230229749414133804) (lf 1946378261) (lf 1946378261)) (node (lf 4228358177) (lf 1022408384407977998) (lf 4228358177) (lf 4228358177)) (lf 13282196222757233557544) (lf 3178841)) (node (node (lf 88858040197222780681601030) (lf 837768490630168628) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 1022420480512458788) (lf 14564270279) (lf 14564270279)) (lf 17114718383) (lf 98964972404764)))) (node (node (node (node (lf 1204359) (lf 837764097616855084) (lf 1204359) (lf 1204359)) (node (lf 401449) (lf 8412670159695316156468) (lf 401449) (lf 401449)) (node (lf 5436448781) (lf 1022424879364341808) (lf 5436448781) (lf 5436448781)) (lf 679987)) (node (node (lf 1155085) (lf 963883579015348302) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 963872582892437562) (lf 11879686289) (lf 11879686289)) (node (lf 122610110881943) (lf 1153018271025725452) (lf 122610110881943) (lf 122610110881943)) (lf 2089087)) (node (node (lf 954862087250813060) (lf 1144016568389681180) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1548349) (lf 1026938369496268886) (lf 1548349) (lf 1548349)) (node (lf 14899937440) (lf 6936768495413189017636) (lf 14899937440) (lf 14899937440)) (lf 3162407)) (node (node (lf 14966595735) (lf 1035922479141044268) (lf 14966595735) (lf 14966595735)) (node (lf 55531042086981) (lf 1022424877485293588) (lf 55531042086981) (lf 55531042086981)) (lf 1941731) (lf 3457381))) (node (node (node (lf 1105927) (lf 95666438078510) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 1135009369000722486) (lf 11611234443) (lf 11611234443)) (node (lf 113813078204559) (lf 1044959920737026108) (lf 113813078204559) (lf 113813078204559)) (lf 1728691)) (node (node (lf 13892722831) (lf 1144039658134208519) (lf 13892722831) (lf 13892722831)) (node (lf 3557072917) (lf 9298086866831360507980) (lf 3557072917) (lf 3557072917)) (node (lf 12691760790363645214744) (lf 855761999895183374) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 2105597)) (node (node (lf 204821) (lf 1144027563506122780) (lf 204821) (lf 204821)) (node (lf 33538661785629) (lf 1144052852273938522) (lf 33538661785629) (lf 33538661785629)) (node (lf 107598678076773038304280644) (lf 140749300170800) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391803)) (node (node (lf 999903581216882830) (lf 1135002771930923054) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 47834058006599) (lf 140752723296278) (lf 47834058006599) (lf 47834058006599)) (lf 8389501005) (lf 3539315))) (node (node (node (lf 79791760605869320014184452) (lf 102263507337270) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460010125) (lf 1135023662652096566) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 1022439174492110918) (lf 6107619411) (lf 6107619411)) (lf 16443547861)) (node (node (lf 9731956877) (lf 1144008871808172060) (lf 9731956877) (lf 9731956877)) (node (lf 3691307031) (lf 954876376740692046) (lf 3691307031) (lf 3691307031)) (node (lf 6107603021) (lf 1153009475469443092) (lf 6107603021) (lf 6107603021)) (lf 3162383)) (node (node (lf 10404368996933625331722) (lf 139646433181724) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 4228309039) (lf 1022424876948422668) (lf 4228309039) (lf 4228309039)) (node (lf 128108608413863) (lf 8191246185913173721150) (lf 128108608413863) (lf 128108608413863)) (lf 3227975)) (node (node (lf 99517413499043) (lf 8486457132691753697326) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 1022408385615937568) (lf 1646665) (lf 1646665)) (lf 7449927727) (lf 3383707))) (node (node (node (lf 7379454317793767374980) (lf 102263641817146) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 138546787582006) (lf 105015240155303) (lf 105015240155303)) (node (lf 134704470204565) (lf 5903624713299868942348) (lf 134704470204565) (lf 134704470204565)) (lf 8121032793)) (node (node (lf 14161207443) (lf 1144013269854748700) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 963886874530332756) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364418639) (lf 8191201127926667378710) (lf 69825364418639) (lf 69825364418639)) (lf 3326231)) (node (node (lf 33537319477269) (lf 94564040228908) (lf 33537319477269) (lf 33537319477269)) (node (lf 499761) (lf 1022424877082640398) (lf 499761) (lf 499761)) (lf 15638257833) (lf 3342681)) (node (node (lf 127004935774371) (lf 1135006070465806388) (lf 127004935774371) (lf 127004935774371)) (node (lf 15638143177) (lf 124805576261668) (lf 15638143177) (lf 15638143177)) (lf 15906709681) (lf 9060139036))))))
set_option maxRecDepth 524288 in
private def p22152 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14cc1cd411d8072047208dc0390235046601c8118818f012406345658a6215926cbc0391b2d04c60258130816700dc0594e638072047a2a6c52f0a99153e297854e8ac714c42b141e9807607a20f8c03b03e107b601d81ec83df00ec0f743b7807a0eda1dac03d07690eee01e83ba877300f41dc43158d1e0c5218bc68f062d0c66347831886371a3c18d4d838d06360a2a8c52f0aa11a5e34586968d2b1a2c34a4de58b96398a360c04d1bc9004e360801288d31da422c4097812e16d2233c46708d200b273dc5ad0b5602746ee4e799a360e1469a45598bb6156273bc39507b12b46024804d050d09362de81d704992b0e02784ae9297178c2ed89ee925f252c4978ac309c62b426b0c5eb1abf10242244cc19982358421b8d5e92bb149c0cc851c9297252c27684e71621252e4a584df12b939ce29585df0cea39ca73ac2370fbb0da43ee4e7383ea15623eec5e30e7b1a0c3ee46c98d921cf2738c64d0b721a4e34186928e531edc3944d299a520afc6784e6f806e00f42184e6d86c20d8c418444b8bd6112a735c2371c3d360611b8d809b7b17ac30547dd8d2636f43ee4e6986c60d744194e6789f61a826f6c6831bda1a4a732c2350646387a731c03700760a5c11c826284ef0a3c13b4e618b52182a3a0c7410c41397e0eb8bf69cbb084460b4e5b84fa0a0c18e4e598bd61812358c5e90d61395e01b803b0c0e16a413145118a22381213bc23304ed1e7e3db879e8dbf01043e586df017139562ed85568d9f1f04367805e8e271db40e187490e2538e671c805e9ca719342dc852905a60b440e8831f0a821a4c3cec79d0f921f5213fc27f040d1dde3bb86f58f961bd23ddc7d30f761882728c4370922227a723c1c31c8e1be2375c7cd0dd5393e1f584c49c9b03b409247358fc61f2439a497b866a0ce44bd47bd8f921ef4310477b8f821dea725c70b1c931f2c36f4e478f821c3a719ce471c662c8a723c4fb09fe2bd26e2c673092a37142ab4e458ece1b663e686d89c87054c720c0e900fd38fe27d84fd15d138f627089568da3017c368877c9c7338e43674e3b87de051426284590ef638e63e087689c6f0a7c03f4e3580920a2a38cc7c10e3138ce27e8aee9c630a5c717c5ed0511125e09c8147092d38b61818e2709b9122610c81d88907120c31484889c570e5c1c884809c530adc15a83989c4f1d1c3a887869b7f1a2c6df47738f921dca712c7510e8d1e9e3db87a69b871a241b38dc29c470a3c13c47dd8fba1cf4351c6850d46186c17f4e219b2a1f3a70fc68906b2370a70ec68f0d2e18ac18a4dc78a56371a70dc66d0bb61a8270cc3c30aad385e51084e3145538560b8818119a9384e19d8e11851e0e1a707c409084d38361fe807e8e031f2c3804e0b8da2017a39dc7950e75382622f84969bf7131c6fd4e078abe1612364c6c90e491ece2e486048b371ecc2cd4e058bd21aba701c67b0d5d1f46341866f0d491b0e36187d09c0309042da4dff818a11226fec3b3084d37ee23084b08d4f1a143534df98bc21a9a6fbc5e90d691d363e887d30e9937d633886a49be7118c232802c9bc71a3c1b786b69baf02fc1504a13845e0a8225ac4b51426174c6eb44b59bc628aa257c4b50c6212ba6f8c5e30d0a19c41b586a29bdf1044207802c9bdb1cc46f5c6850cda176c351455b8a56156a6f4c5310be20f5433e85649bcf10246ea4de58a6214d410347af8d921ebc2cd47858b361f3c3ef87ae8d8b1b143c24de389ce23ea6f0c7d30f010e66206840b00590406320809b073204040164ddf8f4a1f8a6eec5330a6a00b26edc66f09fe1a8234dc5d30d3537660b281670059375e6e88a349bab175c6d34dd38d0a1a8a6e8c8fb09d228aa6e7c52f0cb217342a64dcd818a09041b682889b97090414447319b7a1f72363c6c70e611e963e487a49b9308dc13b4dc78786156a6e2c7a70f6e1dd26c8cd910d51370e15482fe9b8308dc15483068d431a143504dbf8cb61a526dec7df0f9d1cbe3db872e9b77013410285f304151b463da86d09b730e441ec42d7807608940e581ec859b0b3431582d682c70134113827f040902b601b825b0159058637587cd0e1903e60b1800902c103de07c80f70c8136de15783149b6b17b405980ad0b92024412185b49b67157c1fc8da29b63072c0f54daf809e0e5420483d69b5b089c11282609b572fa41f18bea887b10f41ca83d69b530fd42134da78d1e08f42da4da3809a368a6d2c0f50231368e104802b07b5368602783f900fd367e12f8d9d806e02b238bc7cd0e2d006602680188417089402681cb04110066104801900fd000e02682270415000600680030002017c1e286cb0ebb1f2c3ae4d9b8f9e1b2439e87b905fe165c3104d998b12163c31082ff0e831ef43e487409b2f03cc08e4d958fbe1cf26c9c685055219c41838d870d4536466c383028a8714a432a85bd0a85363e15782d49b1b06ec14181b88a9714bc2a5474f8d8e1d3a6c5c1e71b1314bc1d985509b0719442e083410d251cfe3428d830d921f3c6bf873f0d861f8435286a70c22161c3494d7f860218546bf4d878fc236163e9873e9b071a1439e87dd0602186c3524d81854e0bfa34ec68b0d39150e0eb85429aff0c0c2c786929afb1b7c3e587648f631a142f182330d46166c3f087d30f6135ee3a58d798fbe1f726bbc65b0d39) (ReplayFast.packedGroup 6 0x23bc79d88ed0cba0bdc4704f3f9ba6165417f4f3d8a16381279dc6bf1e73171c34a4f378af2179c3024f35838e1492799c6bf1b693cc61e187cc9e5f1ae434a4f2d86c2238a795c6bb1b7d3b7617988e29b17175c6c54ead8cc20ecc2e78ead12e5270e6bc8dd2936f270c1b389b69d63194419586928ba31744758412b804e00840958edc9e530afc0ec4ecf87b60f5c6d78ece9e4f04c407fc0ff01fa19022f9c5f305093c9678c86ca886303b40874429886216842144f2381b61c4c2284f21829e046a78fc55503f13c762e8854c9e37036c38781c29e331bd40914f178b4616cc2164f15804e008c0b44f1381de05ac08647338cc2154214ac6d30e660a52788c36306b60d7c5204f0f87f20f722fbc6230c6212121b8c5f706e21ad2786c59d0b4e10b236fc0870dbd3c2e1f386ce9e13197434e4479843600cc02181391c1511de23b84790c813c1e26a89349e0b03b40864f03821a3b443da4225844a0812780c47b02353bfe25181309dfb03d408d446b88d6043277dc0ef02e6043277cc6e50f253bde04680ae9deb020c05c80a70db21b82779c10b1da20492778c0f102be049437c87049ddf05e40534eed82be1b5e38086d68d4735e46ca86a29dd71a2430b859b0e861f9435146178c2e1874774cdd31dcf361c17f4ee5845607b2706c03d1c193b8e3a087b68cd719ac3348a668f3b1e7429f461b8c360bfa22ac0870171113e227805908a93b862f182370e793b7e1f78c6898273174609855518dd1e2e238810c8aef1b4c3c585768dff1d2437f4edd88ce12c23d6c66d1bd6377c3d64edb8c6618fc2584279846e09e26bfc3f51afd3b560e481d884b309640f54ec7847a3b547634ed982a2398a76bc23d06313b56315831a9da703940594ed18dd61bda767c5f10b693b3606f80b29d97178c3544ec9843a382a235c6db0ddd0e5e1cb846a9d8f17541a586969d8b16a418e47c9864e1f22761c2370fa53b0633186409d7f17c433e83d50ac53af60eb86550a813aee2cc83069d73197434b4eb78472099275acdef0b6938ee3308e3a8d571acc35a86330d5519e620485f10cf13ace157831a9d63079c2a64eaf855e0c5a6c0c5e51b01362e32f8d8a9d5b079c2a84eab8d9e1b8a356c2a906011aae2d4831482031ab435581011b4d3aa62638ea788c21212752c3a909013a8e15782d09d43079c2e885509d3f0c8c74ec23506053a6e11e83149d330abc3204e399c72114a74bc23d1b6d3a560478d9c9d27077c130467987aa11122f7c6790bde1aba748c5c106761a4a747c75f0ed13a362b38e8b89721a02744c7310d253a1e1c883d69d0b11842404e8384520812740c3a10eb6017a3ccc6810f321f0a73fc5cf075e152a72dc7bb0fc13956120828a9ca71b4c39181f69c9b090418a4d9381ee04622ddc5690b76364a71dc1e7059d38b61d98461098e197c2404e19881237f62e78dfc9c0710242224df58bee380a6e2c5cf0cbe0ecc2a54dc18bea380a6dac5d30d29366632c85cd0d2907c611581f09b270e7c29f4d91846e0c1a6c0c2330b3535fe1c883da8fbf1a0c72947d38d1238b23e6c52b1b891f2e01b8db48b17162c6cc47c98d0635fa3e3c0db1c751f063398e188f7f0d9c6c945598a5615623dcc68f1cb51ede3448d808f6b010c72647ad8a563952288c68d0a2109fe026827e891300cc24447ab86ca37023d0c6851be9047e01b811e86071a24181453f8a5214fa085c0310215155e295855683b700cc0ed41d9806607621d1c03507450e8601a83a0874b00d41d240a5805e0292053c02f014d049e0218126824b010c0924129808604a2091c0430245043e018810e816f010405b40bb808202ea05cc041017102f602080bc83f301140fc41f7808a07da088c03102210e9e01a83a683f701140fd410d806204321e3c047078d0f1602383c48d4b1a14352438f8fa60e3a393c7d30e4d1e6e3e9879a8dab1f7c36a47998fbe1e823b7c7df0edd1d663da87588e371ed438d46db8f6a1b6a3cbc7b50f551b963da86e48ed71ed43b547618f6a1d823abc7c10ead1be63e086f88ddb1f04376475f8f821d7a384c7990e11166e3db859a8f2b1f243e347498e921e5a3c7c7490f1d1d6e3a4875a8eff1d243bf476d8e921db23b1c7490ec51e2e3ca87ac8e671e5439947238f2a1c8a38ec7950e391d563e6878a8ea71f343aa47038f9a1c0a009c7cb00251c7e3e5871e8c431efc31046d58f7218821c7c753071d017e36a805e8da71b4c02f46cd8d9a017a365c6cb00bd1d461b485e30d0a056c11b8d908e8f1d1c3a887e90d511e063f087d30f0213726fcc6851bf10bfe34482fe860f1a2418343018d120c02182c68906091aa634286a889bb1a1c26e45418a52150273bc04f1ced1ac634686b09cfb17246de4e6f8b9239ba718c2391c6137de3468df69c0b1a347024e038d1a380a6ddc2251b7502b607380ac9aef1a2c6bb4db9809e36e26e6c5f91b991a6e345869a9bb717846ed4db78d1e36da21ec04f087936c61128db09b6708a46d94da580723692102c04d0409081e026820684130134104420d809a08321edc04f07b50f6602783d887af013c1eb43dd809e0f72359c68d0d651ad634686b48d5f1a3435746b78d1a1ada0f5c03b03d50c76347831c8d331a2c34c40b1806e02c2057c037015d073e29a81ce8737)) (q (ReplayFast.packedGroup 6 0x11047434df5810e02da6d1c26104ce039c0574d9789222ef2667c0931bb907365c581cc999703345c14a198aaa2862662c13501da048a5cccb9918ae0fa46344bf397e639746014cc385863b5265ac145027a2e92659ce0b0dde0432658c03b006e099a60dc381070a306a657c52f0a6a3b920a4c14901e6046a656ccad17360aec5ca4cad857a0afc5fb4c2d97c60dfc5f04bf3843a085c5fa4bbb806a00cc5fd4b9987e20fb46284b8f81a6036c5b14929925615a449445758aea2c125c6c031006a2e7a5c5c01d00c602ba5a8c08b018d126e1fb849a96071bec0924b0197ce05ac5e748cf974212445c748c3886a123456e48ad8c4e1a52442c949161e056c54c486d8b4a16ac2228bbb176a10d42468ae709aa2eaa42cc14f1cc5215609d848f0eef04943bb84be909b03d408e47978d7e1e5a3fdc77d09891fd66d280650595058e0a481628f2f189c3bcc5d50d291cd601080ae8da32f1415f8b908d73011c0218bb48ba30e145cc45758a5e14c458185691601158605f84488aa70e14611454f84b618222a4c52f0a6a08b40f64545853e182a24dc5310a66126c1ed429584de0a52260c7f70ff601fa255c7f30fea01fa254ca2b05d229b2165c03905950c063f08d850601129e5f8817103020e5c5ec8ba900ca369223ec181030a2d421cbc171072d11de5ee82bf172511ce5f9838518590e9662f8c6d09222eea1cbcbd9030206145d48b69059703d40e6c08d1bb903fe35c8e0480ab19842e840078086001c65740538da212fa028c7610ef9001e5c58b8d008a32d40238cc7039a158400380ff00a20b9c665405180a214dc0228cb517162e340238cc7039a158400380ff0abe333c2a9805500a619fc2ba87970efa0e5c1d2813080a301440228cb517162e340238cc7039a158400380ff0abe333c16b8cb30596332c33f88591eaa0afc08c8cac8597011465a8b8b171a011c66381cd0ac2001c07f82e6800f011c6638045196a07342af8ccf0ac201440038b8d171618ac32f82d7196611cc665847708fa33142a78cac839b011465a8047198e2e345c582cb0412009c0e684a9094e368c09844a9808e331c0228cb50596082401382e71996082c6598051000e197c2398ccf07f21612239c65f115a19fc662885908fe3d4a173c14d1dfd0b2e0228cb5041632cc0238cc700fa01e41658ccb09460f6c01481308597011465a8229199e01e4028867f10b20afc656816381e60462028c007008a32d40238cc702422e345c5866300a212a425184a719960a8c0e682af02c6082410682291bea333c33f886d110a233c461867106ce0b9c39a8dea82c7011c6638045196a157c6678051095217bc5c58b8d000e198c25384a31996058c658819d0cfe330c4368361119d01460228cb5008e331c02882cb029a368c665855f0cfe333a028c007057211b400280510596045c1d28cad0ef21bac08742cb8596001c3318045196a011c6638b8d171612aa1d2c00708da014402a814d098a332a1cbc00708da011c663805100aa122c25184c119950b2e0038047198e0fdc03e807b00ee198c1cb40fd829a128c3f7400781fa011c66388550946332c1d282cb195a001c6628391115219842a28549199d001e1658cad008e331c42a84a31996122c0228cb508e6365c42680070a6e0b5c15f8cb29b2f11cc245800500a2015415c810f117b1bcc3bf84be85970e940238cc710aa128c66580fd008a32d46cb82cb0cc232cc4548cc5115a333c1148e06915b19fc29d88bc91530e441dc43a5808e331c42a84a3199612a42458045196a01f41e683f907ea082c1048ccf198a32cc013853b000e11cc6568f210a49001e003805100aa12fc1d287590ef921560228cb5008e331c6d98ccf10aa332c454807b07ea04c466280f3115a32b2454c8551996011c6638045196a36cc6678e4102620524656867f08e222a2720c0fd005203cc65685490cc20ee466288ad88e619fc454454981fa19fc454885908e60afc6628cb30a920ee242ac047198e05343f7c3f709a5153e15f853b10a903f60228cb5008e331c5c68b8b01fa053425183f7095704c401480ff0ac20f6a1cbc045196a011c6638b8d17160e5c1048027039a129c09843979996011465a8047198e012c5c68b8b0abe158466780ff0cfe04c43f783cd00fd03f61cb8cb10296332c0228cb5008e331c0258b8d171603f42af8561199e03fc09883cd033a330c25583790cfe32dc3f78e4081fb011465a8047198e2e345c5854f0052009c07e8209094e01f41ed454f8296011465a8047198e2e345c58131094e06740e68cc3041212ae1138379196d0e5e0228cb5008e331c5c68b8b02c6129c2a7856101fe0e5c32044a7894e12ac3204163808a32d40e6838506f632dc0b18cc2914b1c34375810a8a9f332c0228cb5008e331c6bf8cc5041636cc659854f199e14ec45288ad097622f26d1c07b00f2368a7abc0f3029204c27aac1491ea70afc6564f518cb636d27a7c0e71b393d3615a824506293d2e0a781189d07159474185629e9303942164f478d7a0dbc6fb4f098b8e0d247844ec18a6219f476047078dca1c1a7a2c3491d713b062308ec08c1f3a24350460d8c1e167430647c18a561f027a1c3d50cfa12b2733c66f1ccd3d061ce853e9dbb38943f48dd29b13197c6c448ed9dba23b2477c4e111c3) (q (ReplayFast.packedGroup 6 0x416619b833d11fd415e11e8354a0ab1424804461d8b2e187417f4319863a0c641578354a0a714ec1d15051855e3fba827c4e109de257a826ce211d21412e201859aa09313844855047809a013c2b2504589c213bc4ad50439afe1112820c33d122d392e72581c2914b03bc09e88a4a07f1da43ab83a2a077056c192903b150540f61ad8237060539fe3308e7ea0770d6435645998b320c0a81cc3b9085140de010811aa06b17e422250338e52093a818c4e3155540be0ad8a709fc30ac47f043b587f60ed2816c6cf1e3540ae2718a6e9fc308ec7f05029880e1f4a811c73320461532813c32506462372812c3fb0a3d408e1fe83b4a0431024216501f8146170c127501d80f201cc150501b8b86166a80cc6bd0d7e3ff280bc3930825405611e82af068e0c6a74bc3471d2d404e59d901185e629ba807c40709b927fe4ff8a3505d229fa4ffc2f313fd268e19c89a299eb11d467a500d884610942da500b9ece02ba133cda3011a099a804c4091bfd401e07380b28b3b16742d384269f6f3edc18d5003a0060ce419a897ca00b078c0164fe786da3f9a801c8ff0666237a800c76d08a13ffe17b8b3c964b138c5924b2d965a28dc1748a809ffb3ff44b843d3809e0f4c0164ffd89c62cfa7fdc09b011a10b2569c4ed09c62b4a596c2f705e6280257dcb3d15f613e45964ff98d0e11743dd49ff85ee27fa7fbca6f09c6244a7fac4e312793fce332866f16093fc62e485eb081235842228f5d115210aa6ffc5f91bfd3fbe120836d06393fb620485c91ac23d742164feb811a02c27f4c5cb0c153a4e11d8e929fcf09046db40bf817e112a2a0c5b90c9a15027f2c5bd051e093c0b683869fc700ec01c82cc9fc3077c0e74fdf86660a3c119824c9c3f0c9c11b8e711c42387a7eec5691ce53f5e19386930f9e36541ae86711c3e16547444fcf8f9e16547eb4fcd8472172c2da4c9587f20f5a19fc0a3067e325270ec5d5047a3872744ce891ba5163e192858e8e3b086c38e4161827a0582720c1371c811bf609c86fc9dbb19c476e4fc387de3f3a7d5c3f31f991cee078873a8a07021c2814f638cca3eaa30bc0871ec504ae036812a8b23164430b4fc185523f027c8c3f31f213e4e09f8fc29ea704fc7a94f6581a23e4a7aac0d11ec93cd609d8f549987084466141cd806e073277ac0cb1de93c7e10b8f1e9e53086c79448ef89c623ba296c5091e690e3e296838e9fa705347e94f7d845a3df2780c1511e013b561088ed48f8317743e04f378b8a3cda763c34b1d8d096611582588ab319b42ac47b5826a1ed2288c67b0a2109fe113827e8f571a243d5411f829e047a7ddc6bf1f753d760458f5c9fb7053c77e40078082001a454c3f511512d4606f8b509d4319847504e8787ea3a1a6ddc1cb1b7536e61fa8db89b6300ec6d84fd98bf203141454edd86ce3b746e14fc1846a0d9c17f48bd85663f020a0c14111793ade14b8eb69faf365417f4e7f8b0239fa75cc34d1d71163e1ae815b1dba0c0a2c3c5870b1e3ba27eac22b03d13f4e25281309efb0ff47be4051891a3f4c02884be9fa7123421a83c49fa3010c09d86ce812f01f403b85ed0541025607180c7012a025a05ec43901791e2e077814102ee1e2a7e7c43908a13f361118fcb828e1b3a7e4c5cb0c113e460a38f909f8f039c7d74fc59afa11427e1c2bf0221026604d80990b693f06158802c844b072c1124fbf8bd610242e485b49d331a3c74c4fbd890612043318da49f77171c6df4fb99c921bd405c800902453ede2d1869c9f533ea42134fb58a6614bc1dc4fb3892235427d8c0e51f5f02346ce4fad8b9208bc70684269f57191430747bf846e1efa7d4c5d71b3a10a23e6c3c30ad21f327d3c15f0e021ba2782c1351e09130e705877d09853e962258d7f1df236bc2f884489f470ed477c839308893e862e2854c9f3f13544a746fd85f61bf40914f9d883e062c6c4c0831f39173e2e78d889f3b032c0534f9b8716391a7ccc4351c8d140626a85009f2f14241eb4f9587ee01fa7c9c0871ec93e4633f84c49f1f10542284f8d9c161c440e1455d8aba0f627c5c48b09a53e2624884be9efb151c2c2454b8b8a152a452c8a5038505ce0b98f7c9f0f0ff41dc4f8587f20f6a7c1c3ff09a53e0607280ae9eff03946ce4ef987220fd41da450381a210e426a80b91df2140a7bec085014d391e1f183c48e7704dc72381248dfb1cec37e4f7b8106032c05c4f7987ee0f5a720c0ed1c813dde07d81309eeb022c06f80ae9ee7124c1e24f7188a21da43b287571c920e8400680b89edf03cc0984f6d8bea1ad2785c0471e153dae00b801f00fd007600a801d00fd03de07b811a9ed30f8c21a84509e2704f47894f67811e02442da4f65886e02e27b1c26f016d32ce0188cb29ec300c40a083ef19653c0607a8f008a8b172c2a24f5f8cb61a627aec0df1b393d6e01b80e500fd3d66190835b0f6d370632286928a1b14346e0492f8b8a3962491c92f12463d6427784eb124d3d66491894309e22b02491c4e909c213944914f55892204927a9c0ef057e042a38ec1c90e461c740ec828f03ed3b26019813b00860fcc7644f03826e03c472381229dff03bc0bb814108e222f645e810c9dcb08440e481da9cbb04d407681771e0509f6039807709a5025604a827d018d39060c08161838605840864e0787ea) (ReplayFast.packedGroup 6 0xd847f8901a85930b2458b87990c56189c3128fef04820594179886510ce17b42e485b50732073c0f9820320ea29aa3d6c5bb0bb21e6473884ef063e3f9c47645bb8bb22c5c33287990c86178c3d685bb0b720d8c74484e1067a42ea2ddc9191fee13ec27e8b1705e62c5c332906b0fc61e543f285d91fee13dc3cc86610cba198c3138a6714aa263c2f58a7b208a16ea48cc65d21a229ba3d6cff70cba2464554836309fa13ec3d649198bb22c5c3cc864306c616e42f186651d12138482047ad95262a8451f85e30bb22c5c33287991ba61f943f187a70f2a3f7486189188bb3272c58b8ff709ee1e6432e86630bb22c4427e84fb15c62c1c204905520fa278458c83630ad21eb41de85eb088917663cc85b91fee2c5c33286630c8641242ec85e109fa27741b18e89067a250a2ecc6430cc62c5c33287990b7241242ec89d50bc60d8c744833d126117663218663162e19947fb84f70f3216e482489db0cc2189c2ec89c706c627744efc4e911d9271e20487990b722c5c7fb84f70cca198433186430c4e18946e987e50f3e17247f88fbf0bd640841298f408bb317642f19045138d276e27b832706ba39d47448ded13ba17844ef84fb13aa19e44ed50499fee2c5c331905505e6296427e8a4e9fef2c5c33287990cc2198c32189cb1fee16e482490c521aa39c430787cf0bc2178c6bc86a506ae0d8486b9055149d435e4e389d51d2e14247f850d59fee0cf43318b172092434e1798906a0933fdc277904921a30bcc58b4ff7962e0bcc32e8ff7162e197433190bea19f13ac52350c58cca0c9c86245bb8f4e1e7c7ee85bb149543361798a56a1970bcc52750c985e6292a6c0c5bd1b01431e4ec89e520fa27ba1e7c3cf088927162f085e31389431673887cf1af20d7435250c38a0a263a860c2f31225272e32e866312451e861b087a0937b26f41b389caa08b379c7f8461b8d4e1a942ca861a9c0313844a44b17962e198c8228e009e7b1af479e4e8d8a12112a6fcc4fd1bf13a0e38d87388e831a1415487411b852c5e58b865d16751cc63988e70962f19743318b170cba13848604b17962e2c6a700cb0f162f13a44a443d187a23a0a585c67120cd1e6633186610f322c2c3cc8b170cc2198c2748944931f190c3148e8c8bff17fc2da49578b9238023cccb1709c213bc33089568ccf17242e5898e8ab3199c3cc8558966b178427e86a0962f197433089630cc62c5c2718b348d630dbc35850c189c625b285fc2f314bd42ee179890a955b0fdc1ed4aa5873a120254bcaa5152e42ec5564a979f762a5a48cc91909c62a922a6c65f0a992a5e5528a9709c6246285ec3c9089542ee2748918a173020c05b4fc784b63f1a85bc14f1b4942d6377810ea167172430450b1a03236d2857c33512e13fae0588feb048e0c6a856c5fd1ecd38a62e48fef0c7a38a470050ab83420a1a191c3250646237a854c15b1625429e32e8f3aa14b172430550a381da32ca826d04d1cc91016202859a9b6318f46d84e018d1e3802829c3ed20a5409e19390269f8703447e140bd81a202f230bc0cf0c2d04ae032812aa10b1414842505f8b8a417a840c66f210141ce3369072a0b7172482d4ebd8b7a3af270ec34b1c3942866d0807f0092112a792c0451e4904063478100a13f15e46e2509d93ca27bc1e189d8a137142c1b84783931a1d145084597885a10a4786840b1f0e1eca182c7830f0e1ef471285970609408e2e486051f5a182a758c22d059916262c48eb092a72c8c27189528b9b173481145118d7a144284cc5050a3d42262e590889de703b47795097846e0bfa84ac325064e25c27e4c2971f9135de2ea8d768d5b0c943565093864a0c8447e509187220eda75dcd851bc23aea82fc5e720bd3d0630484270ace3d02745c65f1b8a0ecc2b38e8b09013ad62f58eb48eef04ec3bb4eb98cc6120424283ad1d713aee75d84dca037374c80d85e113ad412e2df904aa11f1a242f182370b35423628485229d73045c03f47458baa3ae22c9ce250fd21d14362845f09f61aa42c984dca11712c433e8db8a10b118484246ad82b61ab2844c2970c15421e2e386bf1b7942162638f42a107178427e86a8a103178427f86a88ac7178c2b1506785520d9c833416f99e2337c0b7818319ae3bdc64245638bc227621e6c57d0cfa179c1e68562a0ff12e429247bf8bc61efa83ec5050cf141ee11e82a0a00b17143309004a0f3161c74450778b96181a80dc36b20c53f061968fc09e8b0d246db85a31e89100e34482350806406a2ddc6490b753e060468f809dd30da42f182371dd141d62b485589d1b3afc7468f42a0e7176c2ad47dd865e08d42e087dc9b63189c2978db1059d41c66aa867f1ab13cbe33d86409dd7171c79745c38b860d7411a8eeaa00b408c802506f8cca41aa775c5e108063baa836c5c11fad41ae1b190628d33197434c42ad855a0aac009871503b141a62f586088b231a142c850678b0e3f5a830c6891b0a4182831c5e31ba53cfe1198fe48c43174c83145918b2218843de8e250fc63cfa2c8c5970b2138062f68e00a0cb170419d8e889f9b17b47e647d382b61f4a831c65d0d29415e82b831ca0c318743dd505f8af2182282ec5c92041416e204842aa04700f401d8550a00b401481148a582d62292819c5c11d220a3c11990330fad406635e904f2031)))) (q (q (ReplayFast.packedGroup 6 0xb2c19e833b11e2189446f40a18a6214d4134820d01420dcc1358c0a81430284298826904d70bcc5a340a18a620ba431e85ad04e60c6c18f852f014225ac4b288ff0bbe0d1c1a488df12e209dc711872a814309cc050901516590286135863d0b5a09cc18d8ccd0a6214d4134820d17ea00cc17782f105d20bcc18f828d0a5e136c45f8b411462269c2ef8675069208cc13b8b450e5a1cac2e087a50e4e39cc2ad824f07ce02842bb44db8a6214d41068bc709b605c45ef44db8a6214d410680e9054201f41178c171b223ed47dd8d73169509ce298853504d208341398c0b0616065c604838117bd09ce1348531108607d44628dd884d709a4298826b108607d44628dd90a6214bc0fa8b410b5a18f418d831d063e09cc5e482df05d22ebc519819d068e0d245f089a9169225ac0b68e1284e714c40fa828f135240541748a3284d714c429a8269041a302c6038fcf063e0c2c298853504d208345e38b4d0a5e0bcc1748385051e2f7c0d081a516ee30541358273135a1e5c80a8a31147228bc26d87849f9f0dfc6044fc98596018c7d74fa397620b7c6044b47968e2a040fa89f29f2b14bc2cf85330c4e36fc6da83ba9eb325bc7a0c2f312293b967728c5a9d773aec5f44ee7886636e276fcedf07e60fc46324edf9dbe31ba772cc690aaa304275dcbdf0aaa2fc275bc3ed07e6314a74ecbfb1dca3032746cc4f0a762ff2468cdd91fdd205e40b88d0918f29841798b1c908721ec46381f5108537660b281671bb9205e19e8816908316b431e85350a6621044e0884306b2273c6ec831c9cd70ffc71dc22f129533262978535199138de5af841f18a1388e3618e709c432f241c28bc09c27193481942078452081a6f5c2270d812fe6037806b05412e765fc82bf17392dee5b9838116f5375e2d2859f0c1137262978535007608ac71b81ea9b8f14c429984a307b536465fa853b1819360623d8d60888311046dc4d7389d22cf2552caa50a7d35c611486c09ac30fec7da4c2d81e639ea60dcc1b1859333e317863b0a32146c2564ccd8a5e14d412b8cc9845607aa63ac5ab0c7614bc2cf85330c4e0fec216848507752c6607d8cce962f15a463a4b118bda4222583c507095d2b5e2e08dc0862f415c18b4a9386820d142604a7b87fa3e8a528ccc9087635c2522cd751ae610dc66649e19bfe375a173c3f705ce128c01483d693b708cc71145d9867617041b19063051e08cc2ec87e50e5227560c2824e93a7012c02784b693970d846f547a98bae383a3d1c0af0166172c7b34383883e10e477a437d87060df46a646c7809e3e522c8c5e506b207d42c887a30f5236143638e6b06fe37224e3c32d1d391b267ac86c91fbd270e20484468d530cbc11a859586d2164e2f18610860f13ec22f85931d760c1c3f085950d51263e22f900e90cf159c3e046738c2a1a4a2c8c67310cd113622d866f0b21104620880c3089916661ae84fb0cde117c192815b09ba164c2cc47858a5216e43c28e70929714c42978584928719347eb473d86ba184639e86110c2a3b9a308cdd30c221cf230dc6c50fce1e1c712835d0c35246611681ea856b0ad4122831c8e973d9c05645d98bc6384c2ec874b0c22270a489c23105a1219e2ee8dc68fab0d1c1578e3a8f9b023401647478bc60d8c35446198c3e18641b487471b21184e30f86190c260c9c3d6c35d0b0e41e47e786928f33425448f833d15651d36118803b00720b4a33cce21212d198e2ee87cc8cbb187c26e45d99d221d3470942318462188c79e42318bb2198c1188b1705e62982321c5291b0118962e58eb68bb308c432e8ffd0462413a2ddc2f314e115662d984268aaf0bcc54144eb85e62932170c2f314a10b261798a5284f317b47e4423185c209e458b82310f3216e416482f31fee13dc3328643064e0d746f68e711d1229ac3ea85e10f2a263c52942e1846213842ec4279962e0bcc7fb827905c213ac27e8a5089d72c5c179827914c60b8658b82f31fee13ec27f8a5284f32c5c11882f30bb23fdc27b8279018a358417084fb219d0b8613c8433162e08c417985d909d61eb213cc2e1162e3fdc11887990b720b2427b86650a52190c2f585570bc60da47708dd30fca1cbc8478401089202d41bf82788aaf2c5c7fb84fb0cc10b8611885d905b31384277894e84632c5c1798ff70cba246427d8a671fee246427e865d162e0b241798a5505c2292c82a84f70cca189c3128fbf0cf208c44a5858f12250b2658b82d90592197480842d9859216ec7fb865d09fa13ec16c82e10aae431c4e945578bb23fdc27d84fd0cba155c82a8ff48aaf2afc5648ad7018a0f5474642e189be176216cc5bb0592219c2ec8ff709f6197416c89e51c66415426f8ac885b33fdc27e85d9162e197417084df05b10b861798a5485b31e6458b85690c860b64170824106da3f640f9855885c30b643cc8b170ad2176433285290cba190c34085590f8a1f0c7fc8d791bd60b844df42d98bb61e6458b85690bb23fdc27b86650a52197432186290c4612e425683bd0aae1e8c3d28ff90fc6432482a89bf05b237aa433c5d91fee13f432e89cd1526415426f8a8c8593176427082c88f5b294482a8a448593176416484ef122d0b264e587ad0f9e35e43eb87a7162e16ec1648fe70cc30bcc4dc42c9962e3fdc27b86650cc2198c1a382c91372) (q (ReplayFast.packedGroup 6 0x33c5fd8057042a07545f3829316fe032c5af83231e9e008423982fb05720afc7a58b9e88e70b7c1bac2db1766067462243238492096c76a82bb18690a4e0ea8be70e2a033c5fd81c90b5a18f4024829304921e5c76a8f2905720aec5cf8c350ab60bc61a881a106390a4e02481d517ce1c541428737019e2fec02b82150b5a18f40d08c4505b60dd417d8c3505720afc5cf855b063a0d3a142c285019f0a4c60f80cf01aa0dfc5bf8b5f186a097c7ae42938a5e14d412c8b5f01ae3142142c2f717f63b541248293183e314406b8b5f04fe03445bf427f81163d3a0eac381019a034c61a8b7f16be074e04580ac83a3085416f81f683230e145f3416d86c226d205bc5310a6a09a413a820d1819028605080b702da06441ac81d282db07440508357108206440b685ad0c7a0c540608de506a9074605b835f0141064605b80a106be064405083571081064605083570b4a16b4298819104160a1414b8cc8832302841ab85a50b5a064414b828504d61c9c0e841918c7a189c16982cf02da02841ab85a50b5a0644026842b0512156c18e8352832318f431382d3059e05b405083570b4a16b4142828b009207520b6c16d0f2e064413f8349016e0bcc558427f84fe02dc050835f05e109fe0b6863d04fe19d40608a0a84ff0ba405b4191816e02841ab85ad0c7a0c541af89cf0322074e1748a0a832316942d6863d0c4e36c41678cc9050905b60508359016f074c54180a106ae16942d68191085605b44e0828b10f60a5c4c28cc9067602dc2978a770c7a189c1678322816f332431e8627016e18f40eac55b0f720d4a0e9c19103a6180c31381910f2e261405083570b4a16b4215816d13820a2c48a8f5d16d6028c6da8a4c83a7074c0c887971992261405083570b4a16b4215816d13820a2c43d852f14ee18f43138c0303ae280416989151eba156c5b4817917b1074e2988a7d0a5e15dc53b41918a6229f42978a77014206442bb81d186f230a20c8c0a106ae16942d6826b050a27040b6c87710f602841ab85ad0c7a3c446ec831c81430644050816d04fd02860c880a10b3e189c18f869708e62a0a0b6c191188202840b68a830b3e0644456416d832202842988a7d0a5e29dc0b68b17150105b60c885670a5e028453b864d0b723334215828d10ea21e46268c05183239c4635821b03921f5c3ed879f0e9e14fc1c383e90286036c369872303ee09a41b9830b122a2f6c0b6903316d6096c4c2419189b6180c0e9852f014229dc35f8a8309b6159c395831f1ce21f5c3cf854103a21f64384887b0b5a167c131809f122a075408282cb165a0d1c520872d205e0642396c0a1038240bc71041d5814214bc53b86bf1506136c2b3863d0c4e1f7c59641d3814221ec2978a770d7e2a0c26d85670e560c7c73887d70f3e15040e8863d0c4e261475e8a0105a616b42d2860304d6074c14789c1050e156c7f7835283a714bc0508a770d7e2a0c26d85670e560c7c73887d70f3e15044c2864d03aa074c30185b90a7e1f6c3a7872904d621d443c8c1d180e0e1c61181c10286036c1f486d3122a0d4c391830b03ee3cfc710472b81422454050859f0c4e1a7454184e914e1136e29880a114fa14bc53b84db0aef15a454044db814221dc43d8c4b122a0e5c5f88197034a29c45ec84d518e511ce19e89148647397c50040b785a60d52050c0a1016e0c8c31e82e90cea0302215c5310a6a09de113820881831cac02685a50b5a0db471a872a816f028419180b7018209dc14b8352818309dc05b85a50c7616b431e85350a6610ac56885770cea1c9c26d872d0e860a1c0d681a1018206cc2398e21005a040c80c8351022a2a6c854894c8e8709ac6eb472d885616b42d28ad10c7a15dc33a872b8c7a234233ac74d10b915de05b827708560ae42bb86748e4f159c6eb46758cea055415c8277016e16b431e831d06a119d615c85ad0b4a10ac5688277016e14c42bb828505122f34105855b173915de1b683508ab700e429a8533012603d401644db8b4a16b4142826b189510ae050832385e627ca178c2e9136509de35f80b704ee0d243cb831f05e62ac44d6896f046a39943a1872905de09fc2978b430b7a16ac2cf828d1c76093c80f83fd013e10ac56d42ef8b4a167c302427f8b4a167c305427785d209fa135c5310a6a08a410440b7814209ac61980b704ee189c3cb85a50b5a18f41b98b2d059e36c466490ab183509de1358276816f02dc13bc2e904ee09fe1798a3684ef18f42d6831b04ee1d346ec40b785d20bbc5d882770a5e14c429a81a9033a06cc5e58c1b17c62dec043827f019a302405b86e30e320bc45188a39141632bc3268bf7209a3b52178c63d0a5e14d4313874d059e0b4412c8c2c85df0ba42d6863d0a5e167c29885350c4e0b7c6048209041608a46d682cf17ee30fc4be8a311472282c29c904c84ef012c0268fa284d709ac13b8797200509de82c90af147109ce5e382df175509ae313863d059e14bc29a826b00ce07ac3cb881684d718f405085ad04d60c6c13986910f3109ce31e85ad014209ac18d85310c4e0b3c10585a504ee273c55987971992306c14381a1050909ae135827304ef0c8c3cb909484e718f43a682731bb2273a139c63d0e9a189c16880f51bba024c29882cf041616942d68287051633243cb836d156509ae31e862705a2) (ReplayFast.packedGroup 6 0x7dc6ee82cb1ff62d5c1db841f07fa0fd45f8844717d210dc33f8abc83ef2fac5f680b50b4a16ac025804f03a22eb42238e5117d1073607a8d81008202d42d285ab0a5e14c42998c6d17de319c22483ef01a236e462f843703ea0edc0e683fd16ce31cc017841f08a23eac3b441f5829e369407a85ab0b3e10b47fd8fc902d2065c74b41d99f6a01ec08d41d589ee03d431785a50b5618ec0ea82cb011a013c4e98169088a06cc6f1889f114213ec05041d589ee16ac0028d81016a16942cf8531089210b46dc81b3032318ec27b862f0a6200146dc84ad032214720d9c4390876316a0c8c533000a14bc1dd8191156e13c435f8af48323167c27384e9156a2afc27d8f2b0141001631785a50b56167c0028b9f03b207d45bf81d5179e03d40fb8c5503222f9c7ed851b098e36fc628842708921abc21c81cd014238dc7198ab709d224820c8c1d5179e06cc0fa8b7f03ee31540028b9f01ea16ac2cf8c51084e0e0c0c841f7800a2e7c0ea8bcf01ea07642d5859f0a2e2f9c21381b3039a07e20eac1d903ee07545f3817103ea2dfc62a84d50b5616946288449087224d20eac1d503b107ee383815e83f32d7c0fa8b7f03b2126c6288e37189e10dc77a41f583b207d462a81f78a2a31620fac1f50b3e16ac2138049000a2e7c2ad8bcf02f20b420fac049000a2e7c2ad8bcf09aa167c2d584271eea38dc49341ef87ee371a0edc4910e750766313863b09020764293859f0b56109c35f892283b3167c2d58427000a2e7c3138fdb1e42248c5e780210f2e1a54058851916be38dc62a817909aa249a0e8c62f0c76012c02784b28367061c0c28c3516be3f1c1c28c1e832307345af40cf9d921fea05bc52f0a6224a2052d0371b39003e024855a800b029460f8191016e2d7c072800f000a16ac2cf842703ed02de007818b000902960078005027e14c429a80a516be05f405b8be6814b04fc2988535014a02de05b827718190296007800517ce2c040bf8fc71869003e082821f0436307c1498bfa800b314409f8005176603b40528b5f019e042c377800f0e3607d2067c52f0a6a0ae415f82bd17f630d412f81ee814b00145d980ed18a204fc08285a50b3e035c007810b05720afc5fd82930a921822007c0ed0086314409f80310a6214cc37486ef0dea382c1ef8b9907c6313c1ed848b024e0b7c1358c0c800b314409f8105006218f42988627009607ec13f87390dde0c8c0028b7f00821b3438b80a517f60b4c15f8f5302162f3c075800f03b2076c0d38b5f0496307c47c80cf05f6074414241a78a6a14cc01b87cc814b3144191803103f604fc0028b7f00821b3436c827f0dde012c08285a50a5e167c29a853300760a4c0d382b9021603ac00480ef005a2f3c0468b5f014a092448c8608834f04141498c1f008204fc018852f0a6a0b5c0f78c0d04920a52002cc51064609fc37781fb009604fc018852f0a6a069c60f800517f600ec58c8bcf01de042c15c82bd05ae15240f78c35181a315c124825f03662d7c36c81f8800b09fc37781a7183e314419181fb009604fc01882bf1ea6042c5e78005001e2c6436680370e2e2d7c12581d8834f04141498bfb1ea6069c5e7432381a2036c5bf819b17cd09fe628871b04fe07d606e80d103ea307c5bf8c0d05b7089c14086c084ff00c462881fb027e09fc70542d19eea2d7a13fc045181a14bc13f82d717f60afc3fc427f820a18f4298862704160b4a0fdc3df07de0f8c1688c5283f3021406a80a483ef05dc0c58bcf1dee2d7a0facc510a5e14d406e80d101ae307c5bf8b5f03a6096413f8c3517f6092466141b3808a085c36640cf973e10ac606863d0a62189c067829303ea2fec16982bf11f102de06781b305be02dc5d941b383ee074462b8c590cfe06ca05bc19d0336311405b8b7e83ef31640fb81d118ae033c10a804503f22eec5fd863d0a5e14c43138a7914e615ac29c829d18a226040eb82fb13fa1ce41678e0b063e035c81986bf14fd07e60fb81d103f6315c5fd81c901d2033c13482150542092416d82b910de18ec298862714f221ac2aa807f189e0fdc0fc84811cc50b6e17d8e8303b107e65fd863d0c4e07e20fdcbfb0c7a189c0a781f9973e0b4c15f89fc83ef0854022852f0a6a09646578b5f05720bec39c8c59005e180c6288b9901ae382a067cc59019e050c0a38be70367146c62940cf8c06315c06781b306ea0854022852f0a6a07e46668cc904b232bc61a82490f2e2d7c15c802f0d9a1b2c70586d90e3e1ce40fb81fb05f6002c2b480a5067a29d20fcc04517f62eec0e48e5283670dd40fc8039042a01142d585ad0a5e14d416f82db1766311402580f31bba11cc0d981a9013a2f9c5bf8bcf04b2050c1918df517763aaa1bacc590c062e62191c0cd03662dfa142c56918ad07e6149828505be2ecc5cf8bfb039204fc5c68215008a033c1798c5906461b2c02f871f0efe07e43018c570aaa313c1ba83f718a611c426243758a6214cc1ed8dc70916130c62943238646180c62b432387be3adc1f382d19b8e313a149c63d0c4e33341688cae850b2e7c09f8b8d042a07cc0228bfb03920afc0fb87210e3e1c5c39b8e9d05f6033c0e886cb0ae2315a0eac51b18b107463018c58819f08540678bfb03920a4c60f81d5050a2f9c38f81d106ea07da149c0dd18a10a1638a82850e6e))) (q (ReplayFast.packedGroup 6 0xa1c13788e4832302d42d285ab0a5e14c40418447039a3182041c5a50b5614c40c84081801202d400285a50b5614bc29883bd01022fac041844718d2073649c827f126d049e09a90a2817713542498ef081070ef404180cb07fa02d42d285ab088e2d8c0ea88071eb608bc1148127184609bc6084083877a02d40e681f70176020c09340bb816a0ef40fb81cd0a5e14cc1fe83b7082a02ec37086d9014e049e1fe85a50b5616b42238b63100e075447281271eb507de1fe8e3a839b0ff41348d71182209bc71d8c2281030ef41f18009000a02040fb81cc849718ec29785330c4e0eec12583b683ef16ac1de85a5016a111c002852f0b3e14c42998937127207dc21683b712420ff420f827f16d107de00285ab077a169405a844707c6034402080e503ee24d4168828503aa201c1d68f5b041e105440284510ed21b3c14a813f17210a566c0829517a90b4649080b309ca1e5c49e4295882a0eb42288f5b0ed2083c7e542858a6224e429789370a663e1c5ec827f8ad224ea0fbc0e50b560ef42d280b5088e201c002862f0c7603ec1658ef703ee07e4259893304d614643d941f7800a075440385a50b560a520e6c5ab0b4a02d422380d10a5e14cc5e081cd01f62eb440382cb172609fc1fd8d61076e11b420a8f0503ee1bba13fcb930c76189c2428bed08e224c20e6c0d116ae020c20f80a720021b72093c229050d020604383e301a23d54373876d08ad0026002812700122f040408beb01a205dc5c98d8117da0fbc0e6841504322fa421b82d684ef16e43268dec843303442988db90866002a0e6cbeb016a16942d5852f0a660edc03b83f50166111c5f4879704ed02065e0817916ad00260938005001202d401e85ab0a5e167c2988533039a36e410c806907be0fec63a8e7b085a03ac07983bb08da09fc28c826b050a2f445e98bd7086e0202142c17916a61ddc5b2427f88da167c2d5842d0c4e1a5413f817916a62d845b284910eed09fe5e88bd304ef10dc08342198b5614bc2cf853304ed075601e863b0a5e14cc03d807900ca01cc0a98fb503aa0eda0e6c5ab0b4a02d422385ab0a5e167c29983f504ed002605a80050b4a16ac2988009032336e46bf85050891002600281270366002462d8bd1039a034420a81771742360462e83ef0017114436f87648013049c00580050a2e16ac2d280b5088e06cc0c8841504fe03441f1819f08a21da43b286f91c923d947aa8bd51756002479a41d59d7218ec31383ad090a053c7b58118832303940598797020f041c55f84e9156d041e27384f115e9002e2d580050b4a02d422381b303aa002c6c08081020e10540c841078c7618bc25685ab0b4a02d4223810718b631741428d7d1f85041e0838c65091a1354573410781a23d94373876d1ed1020631d862f095a16ac2d280b5088e2f545e8848d15ce13a428e86bf15dd002e00281d503660394020852f0a660b441fd83b7082a0bb45e88bd3172203441f1818d08a22f2c3b487650eda1c647248f55006202040058d9d015a092412f8bc9178a0864244810700bd0bb60bb8ba3174203441f182d79f8a3d92168c6270c5e18ec256848505a22e940bb8bd485a316ac2d280b5088e0b445e88bd3172211c446142d18b56169405a844702ee13545d0848d15cd07565eb817b187a317c63383e301a206cc2978533050a1b9c3b68451082a0edc1fe81d4850b034422a41d581ca16942cf854f016506ce29884331b7206cc0ea827f8a3231aa0eac531086636e421b851918c5073607285a50a5e167c29983b701660ff40bd854f186d049e05a80050b4a16ac29881cd03aa049c2248db9036618bc13f80fb0c7614c400285a50b5602d404684491b7212dc07280af1f621e5c14282d705a202840cb86b685af18bc07d863b096e3ec43cb8ba718be063461e8fc7032e309c05a85a50b5a14c4623828904e2427427489d685a314c40028db904d6054c2d585a509f6228414ac51b20450a162d285ab016a112457384e915dd09fe00285ab0a5e167c2998c7504ef10b41db41b38366319c21b8c5e84d70e94135848d091e2ed2135cc5d09262ee2093c1d5039a02d400285a50b562fbc2248beb01a210e42988db917d22e4c5f7818b16ae03ec5d68493204a14c46dc8dab172618ec3138fb508da1214263812681f7012c07d81a683ab0734002853103aa09ac6dc85051afd09ae135863b0c4e146428b84851f6a01a463a81a701f62efa135c5ab0b4a02d4223862f0c7614bc299812104d63ed41dd8d6107be105425985191f2a318c63580d1086e11443b4877b18e204ec24884bf09de2bba135c63b0c4e145c242424b87f612120eac1cd008200142d5852f0b3e14cc5c98beb01a207541fd8d61093606ac1db846d1b562fa45d68415085a3fec0c68437026a03b45f180ad17c2092c3b48452849700c429785350dda1b3c087820f04320ae40f68bdc824f14bc07681350a660edc20a8aed04961bbc37d810f05da049a125cbeb03ef1dac22941d5839a02d400285a50b5618ec297862703aa111c24288a883ab2fac5f681cd03ee0014317863b0a5e14c46dc8be9086e07540d380fb09662eb42488ae915d607e45f8856915d907e631d852f0a66189c2428f8683ab07345c9818b16ad073605a8005007a16942d5852f0b3e14cc6c080f503aa07340cc8bed17d6) (q (ReplayFast.packedGroup 6 0x167c29a86270c12096416780ad04b6008480381d9082a11b40b881c885a3037c03980051cc60464067c021007a16942d6852f0b3e14d430480cf015a09647a783ad1b45033e010801f0b4a167c3048f4f01ce0a7403f4073800a037c76f803d0c7614bc29a85330c4e01ec03c806500e604cc7da83b71d7211b42428113082a058c3fa81ed005a022c067829517b201060208b88852b3b7c00481c900822e0c5c2867f0f8d07265ea8bd303921f1a067c0090382001401e84a7050e05c45ea8bc5019e2eaa143c1710391037e00283fd01be01e44a540df800a00240e08531050e002400283fd01be252c1178293870a308206fc00507fa07e400480df12960704033822f0596388206fc0df001205c4004800507fa0a4c4a5822f0aa50a4e1f28009028a14bc299800507fa0edc20a871308b1037e14980df18b90a4e00481c1000a14c4143cdb9213235fa06fc00503f200241fe852f0a660edc14282cb17aa319420a85ab07c611643b28e491eca2e1406f8fad070a3092142c0671295076e0ed8bb6843b06cc5b48b6516b6051410e80528507051409b8bb884e7011c0228c0e84d731a420f8b6883eb107c6c441b3806600bc5ad4041808200240028531013e070c134870b0e22392422a84331b7206cc705803317fe3d945fe41b3841e1b045f9409f9c9637d2049c0db1995020e21b8f2280a300c40198b94802331bc6cb8c60801300140d98093013e002428d80830c5e18ec298819b032a068c2588d7f1dbe167c313869d002209ac317863b096209fc0288c3b18da05ec7cf4051839a21b45db401184d618bc31d84b117aa2f445d58bd717a609fc09d8777002201420e4cbd50cfe2f62041c62f0b5618ec2d6863d0a5e167c29885330342066c0ca81a30a3612c418e8edf1afe09ac6eb86bf03a60b6c21683bb08da020c0e4826103ea19fc5ea426185e624220fac5ab0b4a1114083817916c62d8421a8b66839325445908a65153e056c139408398de2f640e68bbc8013001400481b30126027c041824b16da169431d852f0c4e146c28c8b83170a12145c38d5f08e222a45c08ccf1185020e2988d81170a020c6bf8b810392123428c8b868107020c66741c9971236045c283f303923eec2988d7f17022e246c08b8507e6072423685a50a5e14cc14183b703ea2dc44e1826117050a0e2988d7f170211b46c08b850b4a16ac03483ad1706111c1308b7105962d3c20f8925159213a45634261839a2dbc0cf8261170d07260e48d81170a053c31785ab0c7614bc2cf8533077622a408d8149170200840758b6f096610b42488d9d0f2e1ddc13fc2d912a5098626a843515cd0726297853300ee09fa04fc09303660024002852f0a663e1c236809f0a3607245c28519033a065c5c1808316de2dc41f7826b039b03c43bb41c98c062de41bc8b7c813f06cc049851b000a06cc04981f901c201241fe86030a5e14cc1db8f87007a16ac2d6863d0b3e14d40a7800f1c1a10b47ae822d01161e5c130802d022a0bc2049c1b3001200145b980930c0600140048b73013e024c1fe894b17c2087c5f580dd172604fc01885330a5e3e1c23683fd076e012401e85ab0b3e14d4114822d17be2f7423b804503922fb4216808b005a03ac08786ef0de2382c38e8dab05be371c5d641c9897207e204fc52f0a66024c1fe83b71f0e012401e85ab0b3e14d46c08bed17d610b41f780df011600b407580f3022604545d68e0d0a9204ec1078229045e2f745ef8be100660b7c06e8f248127375c0498d8117da2fac5f88049007a14c429a853305b62f7c04f80d716ae022c01680f3175a19fc16f8a790a3e110475d409f850a2f7416d8bdf012636045f68bf117d60fc410e8033009200f429a8533013e2d5c045802d01d603cc5d6813b05be3c9204fcbdf008a36045f68bf117d60fc45ee821d006614bc29981c91c161df404f83bb08da3e4204fc09f039907266c0814717d9024e5f88beb07e22e4c0e48b5701ae375c09f828517ba0b6c5ef804517e20874019803d0a5e14cc36686d90dd6024c5e0817305063bea049c2db17be012429a853301262c640168bad01d63c9417281ad17c90a0e2368415077507265c9813f009214cc29a803d011600b40758b9317d62fc41428bdd0c7614bc313829301ba2f8416d8bdf03920a54134828305a22c645e0817708ee042c374871f1e3e0a1c5f442d197ca2f7416d8bdf01d62e4c31d85ad0c7a189c5d6810305ca3f1c78c8be305aa0c5437487150586330c085832d13ed0a5616d8bdf009214cc29a803d011600b45c98bdd0c7618f43138b51052a2eb40818fc7035a2f8c16a8be50586063417288f2852b16942d58531036a04bc82142939eea2fc41428bdd043a00cc5f583f105261b3c3b4841507e21162149c63b0a5e189c023804317d22eb4143c3f51152371c24242858b4a167c14282930c110a165f88beb0b5614bc2cf85351b022fb433f8dd704b233345ab842d17c6063c20f892c84ff0edc2d5859f1e9106ce00282ef07fa02062d2859f04fd00260028009010206cc002427f9c76182a0fbcc69086e31820eac81505e61ffa0c8c1351de5020629884331b722fa421b8bea801300240408190839b16ac2cf842c832302d400280830b56169405a84470a5e00140c883fd0a62161405a85a50b5a08bc1148c21181e) (ReplayFast.packedGroup 6 0x21820ecc2af0e99074e01c803d09050726179881c836700ec01e865f0b8a15420d3c3531fc505ae0b5885705d221aa0b5c2f305ee2112089c039007a08c43a6863f090d04461939092816f02dc07dc6bd213503661798870819f22040408886816f233417988768127222c27d888e810714a43d787250499020632c85cc80e70fd4848405982ca0adc7f740519db208c407b4041846223d417b891a807f1d2c85240118a360ffc040400f971e036c028809303a6037a004c05700b2049437d8761078900162d2859f002218240418009007e04f40188005001e358423683fb1b0214bc2988f7d0b0a019c1078229008236e413980b70dda1b3c06783e300e63e4c5ff40cf807e00140078d6108da00245fe81811f2502de0418009002200140078d81049610543b480b708b20f8c14940b7801200442a9408380220024028c0db01b2308a020c009002200140078d810496105421980410ed2113c2a940418b3e00140078d81049616ac2168009007e04f46b0846d007a16943768041088e022c6ee80eb016e0432020c6ed0b3e00140078d81049616ac2168009007e04f46b0846d007a169424d8449011637740758181021900fe002800f1b0200242e88011800a003c2cf8d81049616ac21680cf1f8e001401f800f1b02092c20a8d6108da002401e863b0c7a004406d809317462f4c024808b1e26377437981030f1e13cc26a80408023033c7e38005007e003c6c0824b082a00240088ba3172201445b680830dce39243b6870b0386016c2288219086e2e82041c005001e36042988f6508aa3b9c5d040518a6a14bc12c8005001e36040088b951746033c7e38051007e0fec004803d0c7618f4024808b05b637745cb8103008a08440a18dc717420f8c8164011800a00fc0078d6108da002401e80110092022c6ee80eb02c100460678fc70a6a14bc12c8005007e003c6b0846d0012020c089801101f62eac29a852f04b200140078d8101ce00f41fd80cf1f8e1b445e9863d0c4e0b4c2d285ab0a6205346e3807f088e08bc1138bc717a22f6421b8a1881f703bc0b04011801204f4002800f1ac211b41fd8b7117062dd45b7821b1b8e2e0402383e30021020e004813d000a003c6b0846d0096013c07d8111000a003c6c0824b082a00245da8b6f07c6020a089c009000a003c6b0846d022303b40b040fb8012024c002800f1ac211b47208bb681a70f8c70540cf800a003c6b0846d019e00fc004813d0a6a14bc12c8d81195a044437680d301bf0e0461c40d39e360022067c009000a003c6c08381173500fe002800f1b02002423e803f1f8e02dc0c38b9a816f0604004403f800a003c6c081c9001100460b580ef1965003e0088009000a16ac297859f0a6610b41db83fd007e003c63780b716c9003e004803f000a14bc299859f002216ac21683b707ea0ff41ef807d077611b41258145001e12fc3be876b01b6116420f852f0a6a2d8402380d30439003e0048145007e001429785330b3e00442d5842d076e0fd41fe83df00fa01ec03483bb08da092c01e8531001e0e5c630826b12560f0c791400f8446003a05bc185083e02dc496400f8916033c2978535001e00bc0d980d383da0b1c1c08b5c819f3dbc35c400f828a036c70586cd0e221df436c84c5001e0a1c029c0db0385003e00780cf16c2014c5c040cf8382124428f81ab16a62dbc029c18503e900fe002852f0a66167c00885ab085a0edc1fa83fd07be01a41dd846d0496002401e8c6516c631a462d8145005e06140698047007e088c0298491091a033c5db8c67035639ea067c491091a2edc020c1b518cd00fe07a80f303b62f4a008c009000a00f431d863d0a5e14d431380110192036c06c809318ca308c024808b04b237740568bff1872061c01f8041090a2e8c16a8471058623da020cf5d0f2e012401e808b1bba0b6c2978531008222a477282828083044c067403f8a5e14cc7c381f9045e044c70640118012001431d852f0a62189c06f8edf007e092c24284151f6a22a4034804103b231bc6348c61175211c44a381a700220f0c07d845117b21da43768f12834f11c40a08eff01d6069c5ec41d9808214bc002863b0c4e00fc242824b0a620a540ec82830ad225244ad84e112d90a0e4b48283128d07660ec8944852b189c799428389c225620ecce3d12c5074613f89408083001431d8627007e12147da807700d214bc45480df001200f41cb8041039305c40c08b908083010465a863b0c4e121476f862f0a5e14c407d8faf09661ae43cb81c90aea13bc5938b29115e15b42b484c2839301040c088ce80e706045d1404183022e9201fc07301be00242d285ab0082003c77e80fb059611b402781d11716111c20a81c9007e2e2400881f7113d00fe02780fb05063b7c0ec803f0eda1dfc22c8c6518b63e245db403f807e14bc14a85690ade1fac02f4295807e14bc29888b90fda15cc02f41d9809e03ec1418edf03b21db43bf84c518ca2e1462e843708a107662d2804d007e3b7c2cf860901f60a0c297853504b23f1c5f9805f030e00cc5fb41c983a2013c026852f0a622044407880918263b9400885690f8d010606f82d105ae00240a180051dbe169431e852f0b3e14d4313860904b20b3c056825b0042022c80381d9082a11b40e4829500810b5e16880df000a00242d2863d0a5e))))) (q (q (q (ReplayFast.packedGroup 6 0x3b4249812f160505ae19e816a839300541d984651be60e64054842e836719bc3d641a784620b4a04fc0cd013d05f601e896d1676139c56c403d807a13c4272895a82d70cdc19d88d2825f1b943b080b9001a0f12084c68f055e3b0206cc0c50bf20db472a40cf802a17e433e83d50aca40d420882031bde119c09784b6816f19143278b0e81270fa41f88d68810733c40be8ca081030094014816880e308c41a382ce80df04ec092406b872a3e1201ec92d09d22b3a00dc5e70afa181200ac0b7003600540378070802b01ac0b5803d064e0d6c00a8ea101021d3415190971c4a1f6c73881f48103005401e816b1d4222ec0358e1f10d50056037816b002a069a038c85f05e6220a037c1d902d501b66548ce304ea339a035c01503b500e634a85d5069d00560408015117602040fa40158d7e02dc036806b00de01c400a84ab107600e441a8f5111de20e201cc0b709ce20ea00ac015116a39bc7dd889909be229a01bc6231dd5005635f80b7006e2fe47378745002a0bdc42440158d7e02dc01b8bf90e8a005417b87f6802b1afc05b803717f21d147dd806d007200f403884e711460e7c00a8511109e134c4558109097633e200ac01505ee217201bc037051e171c35f8071010201bc04185850bce182a041c0150c0e395c2f4882c806f1afc036806b007200dc01e806f00e2171c7378fbb0d2a08c40418c9d19d20bdc0c584c081070bdc424839f109501861b482370fa500ee1538ee8802b005404180d900c20d8c2f180930106199483587e50e5e276c3f4874f0fc2361401d8249016e2fe41478015007200dc04081b310a63f8c1a4831f101a033c1c381851d3e03344528c80836700ec049806d00d601bc03881b3063e0ce47f184c0836701841b180930106199483587e50a5216f43d885c704660a3c3f4874f0e520e1c1278185080200dc01e842f0832200a041c03b00c2024c1b18233002a093483587e50fc21fa43948d850e9e232404088bb10ae3f8c1a4831f1026220c7f289c68077024c12480b717f2018414783630466178c00a868500760ccc17b81b30cda232434580810b8e22ec46085bd0d92075c29885e70106220c68f8d2108020c242da41b380c2024c17b801520d61f943948fdf1192020445d409381263f8c0b54093802a024c41588c9002a06cc443834705ee216a0d9c665063e018400a8ee905460a9c3a6885a8127024c0d9834b063e072403085e3046e3b740e982a71dd2199443541d380c208dc2f187f710ae19942c7884e8393220c17b8846836720a404982f71035024e18f80610bc60d341a4881f046e3b7440e4061816e006e41882f3107d005e1b48218802b024c2df81ed016e07e400a824b002e14dc0d98211114e20e441183410cca178c744836b10c5005e00a81f9012602dc00b882f103220f40eb80b7103220bc348803700761fcc1aa833e802f07e400a8017104e206c0e48e710f9e35e46f8881c802f00540f680170422360c3e78d791be221a200bc06d00d601bc0388a930466178c049868500da01ac03780711ce21e143eb879f002e028c20b85430981005e73887cf1af237c43eb8729012608cc2df825103ae211200ac1f90126105405b801503b2005c0e98818802f07e40498415002a07642df85e3002e209c4408233065e086a00bc1f9012607642df864d002e207c1938e74802f19343ee8017068a200200bc64d0fba39c43e78d791be2217a00ac061002e005400d81b3200907e601c803b03f208c410e83471b1d08760fc803d1d42024c2df80b7043a096441988810bc60d8c3268e890ce2217a12cc03d1d42024c2df80b71cd2086441e89431061087618f8fe283f3024c2df81ed03f208741258259064e3b8212cc5cb04b20c7c658823d066e211a12cc1ed049608742f181f9012616fc7448665049b19c4435424b8c9a1944108421d812602dc272883a83f302dc7364093812639bc42482e910c1024e04980b7007600f40fc87331cde20d4449882106c619342dc8fe3063e0d1c770887c843308dc2c940938126076410c8e6f10f908662e0832f046a165410c421b86d2184210cc0b7006e00f441a8e6920b618442f0883683a720f441988310c9a41b2049c1ed0126212c17488628127024c737884881270d042e080b71cde226441a81d30bc6131c0498f628423212c0d9885283f317242e5882083db1384277880a824f19c419390668227010c09340b7822608640f681f9016e138443241f985e608620fac2f310d107261a187f0816f044c0fc80b703920bdc6f2881a839307d405b8fe3069a07220fac0b71bca20aa05bc0b7119209240fa82f7034e216a0fac0b703ea076442d41f5816e0bdc46440b783ea084410c82f7016d086608981f9914e22d42718812816f14a408980b703f2229c42b86531fc60d2418f8883046a22d422e886b0ce21d020fcc1f905e621820fcc1f904623cca108c08103ea39bc44941f5842207d42768812842307d417984df10c907e6179884483eb044c45381ed85e6218a0edc0d91191044e0ed811305e62192089cfbb03b6044c27280d883b7044c45a84e71025044e0898e6f1131044e0898e6f0366224a089ce6f0c8e14a405b866503a612e426381db0f9e37947dd8821113a360c089884883b7222c05b86851af21dbc447809308be382435286d505c6) (ReplayFast.packedGroup 6 0x160c2c0807e8c9f1724327437d8b4616a4304437786fa34d41bb8d388d730bec38384548d6f0a4c752802c8d6b32440bc8d068d6733d46ad46b184ba3d72240c6310901098613089508d5b19bc33889088d5742b47a746a983ba07e234ed0c915b11a5e860896c8d0f2abc4f887bf14fd0c86153832120c1150e51282f716410c8e2e083228987130c2a1437f86fe345233fc23b0059094e7df905d0b52094c7f4426782ca099c0ef82ce8c1f1934307467b880e1e048414675a02a06c474b4117822a045c016829d1d2519ce2d085a70c1515de7ae80b101221122223c2f3148d09b6223826d04e231da223c57718f509be2238ce504de32aa210c0050842106c5b145578aae2d2a13bc36104ed199e024804f08950a6e14c829b00fd0a7614e829f00fd06f60de830b03711956342866d1cb6386a329c3611475193e78686088c8f1724834461985520a9c4fd46119b0e0bba303c42d081640e22eec67b0d65174649d82f312090dee1c2837a8b9b3d747d781be8b5b19147444599819a070a2a8c50b0aa111ce2dc84728ac317ac2b04431826a10c2244c0e509110c462f58e0282030c44080459780fe0b0c18a42559ece09521dbc627076d165646d82f311a9164e287844b094606fa2bac57519f50b7669c82dd19f915f61fb83d885f7021c17d457784de326213acc9b04ea325a2bac2bf1a5515ae317862d04ab09546ce456599ee05dc68943798aca15ac27784e915bd0d966b283791a8504b6096857515620d945404575825a27ca2b8c363136d07ae12f8d9f00ea07aa1bfc37f1a310e662b88399126a13fc4a7457192aa257c27c893e8adf2bec2b784fd09f62bb22b7caf309fe2c822b6c2f314d11526039857b1afd0fb60f283ec89e715b42a484f302f633422b6c54909e6336229fc53f0ada321c0c58cd08adb05e40bb8c7e8a7305dc29c44898e6a3c8220bc41714a229121f3c3e70912337a1f3c18107cd15ae2b28ae309c62bd22b2c931127a138449a455b81a2037465b455989e2139c53745558c461de206ac0d501ae34fa041c0831a35103e0d0840e807300e432d8350807300e41a8455186de153e35886b50c663b121efc43507bd060e57b8407167105fe0c1817f190912260c38cf087cf063468d437b86f634e2049c0931f1a0f9c2444549831a13cc0bb8d068a87409c46b833b123909562eb82550b6914fe0c08171030a31f229cc18b031a322a233c4671cf20e0468b453799d611d469d453584b6401a294c31906a513ce0c0818702e2334a04ec40d0139136e1578fea831f05ec0c78c868967061c25944c3864a0cf419c898a8737167c2d58426866705ac46e833311f90cbe14a832f073513060a88efc87cf024c1f38f8c866f0cdc48e439f845e0e7a055c0a901563ea2163c2c704c50976129825d0b6912fe04680f502d112ce0c28171191512ae7d480ae894f175c216449b89360de41c28d1c893734dc1bd8d1487db197c78e439b805a0a4c1cd43e787da0f9c6b3448d829a3dda244cd6f07c235aa207c44b07ee103a243c5a30ab1103e2fa844901a7112c20783da8127036c0e1870f0e221b3c069809287270e4c016439f80920e7a195c0f10655121611582cc88fb135427944778456069a239ce710c9a1e72233c28d06fe39e2229c04f07ea01fa226c0f110a9111e1368271194d11062e48e0e885f00d4740432b85ba1bf20bac7b502ea1bdc0c88703065603e2215c2c915e50a0614082270409074e1f1843503a5106665b84371a79105e5228439086a331a197c3a900590bfe2ee8f30846b0cbc11a85c10ce60bfa208c34b0d3510162e086a887e704e407682bd021d0f96279878d0f121d5c38083a1001a057a1efc3e31ee504fe1118031027e3c2a1e9c5ab0b4a111a0d9c2a7064219440d943c58c3616621e1c67712290eee11481ce84a3056c12843b78b3e1a521d2c3ef09890e7e071807e873313ec27e8932872f257c48b839586ce242a001c003039d007600e8f6b02d10d3646c899d069a138c4cb434984620abc1a48fb6869b0d347dd89a4869b0d344ce43758ca20cac585403b865200ea1b5cd25057e33b2181c23706d20c0a1a6c4e911b10d16320848106870e74002434182fe324a19fccef057e349a196c657054e1132191c33b046a1cf218ac22d034d0c1e06b817285f703c40af42f186de1aaa177c3691d950bb611581f885cb1a1c20242e386de17a428586b485b707140e3807e81831f046ef8dda802b005406042d9802a376216bc0150d8d0b5600a8e2885a7005475c42d1802a4282167c0151d690b2e00a83d28587005445e42ad802a119a080c01502010a9600a8dee852b00541cc4293802a37ca144c0151b4100b600a802c80ff005403f412d937a0dac1b48a3c819f1a3479740198bd6141c0678dff018a16cc144828b08960a6414d83c90032071409681bc850f14a432a82a50f7509ae09c812283eb10e42288d7d1ef500ce01981f481a7011c069405182a2014212cc6830f0909463378306819f143c067424f8b72250a126c5e30c31092e2048560821704d40854071855e01c210ec33b15ad032e06590b884371714333421984623a8a108c2311d3107e611882ce83eb0a9c15641ed8b92165a0edc683209507661ac86ac83af00541ff822f1c85042e076810a81a7036c06941d3826a)) (q (ReplayFast.packedGroup 6 0x2b1c19285c2816b018412580b509c613b41ae90810fc2361435f86210572056a05ac4ff0bc20ae435f8621064a0d7484087e50fc237846c286cd0c3a02d42018ac084971c8c271842a82b71e0c7e08a4680c3056c0308b2516110186125806082b7056c177825109c6150a128c5e10601056e128815b09c60b820adca15143a17840ad42e194560bcc4fd425184a2138c190866f06ba0b84840432185ee2bca128c2a704a20c1617b8b0e86072c3c1798a5880c3288c58e8b1315ca0ca4030430182b62bfa177cadd09c62b9a170c3210fc10a362958654846b3eec009415b82b6101c27e8234849b19943388a648497138c0abcfff145d02d650e87451329018633483048027004c0ab8061049a004c05a9055151a139c55440b580c2093455989cd049a004c0308aa10a122aa405a84e7051a2a3205acaa909f6117c2f1866f0a1214c42f883630e8e1f943f1872f0ee6139c54684090496357c70180b5077a276c24a898b0972175c253851f034206546248d1104aa05ec6a5424d8026055c126416f82de0d04041424d8026018412642ab8bd61e8c7ba863a849b093482a8293a026139c34e425186ba0942146c3111afe1102126c55720261c9411b815b0bc61a1c335858e80c3004c03081578a121af4093c5ef1bee1474207908c80c31c1c009812700c214240ab900909d213c4544415782ae093470c815909d20cf44e48aa71546178c32285b91d1109360ab824d09e215c2126c33d09d227245448aa70bc616b2093c013049a13a405b84ef024e2962126c509051a402427484f104990a36198828d09d2386414885b9049e005c4dc428d866213a414689b905e61c7a146c2370bc6005c76e85bf148d0766322868082db13a44f6415986c605b20abc6650cde2a7a030c4e909de2a52009c0130a161af484d8df70bde01840ac81570307299c1798b2a82af0d5c192818303b20c9411b815705e61b720abcaf90b2229fa030c0610e4213a438b40618a161af479e862f0bde426c2f4868d09d2018451d82f3154d0186215806105e613c452385c9214a1ecc04a8f0f082d01864f48a6d0b222cda009c01300c2055c3898b2e82af0564809815b1c66055c57785e1080e08d6192861b0cba0c020abce330da50186030870909d22a74548866f09fe178419e8157154d018627485bb09d201820edc2e115d9018621587190bda076c15c835d21021fa43a787e10d86361427f83310e7e08d42778e7109e205c41c3828d049a42cc2b380c1052215e403042918ada2cca126c4470079076e19886190cde376c3f0835d03661b0c2c38dc11455018638e8b0c8027004c03081598dfa2aba030c01300c227d45978afd167e1b7c0ad87871c4a1eac541406182b2056c71981db15de2794203824d064a01820edc66f03b61b7c36287e706ba42020edc9d9064a1d420acce33164627ac192866f05de1f846c282371b8629ba009c0130e1213a44e28a9d15222a9c33784ff067a055e32286a10fc21b0c2788a890fc61e5443f8f631ce213bc2e08aa3152a07244c4401389d2004c2dd403b881a0a4a009c4e906621c6c2f0801313c62c8411b8369002e101427786450cca1a8c2df85b913362bfc01d87c3158e2c7c6c583be802713fc27784f11bb6004c4e887e113d21bc44ee86c3218a087475689e680270cc418181710bc213fc33782ef0fca08dc1b487e11b0a18740ed90970556187c3f4874f0d861f8c3b9815702b20e042778017080a39c42c6838f002628744ca838700aa0a3482f856701822c32009c66f09fe0da4181815902ae0bbc3f087e30ee61fa43a78d85212e187c1558171071e18543ca87e50f4e0e041c38497043e0a441df80131b16427c6e28867133d004e0be888d1122004a1dfca1110a228ac4bc81c98b9e3a2c0f081c8871f2ccc45888b3070e125c17c82910027004c1df84bd0929004e365805f00261d6c1e083a7071d1c6e1988ae713ae1ca400b840506f216e438d4729836613a450b4727a17e2c6a32bc689054e195c7714725937e0bcc4f845ad8b7e16b2275c4eb15b51c8e8658ae08ddb1994831430386d20c0a0ecc9bf13d6276437681d88dbb29bc52a845f02b61b720c1caf703062ce44f7845f02b613e4761472189d22c8238fc4e913d11c76566899f1452362c598471b820e26446c58af08e332c8438bc2f314c51c568668b048e272bf45598b3f0dbe1e1c712903a8e1313a4555470789d216ee2dd8b3c8dfb0bcc51f46f1836626c2376ce270dbf13e4366430588be056c27c83050d9907262eb81c88dbb13e48144103822a040a36ac7e50fc21fa43948de10e9e0e1c325858d13a9118e2318ea480170344005448f9aaa34042478d568da70c941e2432188b60c82368c5670181192e0b884dc860b0a9c325868906091b360ad898e868b18bc1a246c98c9a1e6c55246ab8b72193474445b58166367480685c90122109a209c02b0b8a078c2da85cf0825184620387808687171c3458535015a096c7a880910d560d0c21345f3848241ea1a0c18906810c8632b832087030da430887b6840308042f9430186ba0c04353404d9b9a0364026829a86070c0c840437f87020dfa181cd8706051b1e68781711a3518f62498d508b4316842d386048c7716bc224438187020e1469943458c4e18f431d834487db01cc1f684528d83) (q (ReplayFast.packedGroup 6 0x29720abca2105e627e207fc36301fe35ec8314061833e07ca01fc0151f7600541018013007e0184126803b09c609446cc8f3b0c56094c11a84071fe61a140ab8a1f166a139c3f28a0d0c8607b44d7822f1fdd055e22f8ff30d0a09940ab81ed045e0c741ab90830fc20bdc52e82871629099627382e91485094e50a82e9149d0946271899905ee25da126c5bb09c6092e51182e914c108d650d82e914ad08be7d7827d12b9080e35f801481b303640c28171191103666828179191d01861a5823d0baa35dc35f8e1d1d8e10440d8819701b2099414f806081b33bdc13e8524807f00540098f090026005435f820301b200fc0e385c70bd6421c5098604807f004c00a86bf01b2004c00a82030d7e14242e385eb1f76421c3028525007e407411783ff05a1080e35f834b1c3a3b1c2088f5f032e00fc03041f38336112200ac0d3002a078e284801306de1af47b640d3802600540ed80d30a12199c0f18293035f14247f641838a56177c17240d383b60054284801303e61c1c0d7866703c60364069818309d2092a0c1c33d20d617643f08e230699034e2f585090a5e24bc2e28f370b0616046de8183203a0e7c06940d98a12031406c8dff089636cc2d041f38026076c11880150a121c1c33381e3046a01640628dcd01b241547f38dff0896180c0f9831f054a0ef410181cb1f4213a41268251043a1f5c3d3907305e629aa128ca6d166e09dc599424d89e2263211ac013002a076c38384e90a12199c0f18235049719844f44235835e176410dc97f05e626820f1d01505b217ac347823d068e40542e58de704cd076e0ed89fe83c300ac1ed41db89d200ee01d82e0835f19bc12641838892369c4f04015802600540b7c36f02b7142c35e8df682af16a41238f171e9e429205bcfd108d102d62e4842c81473a5c33a9015032e148a038c1711a1d00ee17b84a8802b004c05a803b016e155c7198071002a060c20382af08be376c3f087e91bc21d3c26e864b02aa05ec7f780a30e4a03fe1b18e10814726ac1798982802b38cc1578aef1326117c05180151fde05540838a550f421f846f084dd0802255a051c33908be158c4ec8e6706c608cc14786d480e338cc74b8675202a0d5c1b68197035205542b186a70fc23784038840709ba117c0c140719c663a5c1ab85630d4e1f846f0901502aa2bbc52a845f014613742eb840100e2061c0c68cdd0a3e3c0421340b789d200ee01d901280e30d1c67f82df00e20894697403b8b76004c05a80ff085600ec05b867114c502de07f8013016a10ac01d85e113362c84322906506c2298a01dcddb0fc21b0c277803b132a02dc748403b855e19bc6ed87e10d860cf473887e30f2a1a3c278803b0bb2087445b89e9159e2ccc00a824100b23fbc2f6895702ce104c14a403b904a0d344d0898d0436173c1d986451d16078c01d842681ff02d40098e970faa0d5c1b6833d01fe17840ab8a63163e19c43554157867a376c3f086c31ce20a4207fcae713ae2bc42f185b90c9a03fa05ac9ff002613a40ad80b502d6268a05ac15b02de055c0ed85e1035e25e451285c109fe02d20d7c5e10ca206bc6ed899b164217043328a6306c23a220d7c6510fc21b0c74882f71341056e0ad833d066a28b20adc15b02df28b41748a6e82b7056c0ed8157047a07841b682970bda38c456882d5035e06540b7871883c3105412482350fc61f843ca86c31ce213bc0f08a27144a28ac50e866f0c8a0efa0f0c4ef04960c1411e85cf076607842148165056e097c18d41e18b9e37f40f0829505ee22da125c2f7166508d66ed8b2120de278a0edc321142d05be27f849a82b713c456782f7142103fe3378e88816b3d8c51540a388be399c27d8611020d004e009803702b601ae0358037002608d412981db016a004c01b806b046a094c05181db150e139c54e40b5955602d454d84df151d02d65558f510169028e01b801304a601ac11a850903b63eec0b785f901fe15dc12880a3194a13ec125416f8b8e05ba129c6bf002503fe07f8a8884a3262426f8986846b08d454f86bf0e8a0bdc50342358baa1afc3a28dbf04a208d42718a9a846b17546df803f0a1217543a28dbf0f2e1a2c72c82530bd613ec3d18a7b1aea329411a841d1ad9094650482f7154d08d654582f7140501ae01b801300d6056e0ad86bb2136171c7dd816fa10e396401f8a1282b71aec28485f50aaa1aba035c037002605bc35f806b02b6076c27384ea82b71afc050868b04a601ac27185d51b7e056c035416f802600dc03584e3002600dc0358fbb02de1c520edc621069e1a6a0b7c32509f60f12035c5bb02de11b428485c70d7e421c72c8667045e076c01f82a1018a37fc225806b07960b6c84641db8d7e171c72c8567210e1d1414b85430cde0c941ae832d145626c432484bb0d0208dc2f186a30f8505be7dd830280c3213477b816e807f09f42964037802600dc030823504a2004c0308235007e138c01f8a990d7e076c31082f7140900fe54e8a910d1613fc54a845b0b8e1afc177869b1b320edc55381ed154612ec3318a970bce00fa177c4ed151109468188a9a849713b454a41db89ce03fe2718a84816b139c54740618026018401bc50b006e03fa030c013046a018405a8231118e42c45698b1302b7139c56240b580c202d438a81db0d7e1d1431084e31336) (ReplayFast.packedGroup 6 0x14c38587011a16036c781852305f603e465b850b036e34e41b385ba819b03540bc8085083e3bb405340cb9a1600e609981c102860dec06582b9035a06a465b8cfd0b321c2c37a846705d20c2c662826b007233ac075811c81970dec0e084670616050c09981ad035206c465b8cfd1a8603342cc870b0e1a1bd4375810b19d6032c2f7814b1f7204a429084330876122c26084cf07ba34f20a5c1b10bde0dc40d48cfd06160b7c6968f150419032e724837304d2032c25f8c9e80473f4c0114133838206040b88d0b030e34d40c28c9f06f60c2c25f407981b634fa011c49905c1001e69f80790296054c0a7813301ca3504675847107de156c0188cfd000e0c1469180230dd21bbc37986f51c161dfc1d282f51989008e21883f3057234d46cf825f00450c160768479057e42d2089c13501da044c086820f0dde1bcc14484530eb21dfc6a28d3b074e15cc727408d811a3ec474b816884bb172420485eb1cfa0c1412e8f4e845f08bc035433187fe3ac403f429385261ed2188c04b158501ae03580d285770aec1888ac906623c245074331924a0ca615c801486232b1c274892485cb065c80a42bb80262492127cfbb1e66429432c81ed0b3a18342f38f8707fa00942c280751b3906be7dd85c70d163ccc34d90a50cb20ca40f64117802a142c15d8f0904c9033e35683c312a901ae00a834900d5018603084090bd63eec0678117139a0b944ba411780c2045c4ef89c8822f17ac20482e513be25ca067c249035d018620480b500c2142420483810bd6172434686bd066a36f2030cfbb05fa38640d78249019e093c030801311ce238447888eb09f60c9c1ae87310fa10186118850908120e04061844107520c442e48da90ac202d42f5866708c2131c84c8ea700c2045c02284b0849f005447088f111d6093c47140cf8a12199c17e8e19081227ac4f389730c9a1ea425380a911d20ea400a8331002608c41618461019e26e458589ec847f08fc33f412f81a210dc09743818bd611221b1c91f06b224521a7c2a5079e00b21a6c35d0ca50d2e1938016868b23ec17988f284a7259c488891b127616444a841f586a207d41a94005800a094a101c00504050aae00282aa868300146c94339800a16d212ec00504b90cd600286b084ab001412a432d800a402a067c005019d01460028050865300143a542cf800a0b3a04cc00501310c960028fcc812b001404a4321800a3efa108c00504210c160028f6681ef001407b4301800a3b3a080c00502010bbe00287ca85cb00146ea42e1800a190216cd0d312910b1e1b18f2c857b240c179892c850b1994338891084e7168c2d4860484cb141c06941f78bc207ba0fac5cb04720a5c163862483df294c7a18a6a83d3242c27d890882af0d7448041399a8e10e465c40dfa02a136a06ec3ed1df1003e20f800e8143024413240458ad602ba007c0d703e90016002800e8023391422c4005800a0e741cd400f801e16942cf80450a36004430240458c4e3cec16c40118022003e0078005073a0e6c02280a117161082050c52f0a62226c44b856911290116024804f07a600141ce839b050a31a45c4841b03ee2222007c6271e760b842988533001e2ab426382bc801f0114002839d07360b842d285ab0a5e167c298800f17e22fac5f4841b0c0a14542228bef086a2aec55c85691579003e0228005073a0e6c17085a50b3e003c06e8523057a11b426384d1099e1af43048dc9053637ac0508421083614d406f40a18b5616942228005073a2e641cd852f0a620284634813917fd028600282e50ed21d5c1d080a10716318209cc53b1dca2b52050c0a1000a0e74297813918be3a3471f8aca827300141c5815720a630042b784350ad207a206ec0450b4a167c17085150c090116002839d07360b8401a85a50b56167c73583ff0c16037435e894b0a2a0284107822904e62fac5f78bdf07d2106c17280450ed21d7c367813903de11145f4838b086a3e6427d8ab684e70b842988005073a0e6c2998273155a0b56263892284e70b841ff894b0452083c73580dd000a00d416a82730aa60b943b481430d9d0af6002839d05790b9620d845885c300141ce839b05b318d41a2892285ab00141f083e918b503760078beb01ba2f82168c5071ead0af61cd89228577141c009401f803e019408d420980fe0f34104428580d20a1209cc14302722eb214fc231022a0e4c742429584623ce2149ced10861094e2fd85fe83d30f8c1e38e8f08ad008e01181e883b714e4641817919a505fe6d483d882af0fa481f8458802b00540ed825302fe055a148c36d048238ba143c5070a3909f667681771a1906260c4817b031a335a13bc23d1d290626687817719e105fe263851c8107020c0bf8c930312337a0c0cceb0302345a133c5a31cc1081e2af820683b71afc0ed42658846405a131c1f31d4d094e283801484a338c474a8e2e825b19943388250825704ac0968f1105e627020f9c6230c5212c2055c429052a02aa0abc03b09c607cc0ab42518cda29e2126c24d14b213a452f424d89de40aa0c7c4b3031e1ad211acd0902ee336a01fcdfb007d000e0018262844b08946dd8dca82d705ac4bd4159857a0aec670412b86ba056201fce63023a3b640954015802a00fc1718012845f15440094015807e1aec00a420382963c9a0f9c2e905ee)))) (q (q (ReplayFast.packedGroup 6 0xca125c24b09c63d6211fc50f1fd9044e0898911046b044c17b88f2846723dc17b89488453117c27d828c807f058c01f420d9c2a08d2104c5f107a102fe28280be83b319940ec87c50f8636143618d790f9213543524121898e0b6205fc3d5017d007600e8120840f007419841c9803a0722100c01d047d07ee00e834e83e7007414f41e1803a0822055c01d0155075e00e82da83ab007436041b7803a1ada0d7c01d053506b600e829c832300742cb4187803a0cba00cc01d003105d600e81d682030074169407f803a408a034c01d059d019e00e82c280cb00741564063803a0402027c01d054900b600e802c8097007403f404984ee3c5a00fc50b04c9007600f801d035a061c34881d5009e012c28c851b095e034a00fc1d5022e06b40c3869103aa013c024844b082e034c18884c706f100760c881ad030e1a440ea806500c60124025806700d2005408b80d302ea007c00e81bd043106b628581d5009e012428886bd089637dc01bc36f006d061e0c381d5214e00520c8c1d50096012408b81b8830f21cc17988ca83070b7c69841818466060a0bac4c70621052e2f08322828f170400b88ec826717dc7538483095a197c03940bf8cfa17c46f48ebf208e08a41ff84cd017e01fa089c2f305d2044a097c45d0cad049e35e850d0a26049a094ca4909ca29b2090c23105860b8208ec90b09ca240a089cdd1146a044c25a88fb0d2a196c70b4113945623ec27486bf1469035625781f308c2422c74240cd8bce032e35f81ae816f19e434940a782e21cea04fc623090101e600a88ec80d70fe4103855f03c1001e0038079028e350201cceaf069a16ea003c079000e050c68b40078072342c03c8057000e33f428b8d3f1a8613540cd819d196e34e4281843908aa1a7c37086e70e061d24280848b00d6022e1ca80f88073001c67e80390326345a03cc08b1a2e032c0458d17026601e46a0800719fa34fc29180db00a6127c388876b013e10cc0da84191d0e34ec20d83e908b1027e0458d17026634fc029870b1c92036c291800719fa11540da8cb6811701e46a0800719fa145c69f8d430116131c2518d3d086a064c0cd819d0b2605246858ceb09aa05dc49a408b80f2350428b8d431a7e001c67e81931a1613540458ceb02ee03bc0cd8cb70ab6021c21c81fb0171022e0038f5719f901e625c851d000e33f403c82d119d501e603c878b1a16022c003819319f9022e25c852680f30414375870d0116345c0c080790385022e0038cfd0972067c28e405b8026034c7a28014800f027c69f805b0a3a001c0d1855a800f047402d8d410a3a001c675808b1a7e0fbc68580a708da0a1c05b80cd193e05e4008c08500210336236814f01ca047c052874504fd02de20a841f0912327a053c3ef039a342a045cd3f07de342c0458c9f01aa05e4042841f00230044053408b892234f4245814f1a1603940d18cb70ab6022c20a841b0166048469d408b892234f424583ef0276053c021800b08663a1c69d846f01160a246a28223006a0fbc05b408b80fa083c1eb8389085d016e0038ceb029e047468580f11a7e145c6a184d5019a327c07281131a7a0fdc16b812900b6122c097808b1ee904be68584d5196e156c28186b90d3e01aa045c3f71b5e022c255847b0fdd04a60728d3f086610e465b808b1eea3d745a881a1047208046dc8e771f51016e07885010f221e4c37c876b0dca049402d805708aa114465b84151ee9044e07883e3086a124c28087910f261be43b5812f024a32dc02b8f8f1ee9001e08e8d0b1a7e001c2388d410a2e350c0898d3d086a124c28086ff0f69044e08e8d0b000e11c46a085171a8613540a981050a6e11b40bb8ef9115210546cc87ef09161ed40c886f705721c0c3aa80f909ea0bf40ba83511a69001e08e8d0b02ee04d40788d3f021a1ba43778e490db604a46a0851d07de050424584911a7a052c69d841b060e327c07281a30ab6001c089414b9c0e3a1c65b855b08661152094c135023a342c0788177021a1bcc3c786e90e0234fc0a985171a86135472e847d019a0bec2458493082a106c64f8cb71a7a3b3469d80e50243114c2a480dc823b34fc08e8d3b032a32dc2ad8121029633ac09481991a8614740e98d3d1d0e131c1bc8d991151052e08e814b1a75048608e8d3b024233ac0a5cf0112b9048669f8195196e048408e8d3b186204d4076814b193e03947d88f81000e108c21281990892112c28e85a907ea0e4422983010916131c14988a903ca0afc6914121832a11b47ed8ceb08e2350428b8d43023a34ec69f8cb70ab6074c69e8ef9082a047469d846d1fb633ac2388d4107f6145c1c8812109163e947bc412188da3f6c67584711a82145c6a18cb71a7e10e43da86fb0ed6113a08ec39d024214dc0ca8d3f025204741f48cb70ab63dc2094c195196e10e4094414b831611ac7ce4121824204a60cc8d4282433f6c2368d3f023a0fa40ca8cb70ab610e47b8411d882a10747c08c9e813f149c68b80cb1a2e04cc69f852309ee036c0aa8f03023a136426b809f024232da04fc0db0e763c0c33b848b01e204dc029870d0ea61c2c3808e49097230bc6158f65010e027c22a8d3d092a05742f2823708660fdc74383d70eea1dc41548d3b0712166c3dd841b07d214f41d141218a4604840db82dc823b345c09b81331a7e) (q (ReplayFast.packedGroup 6 0x400383e70002346c13b80391a02001c67881350062010c7c68d530002346c13b80391a02001c678813507c60fc46a88d590012070c38586f50f6a331424580468013000400383e68003145c6ab8d53007234040038cf100021ba437a87b5092635441fb80091aae00e4680800719e21ba437a8cc50e02075c107800d1a1e135417d80f919760d640d08d4c801b1ba472486ef007234040038cf1026a00c40218195032e32ec6a680d1017a382c138826b1a69002601c8d01000e33c400086e90dea1ed424585170312004c0cb800e800300e4680800719e203b409a8011038e054c0038cf108ea353c1fd804b0002005410384850c1900060a981c7000e33c423a8d4f07f6012c23685171aae354c01c8d01021600040ca8cbb01a20e0c0e98ca11aa23ec445481e51a5100060a981c7000e33c423a8d4f07f6012c107846d0a2e355c6a980391a0203b409a8c431a1e02dc65080011aa23be44548391084a108c12e8f3702fd00061f180bb086a124c0068009000100460868329021d003e178805a800f354c01a800f1a1e0044064802701d2001c0708cbb01ca3284017801f1aaa0fbc010843300ee10dc6a883d7005601d40148df50c2e09a41028d308053009c00880e51942003c687805f0dc1008601c8d0101e2115437186f91fa23cd411082131aa235646d98d308023004400fc0270a2e355c0078d0f09aa00e468080f1006a007c236847b1a9e0fa420d822f07c9007e01a8027029e00e46808c431e422164028830300521a64029863d04fd00466aa83ef001e343c00f8ca102f2107c06b8010803f003c013801f023e1a64024800f004e3c84014851d1aaa343c01a850903460de465d84371aa23a1c64a8d4f20e211bc442401f804e1474007814f1ebe015c315823108fe046401084ab0b660c6c0d2801f0a163534020835d1659015e2368035004e14746aa83ef001e343c0a78c4300ae04641a080290042027c05783ad0072340428481cd07ae3eca02bc035004e147401c8d011aaa003c68782b90092004c0d2850904c235342488d511c5632546ac907104460caa024c0df055e012418d400f804e06646ab80f5004e3f6c85b8197032a257465d847b1a9e0fa4007808d194100d6013805700e200d485b80ef1fb500d602b8d4f00e235541f580391a02343c01a8d5708de113201ac0571a9e01c46aa83eb08de00d2038c4c7188601440138fdb1a1e015c6a7848b0072340424e84a11aae35441c58d5307be10d43af87910a01015e245802700723404143847b04be343c07885171aa6355c03884a11aa210d428087910f261d7c37c876b1f3204941c48057076a10547b44071850e310c23d805080bf1b640428d53083e035c77740358916009c01c8d01039a066468740279aa6009c293847b1a9e106c26384cf1a3609dc2368523006a0e241c58f971aa100d61f483a10ea61d9c22c40278a4e346c0a8828902a2346c0138d4f0982343c1fd8277007234047c580a6804f148c621805f1aa6106c1f48035073a346c13b81510072340409b80431886046c0288029004e3e0c0298d59012635447918221042e10dc038405f893a0142029c3f704ca2ab2023c0391a0236cc0c14039810e014c02380391a36053402f8f57026233c4075827702c101c665d8d35050234c2029c0531aaa11b407e80391a3609dc0298d5500be022c6a88d5307c602e40e187110ed6115a02fc047007212343634053807201c483f40478916022c01c8d1b00e2354c29280db0946131c6a8804707c6038c6788031027a014c71c805f082a1d8c0824053807201c429284cb029a083c02580391a36038c678813d00e214942518d51098e354c24580530d8e020c0d480e706ed014e1f1808b0072346c0298f230e1610543ae81059f36391c6a783890769038e03880390a4a131c2528c4300a102e601c81431a35022e01c843300e2355c6a98525086a0512043c0710a4200e6071808700e2355c0aa84d5011606240b1819d1a9a177401c408b80e2021c0aa8d5709aa022c6aa80b919e2058c0ce8d4d0bba3abc1cb40ef84623a1205cc4d5020a11c43c583030de604cc3c7841508f9021e0c98d0f011635540388d57033632ec0438f571a1e33c407781890f1613547d3408b80e2355c6a9819f0326343c26a819b033a08bc65d8d4d010e034421c850301721b84381808a833f01c46ab8d530946354421a84c7033a064c0cd85930292343c0c48f06828b0b9c6a84071833e01c209fccbb01a2354a071c1931a1d01c62838d1b04ee01c40718d510356343c0a281b5197604fc09e8292827f070c3858e4908aa10cc17340e3828a06ac68782d119e2346c09e814d04ee01c445281c31a521c2c3878e49027e35646a983ff045a3d9402583851976038c69a41458a0e3d5c6aa8d1b028a09dc0388cf10356343c0e182590e1901c668d81ab00e10a4e7ab8cf0851b0fbc6a9428982e23bf4687427781b6354a135c3f107de35640ba8d548267118409942658cfa134a12fc47b1fb50966375878a831b18cc162834082e7063466a415f8a6a174c056840d004a039c12d8e95000a0d0c2138dcf077102de26a817701de021406b841f02be1b5c0b940898b96134426781ad0c1100ce73887cf1b2a40f43eb879f0c9a0d6c2dc80b7046e177c2b482f904b211cc2a08089071a) (ReplayFast.packedGroup 6 0x4843f0803d08c200bc716896080ab0d7419381b321020d143f086c31ce2258402a8579026900ce07d8017802e144401980170d7a016c2f788ed024e094a019c0170a2209840198129002e1af401a83270002030402a856700b617bc17985e90a8a0754487890b038a049c22f8521120a12e427c82fe80b7142c00b4033802e00cc28882608067005c35e88ed0252092401a83270916142c09385ef04a60bcc04687fd0066243a00bcf5911da04b40378645006a184c332835b0dda02641a287e50f4e0c9c09987c3046e178c76e8017023a016c01bc6650c8a04a401a81c91d42015418183af0ace15e42c181d901da12e43e081d704c2141c28f4017806e00d419380170b7204a409e8261026e048449889452132015473f858303ad04f619380170b7216dc2458137126225142f58e0f00aa0eac2bc85091f0a380a09bcd8b00b504b601a832711da04b401a41358da2259a096c2370bc63b74488412982521af402841298b2a00d41938f590296051c2e8808ba0aa00da02dc327046e0d2c2f185b91dba022a01ac91b05e62402015c1c700b600ac09480e720a204b2015c1c500b6153c15a868f047a049476b831d00be18ac1518633056e00d410181bf026a0e6406180c5005a01ac0158cf705d20b0448a8909121608a448741358aea095c1b2405b8a9e016a069c0d312a104ce11b83690bc61a8a069c72101a504c615982b100ce0e440c3412f89d2291a096c267142609ca094c063023e0002081c2b3020504961728e9681bb114c0398db90af6037204bc3f90ab900de01b8096823f00dc1994119806e0b52088c0370d2d043e01b81f4821b00dc393410b806e404a083c03702d5041601b824c81fb00dc2ac40f9806e14a207bc03703a103ce01b831681df00dc0be40ed806e0a0a075c037020d039e01b831881c700dc49140df806e0d4a06dc0371355035e01b8af881a700dc59540d1806e26fa066c03714a9032e01b89f0819300dc52540c1806e0d4205dc6b308de11c467940ad806e0d1408883331dae0cda047c037015a096c0478528817300dc2614099854e1a0c3f187e10f7a1b0c2c4406f89c242ea030c061178605e45ac406182e20182031c03706a901860c28b5480bb17f43008098809b00dc05a817c808f018c023833b0b82013402e89111ec6176c2f0890f210a241202ec063008e01342838461098e0cec2e084e914da3d8c2ed81f6809b018c023804d09ee131c00a805d086613f40a580d51476042409685d9137241440c9851e80bb018c02384c7009a13dc230805d14a607bc33685d900c202ea02ec063008e13a4026c4f7098e018c19d85c10d3e242c27e8911120a191410e90851fda1f5c48781331206147c0c08ded029e0174476804d00dd011e01b869f008e034c0f44047806e1a7c02380d31211011e02385e30bc202e406088ed20aa2412060c0370d3e034a05cc69f023a01c601b80d2808f19bc19d85c11ec6011c04681291b8a38642b3891109d2294c060909f14d5018e01b80b91305017626583c9217a066c2574051806e01c2021c2011d290106660805d197e10ec6ae403b8bce012c2bf8050807308c474b8063202900de01c80370d7e010428b803b1e75010635f80370a16147201dc6231c0900e635f80370a16148a01bcfbb0196429c01d86bf01a236d434d831f006e138c1a280d700721044020835d019a2c4406488ec8073429c06880430071035e853803b006e138c11a40379f76429c35f803681a33eec85386bf01a200de01b823281a300ec26f90a70076138c1a282e91205032e01d90a71f76092a01ccfbb0d7e1a2c34d824f007207b2008c5230ce600442d0403b8d7e0a5401d40c992ce246c4a4852b0cda04ba030d05500c102fe252821080e3130c03840958372363404a40bd864e1914344858b1b36370205dc4f1148d02e646a84e912fd02de2748302815f0ac40ef81f8814f005408940978d2e025c27282bc812f42ec0be402381e6008c7ab409385621aa2032c06509590236046808b14e902365348fbb14b6138c486408b921a13a453440878a0a0f5405f844b095e066c28f408384da09d463c407d85da17ca03ac4c7098101c61a9800080df0d8c1b0815680d723b4163835f1229017e00a834480bb10e421a8cbc80af015c0bc81771909015e66b818b1919014e1cc837e80a306b483b404983b63dfc27940478b7a183a021c6bf1b3100e606581f1012e057a01bc2950029008632f8020800b18a400240358c560632018c1e3006d00ae0158208800708ec001402f8b721b22014c2550659009e2e4842680430ec40ea854a803f3a5419c401182ea1472007c15906d5003603e84c90201002626380d4800f18b431b84b0800b18c423080f68003001400082771a350006002813f0002355401c8d01000e33c407681951a1e068c247806f04b21bda002c001000a001c4ae8188800b00046aa800719e2001423880011aaa00e4680800719e203b41468140800b00046aa80391a02001c67880ed008600240028f611aa5001601c8d01000e33c4076813500120434379877f000235542488d51091e122c621805d098a41c410f821507f234d4698843d00d609ec002400980023554003847119e1000601c8d01000e33c409a80011a3609dc006800903861c2c38686f50dd63314175810a801b))) (q (ReplayFast.packedGroup 6 0x4ac0224007802a000c0028eb30172076a002c5b30b62001c002800b001a071c001801700c6037c18682410032091400685a90b46071400e83150c110076025837d034e160448c401988ee0a8200bc00d002e001c00181db006601ea00bc0e51d29003600184f3001a001c2d4800301be018c1868245048e069c00b80b1011e07ac8598547090d005e001853e801b001c00285b30b62002e01c832500b604aa003c00300b6001c005800d04320052006c05b000e16cc2d8800306e600bc1218048801716cc2d88039002d001e18483730472037a002c5b30b5216c42d18003000a0834022851b002a00c40e382311d4e00a405a80e2800b1594001c021029e016c0388117002a00640728003015612247ba80b3007e002409280dd033a38c4095804101d5000e010814f00b601c40028117002a006407280230a36001c2d785a70816102420680a1003a007c01f812502922c1c001809704f1001e01080230a3610540a7805b00e2001400a8231022e00640728027000e045400684630202010c016823f1eba00240ce80e701f202e4005812b035e0942005cd491a9632e46a38d0d07de04e4005402d81ca005411884630086049405481ad026206dc7f081fd005a07fc00183730256191c0cd8db90082011c16482f309d20332023caf309d2035a003c021022e016c0388015003203940a78149014a001c09283250005008e010811700b601c400a801901ca053c28e801100fe131c2f68149014a04940014021822e147c02d8071098e01a200cc047002a063c16280610462008482e85c900b602d408b80310b4e147c26384cb0046006430381bb012a0dcc3ea80d900ee0264082828f05e6036a023c015004241740a78429016a045c01881c70b5e16cc2d3840b081a00140088067003a146c33e8db9160e05240f9810103ba073c01682272165006600c80148027112c2f58012808b09f40bd8172807b131c131400386e604ac001403180e200c40ad403781320432019ceaf017100be00b80b8803341440874017864a0dca007c111001e005c01c8594801f0064124800f1216011c2708906803300bc1798033001e006406984fb09c21e844a480ef0fca1f843d386c31ce2258470c909f1b8a24ec43389668033006401b402f85e6256a00cc017001e00e414280330032011c179803d0fc21b0c017403d93962cd401e89668033005c01c800f00aa17041428e01015a1f3c6bc906b166a23b41b6801909c224c201ec087127500be73889611c5a03ba007c05b1eb100060008035032e00bc1898f4d216e06640ca800f00723f52007c1c500be00540ad80351e9a03a4007833f00d617b40278299051607841cc402f806a3d3485b8e4d1d363f5402d801500d6003a000c19701d20004157807d1b6d00060cb815b005e00f428d8000807b064c0e2819901d23b6c583891305da114c7ed80051f7900b611683ba805711dc18a860c804303bc17980fd025e0322009c02100e5000e001802d1a2206ec0df80e1005605e465185cd0072004a015c02d1a0606ec0df80e1002e00e401585cd1a220bf40788ca3010a057438286f90072146c0738d630b66013409d82f3024500b60df81bb0382056c0018071002e01940158399018a01dc0678039007a03fc2ca400380a6005c02981bb037e01bc76d8b07006a08c40e280e100d2035401f8dfb210a38ac05e80c5018610fc2218453005a024c0ee802101be011400185d700e501be263808c80d302640454053837606fc07080390b9a039c2d185a9048e09040639021023206ec0df80e1018e0ad476d80f303f602f4071403b806a00e605380a30b960d1c01d8e930072049411e8db7202a1a3c0d481b102ca01bc03482190982002401880528077028c11e83471b6e405430185fd036201bc04484c10431006e2e5801b007500fe2638e85013e120c118803e804300842e281d500961534115860880ef23b403c816f02da23b403c809900f201dc0578361008d02be47680790e3e01e403b805500f223b432285c101821a7c00a8079013201c408482f3137501de34f88ed002a01e4347823d00ee172c80a8675068e05940d480af00d201c4004809880f3034417980ca80ef3a5c03c400d80ee0032036c26f00d903060198dec811f3f1c04740bd88ca040a03dc107023d008603d8020800b18dc0024031806201c2056c0331b81003e00782cd0689019618f8eaf0159016610581cb0cfa0b2c032404f80b2013c6ff40b783ae132c03840ab81ca0aaa04cc4ef016d023600b808b016e005c277808b821a138c085406f824a147a02dc15b0d7a14441718031002d015610d84e90b2900d600a8016806700d419e803d0066044c19d80a30b2900d619e8035006f42ec4ad4035863e00cc19e81130676165409286750a3e40540b380af02ca00b427284e102420a14057869f1d2e0d5c80a8155047a1a3c2e58069073200d422f867b0ba100d607b82bb075202aa019c33d002d00be0388017822200d401780170cca0d7430980bd054e0d141798327006619142e885e11ba63a243f287e30b7e16e43d38795057a02340378036802f00bc01e8f412136005a01ec6bd1eb100ce0458016805f005c0458129002e0a5c2f68035006625bc1ae893b00aa098402d8345005e159c859803c80b70dd4488402f8462256c2708df91292) (q (ReplayFast.packedGroup 4 0xc0cb800901d2002c00280070006016c01c8001055e086400c81a700560c3c2f6816702ca06640ca8031016e016414540018012000c031807b0001002e00485fd0006001c347805d0a3603a40028015024a05940cc81951e8e0abc10c8019034e0c3c145805900e100260028007000600540928195052201dc1578fb1034e0894036818b01050016002800301ea053c08d81950006064c01881c7001200fc2f58d5f0025001e02d8021000e145c0018153032a064c01a851b002202040e38031016e0e0403a802b0c6618fc25b857d00360142003c003004206640018021000e06547ed80f5032601c40b4809b07020352003c0030042064c01a8231022e06540388197038a071c5838edb1d4e244c01b80df1c6204ac05d88a908a6079c2c18fa0800b0664001c003000a08c40038030800b00ec00240079d5201a2002c007000a002c03180df01f21a3c157805b001a3b4c0728f7f003e0c840ce8025012206942f385c9000605fc01884af0a3600ac05b400d8016000c006851900ad003600380df00c60abc00280f90016000c0188fef033a06840e381c5003200f40718429016a027432783fd08160642005c0030a7e3d74003806301be045c0de851f0062126405f4007800613cc00280151d66016c00181c7122618e400382ef06e6) (ReplayFast.packedGroup 0 0xf0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22152 : (runProg 6 (evenMask 217) (s22152,get4 s22152 0) p22152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h78 h79 h91 h96 h104 h109 h112 h120 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22152 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3994 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z950,(R Z5326 u91 91),Z950,Z950⟩,⟨Z1871,Z6390,Z1871,Z1871⟩,(R u120 Z2900 120)⟩,⟨⟨Z175,Z4398,Z175,Z175⟩,⟨Z1161,(R (R Z5507 u91 91) u124 124),Z1161,Z1161⟩,⟨(R Z2183 u110 110),Z6736,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z4799 u78 78) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1470,Z5755,Z1470,Z1470⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z7256 u64 64),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3441⟩,⟨⟨(R u46 Z665 46),(R (R Z5099 u91 91) u124 124),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z6074,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,(R u120 Z2704 120),Z3735⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4142,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R Z5379 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u46 Z1942 46),Z6466,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u57 Z2929 57)⟩,⟨⟨Z242,(R Z4524 u109 109),Z242,Z242⟩,⟨(R Z1229 u96 96),Z5557,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2223,(R Z6847 u64 64),Z2223,Z2223⟩,(R Z3232 u64 64)⟩,⟨⟨Z493,(R Z4838 u78 78),Z493,Z493⟩,⟨(R u32 Z1501 32),(R (R Z5793 u109 109) u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z7503,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,Z3500⟩,⟨⟨(R u79 Z739 79),(R (R Z5169 u109 109) u124 124),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1734,Z6142,Z1734,Z1734⟩,(R u117 Z2740 117),Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4250,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5430 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2021,(R Z6566 u64 64),Z2021,Z2021⟩,(R u121 Z2945 121)⟩,⟨⟨(R u79 Z321 79),(R Z4698 u124 124),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u28 Z1304 28),(R Z5664 u109 109),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2266,Z7006,Z2266,Z2266⟩,Z3317⟩,⟨⟨(R u4 Z561 4),(R Z4859 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1518,Z5856,Z1518,Z1518⟩,⟨Z2582,(R Z7681 u64 64),Z2582,Z2582⟩,Z3593⟩,⟨⟨Z758,(R Z5221 u91 91),Z758,Z758⟩,⟨Z1776,Z6234,Z1776,Z1776⟩,(R u53 Z2762 53),Z3854⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4322 u91 91),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1124,(R Z5472 u91 91),Z1124,Z1124⟩,⟨(R u121 Z2112 121),Z6646,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z365 68),(R Z4768 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1352,(R Z5714 u124 124),Z1352,Z1352⟩,⟨(R u46 Z2354 46),Z7086,(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3384⟩,⟨⟨(R Z622 u15 15),(R (R Z4891 u78 78) u124 124),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨(R u32 Z1560 32),Z6002,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2659,(R Z7784 u104 104),Z2659,Z2659⟩,Z3647⟩,⟨⟨Z897,Z5275,Z897,Z897⟩,⟨(R u4 Z1822 4),Z6302,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2820 53),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4016 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u91 91),(R Z5332 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1900 117),Z6410,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 (R Z2908 u104 104) 120)⟩,⟨⟨(R u1 Z193 1),Z4472,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1179,(R Z5524 u109 109),Z1179,Z1179⟩,⟨(R Z2188 u110 110),Z6767,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z459,(R (R Z4804 u78 78) u91 91),Z459,Z459⟩,⟨Z1475,Z5760,Z1475,Z1475⟩,⟨(R u112 (R u79 Z2436 79) 112),Z7298,(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,Z3456⟩,⟨⟨Z669,(R Z5107 u109 109),Z669,Z669⟩,⟨Z1659,Z6094,Z1659,Z1659⟩,(R u53 Z2722 53),Z3742⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4178 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R Z5392 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6486,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u121 Z2933 121)⟩,⟨⟨Z264,(R Z4579 u124 124),Z264,Z264⟩,⟨(R u57 Z1248 57),(R Z5564 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,Z6889,Z2233,Z2233⟩,Z3237⟩,⟨⟨(R Z518 u15 15),(R Z4843 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1506,Z5809,Z1506,Z1506⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7530 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3531⟩,⟨⟨(R u79 Z743 79),Z5186,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1743,Z6162,Z1743,Z1743⟩,(R u117 Z2745 117),Z3792⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4266,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,(R (R Z5451 u91 91) u124 124),Z1076,Z1076⟩,⟨(R Z2027 u104 104),Z6592,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u57 Z2949 57)⟩,⟨⟨Z334,(R Z4722 u124 124),Z334,Z334⟩,⟨Z1332,Z5678,Z1332,Z1332⟩,⟨Z2270,(R (R Z7026 u64 64) u104 104),Z2270,Z2270⟩,Z3341⟩,⟨⟨(R u68 Z574 68),(R (R Z4865 u78 78) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1533,Z5868,Z1533,Z1533⟩,⟨Z2606,Z7736,Z2606,Z2606⟩,Z3613⟩,⟨⟨(R u1 Z814 1),(R Z5227 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1796,Z6246,Z1796,Z1796⟩,(R u120 (R u117 Z2782 117) 120),Z3861⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4346 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1129,(R (R Z5482 u91 91) u109 109),Z1129,Z1129⟩,⟨(R u121 Z2125 121),(R Z6666 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z377 68),(R (R Z4776 u78 78) u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5719,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u46 Z2358 46),Z7110,(R u46 Z2358 46),(R u46 Z2358 46)⟩,Z3412⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4896 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1568,Z6022,Z1568,Z1568⟩,⟨Z2668,Z7801,Z2668,Z2668⟩,Z3691⟩,⟨⟨Z911,(R (R Z5289 u109 109) u124 124),Z911,Z911⟩,⟨(R u4 Z1831 4),Z6322,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u120 (R u117 Z2834 117) 120),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4032 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),(R Z5355 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1913 117),(R Z6426 u104 104),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z208 65),(R Z4483 u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1190 32),(R Z5534 u109 109),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2198,Z6783,Z2198,Z2198⟩,Z3158⟩,⟨⟨Z466,(R (R (R Z4810 u78 78) u91 91) u124 124),Z466,Z466⟩,⟨Z1485,(R Z5766 u109 109),Z1485,Z1485⟩,⟨(R u79 Z2446 79),Z7367,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3472⟩,⟨⟨Z673,(R Z5140 u109 109),Z673,Z673⟩,⟨(R u65 Z1689 65),Z6106,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2726 53),Z3753⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4194 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,Z5407,Z1023,Z1023⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6492 u64 64),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z279 u78 78),(R Z4625 u109 109),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 Z1270 121),(R Z5585 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2238,(R Z6945 u64 64),Z2238,Z2238⟩,Z3259⟩,⟨⟨(R Z543 u91 91),(R Z4849 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1510,(R Z5823 u109 109),Z1510,Z1510⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7596 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3543⟩,⟨⟨(R u79 Z747 79),(R Z5200 u109 109),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1752,Z6194,Z1752,Z1752⟩,(R u117 Z2750 117),Z3803⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4284 u109 109),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1101,(R Z5455 u91 91),Z1101,Z1101⟩,⟨(R Z2052 u48 48),(R Z6606 u104 104),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z341 4),Z4732,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1337 u92 92),(R Z5685 u109 109),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u112 Z2281 112),Z7053,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3355⟩,⟨⟨(R u68 Z587 68),(R (R Z4873 u78 78) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5958,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2611,(R Z7753 u64 64),Z2611,Z2611⟩,Z3620⟩,⟨⟨Z864,(R Z5250 u109 109),Z864,Z864⟩,⟨Z1803,Z6266,Z1803,Z1803⟩,(R u117 Z2786 117),Z3874⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4362 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1137,(R (R Z5487 u91 91) u109 109),Z1137,Z1137⟩,⟨(R u46 Z2149 46),(R Z6686 u64 64),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u1 Z398 1),(R Z4783 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5726 u109 109),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u46 Z2368 46),(R Z7136 u64 64),(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3418⟩,⟨⟨(R u46 Z656 46),(R Z4903 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u79 Z1599 79),Z6038,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2680,(R (R Z7822 u64 64) u104 104),Z2680,Z2680⟩,Z3718⟩,⟨⟨Z916,(R Z5310 u124 124),Z916,Z916⟩,⟨(R u4 Z1837 4),Z6342,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2844 117),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4122,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z5368,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u46 Z1933 46),(R Z6446 u64 64),(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z218 65),(R Z4502 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u120 Z1215 120),(R Z5548 u124 124),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2219,Z6809,Z2219,Z2219⟩,(R Z3207 u110 110)⟩,⟨⟨(R Z487 u78 78),(R Z4821 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1497,Z5781,Z1497,Z1497⟩,⟨(R u112 Z2490 112),Z7450,(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3491⟩,⟨⟨(R u79 Z735 79),(R Z5154 u124 124),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u65 Z1703 65),Z6122,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2735 53),Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4214,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1053 117),Z5417,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1986,(R Z6546 u104 104),Z1986,Z1986⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z303 u15 15),Z4676,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1288,Z5657,Z1288,Z1288⟩,⟨Z2242,Z6992,Z2242,Z2242⟩,(R u120 Z3292 120)⟩,⟨⟨(R u28 (R u4 Z554 4) 28),(R Z4854 u78 78),(R u28 (R u4 Z554 4) 28),(R u28 (R u4 Z554 4) 28)⟩,⟨(R u32 Z1514 32),(R Z5830 u109 109),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2575,(R Z7659 u64 64),Z2575,Z2575⟩,Z3585⟩,⟨⟨(R u79 Z753 79),(R (R Z5214 u91 91) u109 109),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1762,Z6214,Z1762,Z1762⟩,(R u53 Z2758 53),Z3833⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4303 u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1114,(R (R Z5465 u91 91) u109 109),Z1114,Z1114⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6626 u64 64),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z351 4),(R Z4762 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u28 Z1342 28),(R Z5705 u124 124),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u46 Z2304 46),Z7072,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3373⟩,⟨⟨Z607,(R (R Z4878 u78 78) u109 109),Z607,Z607⟩,⟨(R u32 Z1554 32),Z5972,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2635,(R Z7768 u64 64),Z2635,Z2635⟩,Z3637⟩,⟨⟨Z885,Z5266,Z885,Z885⟩,⟨Z1814,Z6286,Z1814,Z1814⟩,Z2806,Z3878⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4367 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1153,(R (R Z5500 u91 91) u124 124),Z1153,Z1153⟩,⟨Z2176,Z6719,Z2176,Z2176⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z422 65),(R Z4794 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5750 u124 124),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2412,Z7147,Z2412,Z2412⟩,Z3425⟩,⟨⟨(R u46 Z661 46),(R Z5080 u109 109),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6054,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u120 Z2693 120),Z3726⟩,⟨⟨Z940,(R Z5317 u91 91),Z940,Z940⟩,⟨(R u68 Z1854 68),Z6366,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2848 117),(R Z3987 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4002 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z956,Z5328,Z956,Z956⟩,⟨(R u53 Z1874 53),Z6394,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u120 Z2903 120)⟩,⟨⟨(R u1 Z176 1),(R Z4410 u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1163,(R Z5508 u91 91),Z1163,Z1163⟩,⟨(R Z2184 u110 110),Z6738,(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z436,(R (R Z4801 u78 78) u91 91),Z436,Z436⟩,⟨Z1471,Z5756,Z1471,Z1471⟩,⟨(R (R Z2425 u15 15) u48 48),Z7262,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3443⟩,⟨⟨Z666,(R Z5100 u91 91),Z666,Z666⟩,⟨(R u32 Z1620 32),(R Z6078 u104 104),(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u120 Z2705 120),Z3737⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4150,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 (R u4 Z990 4) 28),Z5381,(R u28 (R u4 Z990 4) 28),(R u28 (R u4 Z990 4) 28)⟩,⟨Z1957,(R Z6470 u104 104),Z1957,Z1957⟩,(R u121 Z2930 121)⟩,⟨⟨Z248,(R Z4558 u109 109),Z248,Z248⟩,⟨Z1235,(R Z5560 u109 109),Z1235,Z1235⟩,⟨Z2224,Z6853,Z2224,Z2224⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z514 u15 15),(R Z4839 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1502 32),(R Z5794 u109 109),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u112 (R (R Z2504 u104 104) u110 110) 112),(R Z7511 u64 64),(R u112 (R (R Z2504 u104 104) u110 110) 112),(R u112 (R (R Z2504 u104 104) u110 110) 112)⟩,Z3505⟩,⟨⟨(R u79 Z740 79),(R Z5170 u109 109),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1735,(R Z6146 u104 104),Z1735,Z1735⟩,(R u117 Z2741 117),Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4252,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5444 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2022,(R Z6568 u64 64),Z2022,Z2022⟩,Z2946⟩,⟨⟨(R u79 Z322 79),(R Z4699 u124 124),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1305,Z5670,Z1305,Z1305⟩,⟨(R Z2267 u48 48),(R Z7008 u64 64),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3331⟩,⟨⟨(R u28 (R u4 Z563 4) 28),(R (R Z4860 u78 78) u109 109),(R u28 (R u4 Z563 4) 28),(R u28 (R u4 Z563 4) 28)⟩,⟨Z1519,(R Z5861 u124 124),Z1519,Z1519⟩,⟨Z2585,(R Z7686 u64 64),Z2585,Z2585⟩,Z3594⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z5223,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1782,Z6236,Z1782,Z1782⟩,(R u53 Z2763 53),Z3858⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4330 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1125,(R (R Z5473 u91 91) u109 109),Z1125,Z1125⟩,⟨(R u121 Z2117 121),(R Z6650 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u68 Z366 68),(R (R Z4769 u78 78) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1353,Z5715,Z1353,Z1353⟩,⟨(R u46 Z2355 46),Z7095,(R u46 Z2355 46),(R u46 Z2355 46)⟩,Z3385⟩,⟨⟨(R Z623 u15 15),(R Z4892 u78 78),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u32 Z1562 32),(R Z6006 u104 104),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2660,Z7788,Z2660,Z2660⟩,Z3651⟩,⟨⟨Z899,(R Z5277 u109 109),Z899,Z899⟩,⟨(R u4 Z1825 4),Z6310,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2821 53),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4018 u78 78) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u91 91),Z5339,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1903 117),Z6414,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u120 (R Z2909 u104 104) 120)⟩,⟨⟨(R u65 Z202 65),Z4478,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1181,(R Z5529 u124 124),Z1181,Z1181⟩,⟨Z2189,Z6769,Z2189,Z2189⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z461,(R (R (R Z4805 u78 78) u91 91) u109 109),Z461,Z461⟩,⟨Z1476,(R Z5762 u109 109),Z1476,Z1476⟩,⟨(R u112 (R u79 Z2437 79) 112),(R Z7342 u64 64),(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,Z3469⟩,⟨⟨(R u46 Z670 46),Z5113,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u1 Z1663 1),(R Z6098 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2723 53),Z3743⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4182,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R (R Z5394 u109 109) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1973 u104 104),(R Z6489 u64 64),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u121 Z2934 121)⟩,⟨⟨Z270,(R Z4590 u109 109),Z270,Z270⟩,⟨(R u57 Z1253 57),(R Z5565 u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2235,Z6892,Z2235,Z2235⟩,Z3244⟩,⟨⟨Z523,(R Z4844 u78 78),Z523,Z523⟩,⟨Z1507,(R Z5814 u124 124),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7565 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3538⟩,⟨⟨(R u79 Z744 79),(R Z5190 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1744,Z6170,Z1744,Z1744⟩,(R u117 Z2747 117),Z3797⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4274,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R Z5452 u91 91),Z1088,Z1088⟩,⟨(R Z2028 u104 104),Z6594,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z335 4),(R Z4724 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1334,(R Z5681 u109 109),Z1334,Z1334⟩,⟨(R u112 Z2273 112),(R Z7030 u64 64),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3351⟩,⟨⟨(R u68 Z577 68),(R Z4866 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1535,(R Z5872 u124 124),Z1535,Z1535⟩,⟨Z2607,Z7738,Z2607,Z2607⟩,Z3614⟩,⟨⟨(R u65 Z840 65),(R Z5232 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,Z6254,Z1797,Z1797⟩,(R u120 (R u117 Z2783 117) 120),Z3866⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4358 u91 91) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1132,(R (R Z5483 u91 91) u109 109),Z1132,Z1132⟩,⟨(R Z2131 u109 109),(R (R Z6670 u64 64) u104 104),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u57 Z3003 57)⟩,⟨⟨Z387,(R Z4778 u78 78),Z387,Z387⟩,⟨(R u28 Z1396 28),Z5720,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u46 Z2365 46),(R Z7117 u64 64),(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3413⟩,⟨⟨Z653,(R Z4897 u78 78),Z653,Z653⟩,⟨Z1571,(R Z6026 u64 64),Z1571,Z1571⟩,⟨Z2669,(R Z7806 u104 104),Z2669,Z2669⟩,Z3692⟩,⟨⟨Z913,(R Z5290 u109 109),Z913,Z913⟩,⟨(R u4 Z1833 4),(R Z6326 u104 104),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u120 (R u117 Z2835 117) 120),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4038 u78 78) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R Z5360 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1919 u109 109),Z6430,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z212 65),Z4490,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1196 32),Z5540,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2207,(R Z6792 u64 64),Z2207,Z2207⟩,(R Z3180 u64 64)⟩,⟨⟨Z470,(R (R Z4811 u78 78) u91 91),Z470,Z470⟩,⟨Z1490,(R Z5767 u109 109),Z1490,Z1490⟩,⟨(R u79 Z2447 79),(R Z7369 u64 64),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3475⟩,⟨⟨(R u79 Z732 79),Z5146,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u65 Z1692 65),Z6110,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2728 53),Z3754⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4198,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),Z5411,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1977,Z6534,Z1977,Z1977⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z280 u78 78),(R Z4627 u109 109),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1271 121),Z5586,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2239,(R Z6958 u64 64),Z2239,Z2239⟩,Z3260⟩,⟨⟨Z546,(R Z4850 u78 78),Z546,Z546⟩,⟨(R u32 Z1511 32),(R (R Z5825 u109 109) u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7649,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3550⟩,⟨⟨(R u79 Z748 79),Z5207,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1755,Z6202,Z1755,Z1755⟩,(R u117 Z2751 117),Z3806⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4290,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1105,(R (R Z5456 u91 91) u109 109),Z1105,Z1105⟩,⟨(R Z2053 u56 56),Z6610,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z345 4),(R Z4752 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1338 u92 92),(R Z5686 u109 109),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2292 u124 124),Z7058,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3357⟩,⟨⟨(R u68 Z590 68),(R Z4874 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5962,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2613,(R (R Z7758 u64 64) u104 104),Z2613,Z2613⟩,Z3623⟩,⟨⟨Z871,Z5256,Z871,Z871⟩,⟨Z1805,(R Z6270 u104 104),Z1805,Z1805⟩,(R u117 Z2787 117),Z3875⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4364 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1139,(R (R Z5496 u91 91) u124 124),Z1139,Z1139⟩,⟨Z2151,Z6702,Z2151,Z2151⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z4784 u78 78) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R (R Z5729 u109 109) u124 124),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R (R u46 Z2370 46) u48 48),Z7137,(R (R u46 Z2370 46) u48 48),(R (R u46 Z2370 46) u48 48)⟩,Z3420⟩,⟨⟨Z657,(R Z5065 u109 109),Z657,Z657⟩,⟨(R (R Z1601 u91 91) u96 96),Z6042,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2681,(R Z7831 u64 64),Z2681,Z2681⟩,Z3719⟩,⟨⟨Z917,(R Z5311 u124 124),Z917,Z917⟩,⟨(R u4 Z1838 4),(R Z6346 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2845 117),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4126,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 (R u4 Z984 4) 28),Z5373,(R u28 (R u4 Z984 4) 28),(R u28 (R u4 Z984 4) 28)⟩,⟨(R u46 Z1935 46),Z6454,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z219 65),(R Z4504 u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u120 Z1218 120),Z5550,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2220,Z6820,Z2220,Z2220⟩,(R Z3208 u110 110)⟩,⟨⟨(R Z488 u78 78),(R (R Z4823 u78 78) u124 124),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1498,(R Z5786 u124 124),Z1498,Z1498⟩,⟨(R u112 Z2499 112),(R Z7452 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3493⟩,⟨⟨(R u79 Z736 79),(R Z5157 u109 109),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1706,Z6130,Z1706,Z1706⟩,(R u53 Z2736 53),Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4222 u109 109),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5423 u91 91) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1995,Z6550,Z1995,Z1995⟩,(R u121 Z2942 121)⟩,⟨⟨Z304,(R Z4682 u124 124),Z304,Z304⟩,⟨(R u28 Z1299 28),Z5658,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2245,(R Z7000 u64 64),Z2245,Z2245⟩,(R u112 Z3293 112)⟩,⟨⟨(R u4 Z555 4),(R (R Z4856 u78 78) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1515 32),(R (R Z5835 u109 109) u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2576,(R Z7666 u64 64),Z2576,Z2576⟩,Z3586⟩,⟨⟨(R u79 Z754 79),(R Z5217 u91 91),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1763,Z6222,Z1763,Z1763⟩,(R u53 Z2759 53),Z3835⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4306,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1116,(R Z5467 u91 91),Z1116,Z1116⟩,⟨(R u57 Z2086 57),(R Z6630 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u4 Z352 4),(R (R Z4765 u78 78) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u28 Z1346 28),(R Z5706 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2310,Z7073,Z2310,Z2310⟩,Z3376⟩,⟨⟨Z609,(R (R (R Z4880 u78 78) u109 109) u124 124),Z609,Z609⟩,⟨(R u32 Z1555 32),Z5974,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2639,Z7771,Z2639,Z2639⟩,Z3641⟩,⟨⟨Z888,Z5268,Z888,Z888⟩,⟨Z1815,(R Z6290 u64 64),Z1815,Z1815⟩,(R u53 Z2817 53),Z3879⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4368 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1156,(R Z5501 u91 91),Z1156,Z1156⟩,⟨Z2177,Z6722,Z2177,Z2177⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z4796 u78 78) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1418 28),(R Z5751 u124 124),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2413,(R Z7171 u64 64),Z2413,Z2413⟩,Z3427⟩,⟨⟨(R u46 Z662 46),Z5086,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6062,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2696,Z3727⟩,⟨⟨Z942,(R (R Z5319 u91 91) u109 109),Z942,Z942⟩,⟨(R u68 Z1859 68),Z6370,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u120 Z2892 120),(R Z3988 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4005 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z964 u91 91),Z5330,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1879 53),(R Z6398 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u120 (R Z2906 u104 104) 120)⟩,⟨⟨(R u1 Z180 1),(R Z4411 u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1177,Z5522,Z1177,Z1177⟩,⟨(R Z2185 u110 110),(R Z6747 u64 64),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z440,(R (R Z4802 u78 78) u91 91),Z440,Z440⟩,⟨Z1472,(R Z5758 u124 124),Z1472,Z1472⟩,⟨(R u112 Z2432 112),Z7295,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3445⟩,⟨⟨(R u46 Z667 46),(R Z5101 u91 91),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6082,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R Z2716 u124 124),Z3739⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4160 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R Z5382 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1969,Z6474,Z1969,Z1969⟩,(R u121 Z2931 121)⟩,⟨⟨Z249,Z4567,Z249,Z249⟩,⟨(R u57 Z1239 57),(R Z5561 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2225,(R Z6882 u64 64),Z2225,Z2225⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z515 u15 15),(R Z4840 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1503 32),(R Z5795 u109 109),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u112 (R Z2505 u104 104) 112),Z7522,(R u112 (R Z2505 u104 104) 112),(R u112 (R Z2505 u104 104) 112)⟩,Z3527⟩,⟨⟨(R u79 Z741 79),Z5181,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1736,Z6150,Z1736,Z1736⟩,(R u117 Z2742 117),Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4254 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5445 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2024 u104 104),Z6570,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u79 Z327 79),Z4706,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1320,Z5671,Z1320,Z1320⟩,⟨(R Z2268 u48 48),(R Z7015 u64 64),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3337⟩,⟨⟨(R u4 Z564 4),(R Z4862 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1520,Z5862,Z1520,Z1520⟩,⟨Z2600,(R Z7687 u64 64),Z2600,Z2600⟩,Z3595⟩,⟨⟨(R u112 (R u79 Z791 79) 112),Z5224,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z1787,Z6238,Z1787,Z1787⟩,(R u120 (R u117 Z2780 117) 120),Z3859⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4338 u91 91) u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1126,(R (R Z5478 u91 91) u124 124),Z1126,Z1126⟩,⟨(R u121 Z2119 121),(R Z6654 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z371 68),(R Z4773 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1358,Z5716,Z1358,Z1358⟩,⟨(R u46 Z2356 46),Z7098,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3386⟩,⟨⟨(R u79 Z637 79),(R Z4893 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1564,Z6010,Z1564,Z1564⟩,⟨Z2665,(R Z7795 u64 64),Z2665,Z2665⟩,Z3689⟩,⟨⟨Z903,Z5283,Z903,Z903⟩,⟨(R u4 Z1827 4),Z6314,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2822 53),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4026 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z969 u91 91),Z5353,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1907 117),Z6418,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u120 (R Z2910 u104 104) 120)⟩,⟨⟨(R u65 Z206 65),(R Z4481 u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,Z5530,Z1182,Z1182⟩,⟨Z2194,(R Z6778 u64 64),Z2194,Z2194⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z462,(R (R Z4807 u78 78) u91 91),Z462,Z462⟩,⟨Z1478,(R Z5763 u109 109),Z1478,Z1478⟩,⟨Z2444,Z7353,Z2444,Z2444⟩,Z3470⟩,⟨⟨(R u46 Z671 46),(R Z5130 u109 109),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R u1 Z1666 1),(R Z6100 u64 64),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u53 Z2724 53),Z3745⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4186,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R Z5395 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6490 u64 64),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z275 u78 78),Z4599,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1254 57),Z5579,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2236,(R Z6900 u64 64),Z2236,Z2236⟩,Z3246⟩,⟨⟨(R u79 Z526 79),(R (R Z4846 u78 78) u124 124),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1508,(R Z5815 u124 124),Z1508,Z1508⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7577 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3539⟩,⟨⟨(R u79 Z745 79),(R Z5191 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1749,Z6174,Z1749,Z1749⟩,(R u117 Z2748 117),Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4275,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,(R Z5453 u91 91),Z1098,Z1098⟩,⟨Z2029,(R Z6598 u64 64),Z2029,Z2029⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z339 4),(R Z4726 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1335 u92 92),(R Z5682 u109 109),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R u112 Z2275 112),(R Z7035 u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3352⟩,⟨⟨(R u68 Z581 68),(R Z4867 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1544,Z5903,Z1544,Z1544⟩,⟨Z2608,(R Z7740 u64 64),Z2608,Z2608⟩,Z3615⟩,⟨⟨(R u65 Z851 65),Z5233,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1799,Z6258,Z1799,Z1799⟩,(R u117 Z2784 117),Z3868⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4359 u91 91) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1134,(R (R (R Z5485 u91 91) u109 109) u124 124),Z1134,Z1134⟩,⟨Z2136,Z6678,Z2136,Z2136⟩,(R u57 Z3010 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4781 u78 78) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1398 28),(R Z5722 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u46 Z2366 46),Z7128,(R u46 Z2366 46),(R u46 Z2366 46)⟩,Z3415⟩,⟨⟨Z654,(R (R Z4901 u78 78) u124 124),Z654,Z654⟩,⟨(R u79 Z1593 79),Z6030,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2670,(R Z7816 u64 64),Z2670,Z2670⟩,Z3696⟩,⟨⟨Z914,(R Z5291 u109 109),Z914,Z914⟩,⟨(R u4 Z1834 4),Z6330,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u120 (R u117 Z2836 117) 120),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4040 u78 78) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 (R u4 Z978 4) 28),Z5363,(R u28 (R u4 Z978 4) 28),(R u28 (R u4 Z978 4) 28)⟩,⟨Z1924,Z6438,Z1924,Z1924⟩,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z213 65),Z4492,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1205 u56 56),(R Z5543 u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2210,Z6796,Z2210,Z2210⟩,(R Z3205 u110 110)⟩,⟨⟨Z476,(R (R Z4812 u78 78) u91 91),Z476,Z476⟩,⟨Z1495,(R Z5776 u124 124),Z1495,Z1495⟩,⟨(R u112 Z2486 112),Z7431,(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3488⟩,⟨⟨(R u79 Z733 79),(R Z5149 u109 109),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1698 65),Z6114,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2729 53),Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4206,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5415 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1982,Z6538,Z1982,Z1982⟩,(R u121 Z2939 121)⟩,⟨⟨Z281,(R (R Z4638 u109 109) u124 124),Z281,Z281⟩,⟨(R u121 Z1279 121),Z5654,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2240,(R Z6970 u64 64),Z2240,Z2240⟩,Z3261⟩,⟨⟨(R u4 Z548 4),(R (R Z4851 u78 78) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1512 32),(R Z5826 u109 109),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7651 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3575⟩,⟨⟨(R u79 Z749 79),(R Z5208 u91 91),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1760,Z6206,Z1760,Z1760⟩,(R u117 Z2752 117),Z3823⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4291,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1110,(R Z5462 u91 91),Z1110,Z1110⟩,⟨(R (R Z2054 u48 48) u56 56),Z6618,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z346 4),(R (R Z4753 u78 78) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1339,Z5693,Z1339,Z1339⟩,⟨(R u46 Z2299 46),Z7059,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3359⟩,⟨⟨Z599,(R Z4875 u78 78),Z599,Z599⟩,⟨(R (R Z1552 u78 78) u96 96),Z5968,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2623,(R Z7762 u64 64),Z2623,Z2623⟩,Z3633⟩,⟨⟨Z877,Z5258,Z877,Z877⟩,⟨Z1808,Z6274,Z1808,Z1808⟩,(R u117 Z2788 117),Z3876⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4365 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1146,(R Z5497 u91 91),Z1146,Z1146⟩,⟨(R u46 Z2154 46),(R Z6710 u64 64),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z418 65),(R Z4785 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1403 28),(R Z5730 u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R u46 Z2372 46) u48 48),Z7140,(R (R u46 Z2372 46) u48 48),(R (R u46 Z2372 46) u48 48)⟩,Z3422⟩,⟨⟨Z658,Z5071,Z658,Z658⟩,⟨(R u32 (R u28 Z1607 28) 32),Z6046,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨Z2690,(R (R Z7841 u64 64) u104 104),Z2690,Z2690⟩,Z3721⟩,⟨⟨Z935,Z5312,Z935,Z935⟩,⟨(R u68 Z1848 68),Z6350,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2846 117),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4130 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R Z5374 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1937,Z6458,Z1937,Z1937⟩,(R u57 Z2927 57)⟩,⟨⟨Z225,Z4506,Z225,Z225⟩,⟨(R u120 Z1221 120),(R Z5551 u109 109),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2221,Z6821,Z2221,Z2221⟩,(R Z3209 u110 110)⟩,⟨⟨(R Z491 u78 78),(R Z4824 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1499,(R Z5787 u124 124),Z1499,Z1499⟩,⟨(R u112 (R (R Z2501 u104 104) u110 110) 112),Z7458,(R u112 (R (R Z2501 u104 104) u110 110) 112),(R u112 (R (R Z2501 u104 104) u110 110) 112)⟩,Z3495⟩,⟨⟨(R u79 Z737 79),(R Z5166 u109 109),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1712,Z6134,Z1712,Z1712⟩,(R u117 Z2737 117),Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4230,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5428 u91 91) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2014,Z6558,Z2014,Z2014⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z306 u15 15),(R Z4683 u124 124),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u28 Z1300 28),(R Z5660 u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2250,Z7002,Z2250,Z2250⟩,(R u120 (R u112 Z3298 112) 120)⟩,⟨⟨(R u4 Z557 4),(R Z4857 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1516 32),(R (R Z5836 u109 109) u124 124),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2577,(R Z7672 u64 64),Z2577,Z2577⟩,Z3589⟩,⟨⟨(R u79 Z756 79),(R (R Z5219 u91 91) u124 124),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1765,Z6226,Z1765,Z1765⟩,(R u53 Z2760 53),Z3837⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4310,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1118,(R (R Z5470 u91 91) u124 124),Z1118,Z1118⟩,⟨(R u57 Z2089 57),Z6634,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z353 4),(R Z4766 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u28 Z1347 28),Z5708,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2321,Z7079,Z2321,Z2321⟩,Z3380⟩,⟨⟨(R Z620 u15 15),(R (R Z4881 u78 78) u109 109),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u32 Z1557 32),Z5990,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2647,(R Z7776 u104 104),Z2647,Z2647⟩,Z3642⟩,⟨⟨Z892,(R Z5269 u109 109),Z892,Z892⟩,⟨Z1816,Z6294,Z1816,Z1816⟩,(R u53 Z2818 53),Z3880⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4374,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1158,(R Z5502 u91 91),Z1158,Z1158⟩,⟨Z2178,Z6732,Z2178,Z2178⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z427 65),(R Z4797 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,Z5752,Z1447,Z1447⟩,⟨Z2415,(R Z7237 u64 64),Z2415,Z2415⟩,Z3428⟩,⟨⟨Z663,Z5087,Z663,Z663⟩,⟨(R u32 Z1614 32),Z6066,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u120 Z2698 120),Z3729⟩,⟨⟨Z944,(R (R Z5324 u91 91) u124 124),Z944,Z944⟩,⟨(R u68 Z1860 68),Z6374,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u120 Z2894 120),(R (R Z3991 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4008 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z966,Z5331,Z966,Z966⟩,⟨(R u53 Z1885 53),Z6402,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u120 Z2907 120)⟩,⟨⟨(R u1 Z186 1),Z4414,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1178,Z5523,Z1178,Z1178⟩,⟨(R Z2187 u110 110),Z6764,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z452,(R (R Z4803 u78 78) u91 91),Z452,Z452⟩,⟨Z1473,Z5759,Z1473,Z1473⟩,⟨(R u112 (R u79 Z2434 79) 112),Z7297,(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,Z3446⟩,⟨⟨(R u46 Z668 46),Z5105,(R u46 Z668 46),(R u46 Z668 46)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6090,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R u53 Z2721 53),Z3741⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4166,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R Z5391 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6482,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u121 Z2932 121)⟩,⟨⟨Z250,(R Z4578 u124 124),Z250,Z250⟩,⟨(R u57 Z1242 57),(R (R Z5563 u109 109) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,Z6888,Z2230,Z2230⟩,(R Z3235 u64 64)⟩,⟨⟨Z517,(R (R Z4841 u78 78) u109 109),Z517,Z517⟩,⟨(R u32 Z1504 32),Z5805,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 (R (R Z2506 u104 104) u110 110) 112),Z7528,(R u112 (R (R Z2506 u104 104) u110 110) 112),(R u112 (R (R Z2506 u104 104) u110 110) 112)⟩,Z3528⟩,⟨⟨(R u79 Z742 79),Z5182,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1738,Z6158,Z1738,Z1738⟩,(R u117 Z2744 117),Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4258,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5446 u91 91) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2026 u104 104),Z6590,(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u57 Z2948 57)⟩,⟨⟨Z330,Z4708,Z330,Z330⟩,⟨Z1331,(R Z5672 u109 109),Z1331,Z1331⟩,⟨(R u112 Z2269 112),(R Z7021 u64 64),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3339⟩,⟨⟨(R u28 (R u4 Z566 4) 28),(R Z4863 u78 78),(R u28 (R u4 Z566 4) 28),(R u28 (R u4 Z566 4) 28)⟩,⟨Z1531,(R Z5867 u124 124),Z1531,Z1531⟩,⟨Z2602,(R Z7735 u104 104),Z2602,Z2602⟩,Z3596⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z5225,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1788,Z6242,Z1788,Z1788⟩,(R u120 (R u117 Z2781 117) 120),Z3860⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4340 u91 91) u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1127,(R Z5479 u91 91),Z1127,Z1127⟩,⟨(R u121 Z2123 121),(R Z6662 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z372 68),(R Z4775 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1367,(R Z5717 u109 109),Z1367,Z1367⟩,⟨(R u46 Z2357 46),Z7109,(R u46 Z2357 46),(R u46 Z2357 46)⟩,Z3390⟩,⟨⟨(R u79 Z639 79),(R (R Z4895 u78 78) u124 124),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1566,Z6018,Z1566,Z1566⟩,⟨Z2666,(R Z7797 u104 104),Z2666,Z2666⟩,Z3690⟩,⟨⟨Z908,(R Z5286 u109 109),Z908,Z908⟩,⟨(R u4 Z1828 4),Z6318,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u120 (R u117 Z2833 117) 120),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4028 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,Z5354,Z970,Z970⟩,⟨(R u117 Z1909 117),Z6422,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u120 (R Z2911 u104 104) 120)⟩,⟨⟨(R u65 Z207 65),(R Z4482 u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1184 32),Z5531,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2196,Z6781,Z2196,Z2196⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z464,(R (R Z4808 u78 78) u91 91),Z464,Z464⟩,⟨Z1481,(R (R Z5765 u109 109) u124 124),Z1481,Z1481⟩,⟨(R u79 Z2445 79),(R Z7361 u64 64),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3471⟩,⟨⟨(R u46 Z672 46),Z5132,(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1680,Z6102,Z1680,Z1680⟩,(R u53 Z2725 53),Z3749⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4190,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5396 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1975 u110 110),(R Z6491 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z276 u78 78),Z4613,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1268 121),(R Z5584 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2237,(R Z6916 u64 64),Z2237,Z2237⟩,Z3258⟩,⟨⟨(R u79 Z532 79),(R Z4847 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1509,Z5816,Z1509,Z1509⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7594,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3540⟩,⟨⟨(R u79 Z746 79),Z5198,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1750,Z6186,Z1750,Z1750⟩,(R u117 Z2749 117),Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4282 u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,(R Z5454 u91 91),Z1100,Z1100⟩,⟨(R (R Z2051 u48 48) u56 56),Z6602,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z340 4),(R Z4727 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1336 u92 92),(R (R Z5684 u109 109) u124 124),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u112 Z2279 112),(R Z7036 u64 64),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3353⟩,⟨⟨(R u68 Z583 68),(R (R Z4868 u78 78) u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5954,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2610,(R Z7747 u64 64),Z2610,Z2610⟩,Z3619⟩,⟨⟨Z859,Z5234,Z859,Z859⟩,⟨Z1802,Z6262,Z1802,Z1802⟩,(R u117 Z2785 117),Z3873⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4360 u91 91) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1135,(R (R Z5486 u91 91) u109 109),Z1135,Z1135⟩,⟨(R u46 Z2147 46),Z6682,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z392 1),(R Z4782 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5723,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u46 Z2367 46),Z7134,(R u46 Z2367 46),(R u46 Z2367 46)⟩,Z3417⟩,⟨⟨Z655,(R (R Z4902 u78 78) u124 124),Z655,Z655⟩,⟨(R u79 Z1595 79),Z6034,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2675,(R Z7821 u104 104),Z2675,Z2675⟩,Z3716⟩,⟨⟨Z915,Z5305,Z915,Z915⟩,⟨(R u4 Z1836 4),Z6338,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2843 117),(R Z3963 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4048 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R Z5365 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1931,Z6442,Z1931,Z1931⟩,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z214 65),Z4496,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u120 Z1212 120),Z5546,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2212,Z6806,Z2212,Z2212⟩,Z3206⟩,⟨⟨Z482,(R (R Z4818 u78 78) u109 109),Z482,Z482⟩,⟨Z1496,Z5777,Z1496,Z1496⟩,⟨(R u112 Z2487 112),(R Z7433 u64 64),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3489⟩,⟨⟨(R u79 Z734 79),Z5151,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u65 Z1700 65),Z6118,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2732 53),Z3757⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4210,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5416 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1984,Z6542,Z1984,Z1984⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z302 u15 15),(R (R Z4640 u109 109) u124 124),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1280 121),(R Z5655 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2241,(R Z6981 u64 64),Z2241,Z2241⟩,Z3263⟩,⟨⟨(R u4 Z551 4),(R Z4853 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1513 32),(R (R Z5829 u109 109) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2560,Z7657,Z2560,Z2560⟩,Z3581⟩,⟨⟨(R u79 Z751 79),(R Z5210 u91 91),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1761,(R Z6210 u104 104),Z1761,Z1761⟩,Z2753,Z3830⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4302 u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1113,(R Z5464 u91 91),Z1113,Z1113⟩,⟨(R (R Z2055 u48 48) u56 56),Z6622,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z347 4),(R Z4754 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1340 u92 92),Z5700,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u46 Z2302 46),(R Z7067 u64 64),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3372⟩,⟨⟨Z605,(R (R Z4877 u78 78) u109 109),Z605,Z605⟩,⟨Z1553,Z5970,Z1553,Z1553⟩,⟨Z2634,(R Z7767 u64 64),Z2634,Z2634⟩,Z3635⟩,⟨⟨Z882,(R Z5260 u109 109),Z882,Z882⟩,⟨Z1813,Z6282,Z1813,Z1813⟩,(R u117 Z2789 117),Z3877⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4366 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1151,(R Z5498 u91 91),Z1151,Z1151⟩,⟨Z2164,Z6718,Z2164,Z2164⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z421 65),(R Z4789 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5745,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2401,(R Z7144 u64 64),Z2401,Z2401⟩,Z3424⟩,⟨⟨(R u46 Z659 46),Z5078,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u32 Z1609 32),Z6050,(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R Z2692 u56 56),Z3725⟩,⟨⟨Z938,(R Z5313 u91 91),Z938,Z938⟩,⟨(R u68 Z1853 68),Z6362,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2847 117),(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 (R u4 Z987 4) 28),Z5376,(R u28 (R u4 Z987 4) 28),(R u28 (R u4 Z987 4) 28)⟩,⟨(R u46 Z1939 46),Z6462,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u57 Z2928 57)⟩,⟨⟨Z228,Z4520,Z228,Z228⟩,⟨(R u120 Z1224 120),(R Z5556 u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2222,(R Z6828 u64 64),Z2222,Z2222⟩,Z3211⟩,⟨⟨(R Z492 u78 78),(R Z4825 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1500,(R Z5790 u109 109),Z1500,Z1500⟩,⟨(R u112 (R (R Z2502 u104 104) u110 110) 112),Z7502,(R u112 (R (R Z2502 u104 104) u110 110) 112),(R u112 (R (R Z2502 u104 104) u110 110) 112)⟩,Z3498⟩,⟨⟨(R u79 Z738 79),(R Z5167 u109 109),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1729,Z6138,Z1729,Z1729⟩,(R u117 Z2738 117),Z3780⟩⟩,⟨⟨⟨Z88,(R Z4242 u124 124),Z88,Z88⟩,⟨(R u117 Z1059 117),(R Z5429 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2016,Z6562,Z2016,Z2016⟩,(R u121 Z2944 121)⟩,⟨⟨(R u79 Z316 79),Z4691,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u28 Z1302 28),Z5661,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2264 u48 48),(R Z7003 u104 104),(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R u120 (R u112 Z3304 112) 120)⟩,⟨⟨(R u28 (R u4 Z560 4) 28),(R Z4858 u78 78),(R u28 (R u4 Z560 4) 28),(R u28 (R u4 Z560 4) 28)⟩,⟨Z1517,(R Z5837 u109 109),Z1517,Z1517⟩,⟨Z2581,(R (R Z7677 u64 64) u104 104),Z2581,Z2581⟩,Z3591⟩,⟨⟨(R u79 Z757 79),(R Z5220 u91 91),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1770,(R Z6230 u64 64),Z1770,Z1770⟩,(R u53 Z2761 53),Z3841⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4314 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1119,(R Z5471 u91 91),Z1119,Z1119⟩,⟨(R u57 Z2095 57),Z6642,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u68 Z361 68),(R Z4767 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u28 Z1349 28),(R Z5709 u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u46 Z2353 46),(R Z7081 u64 64),(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3382⟩,⟨⟨(R Z621 u15 15),(R (R Z4882 u78 78) u109 109),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u32 Z1558 32),Z5998,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2649,Z7779,Z2649,Z2649⟩,Z3645⟩,⟨⟨Z895,Z5272,Z895,Z895⟩,⟨Z1818,Z6298,Z1818,Z1818⟩,(R u53 Z2819 53),Z3881⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4392 u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1160,(R (R Z5506 u91 91) u124 124),Z1160,Z1160⟩,⟨Z2182,Z6733,Z2182,Z2182⟩,(R u28 Z3072 28)⟩,⟨⟨(R u65 Z428 65),(R Z4798 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1469,(R Z5753 u109 109),Z1469,Z1469⟩,⟨Z2418,Z7254,Z2418,Z2418⟩,Z3430⟩,⟨⟨Z664,(R (R Z5094 u91 91) u109 109),Z664,Z664⟩,⟨(R u32 (R u28 Z1617 28) 32),Z6070,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,(R u120 Z2699 120),Z3732⟩,⟨⟨Z947,(R Z5325 u91 91),Z947,Z947⟩,⟨(R u68 Z1864 68),(R Z6378 u104 104),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u120 Z2898 120),(R (R Z3992 u78 78) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22152 ok22152)
